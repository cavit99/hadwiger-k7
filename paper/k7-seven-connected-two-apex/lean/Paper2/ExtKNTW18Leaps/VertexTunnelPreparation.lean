module

public import Paper2.ExtKNTW18Leaps.VertexTunnel
import Paper2.ExtKNTW18Leaps.JumpContacts

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

/-- Prepare a tunnel leg as a path to the original boundary or to a
foot of the adjacent rail. Its intersection with the adjacent rail is
coterminal, and its other contacts and trunk avoidance are preserved. -/
theorem Leap.prepare_vertex_tunnel_leg (L : Leap S 5) (v : V)
    (hb : ∀ i : Fin 5, IsBump (S.deleteBarVertex v) (L.path i.succ) (L.left i.succ) (L.right i.succ))
    {i l : Fin 5} (hil : i ≠ l)
    {R T : Graph V E} {x z p q : V}
    (hR : IsGraphPathWithEnds (S.deleteBarVertex v).G R x z)
    (hRclean : ∀ y ∈ V(R), y ∈ (S.deleteBarVertex v).Ω.bar ∪ ⋃ j : Fin 5, V(L.path j.succ) →
      y = x ∨ y = z)
    (hTclean : ∀ y ∈ V(T), y ∈ (S.deleteBarVertex v).Ω.bar ∪ ⋃ j : Fin 5, V(L.path j.succ) →
      y = p ∨ y = q)
    (hRT : Disjoint V(R) V(T))
    (hx : x ∈ V(L.path i.succ)) (hp : p ∈ V(L.path i.succ)) (hq : q ∈ V(L.path i.succ))
    (hxbar : x ∉ S.Ω.bar) (hz : z ∉ V(L.path i.succ))
    (hside : z ∈ V(L.path l.succ) ∨ z ∈ (S.deleteBarVertex v).Ω.bar)
    (hzOrd : ∀ j : Fin 6, j ≠ 0 → j ≠ i.succ → j ≠ l.succ → z ∉ V(L.path j)) :
    ∃ D b, IsGraphPathWithEnds (S.deleteBarVertex v).G D x b ∧
      V(D) ∩ V(L.path i.succ) ⊆ {x} ∧ Disjoint V(D) V(T) ∧ V(D) ∩ S.Ω.bar ⊆ {b} ∧
      (∀ j : Fin 6, j ≠ 0 → j ≠ i.succ → j ≠ l.succ → Disjoint V(D) V(L.path j)) ∧
      IsCoterminalOn (L.path l.succ) D (L.left l.succ) (L.right l.succ) x b ∧
      ((b = L.left l.succ ∨ b = L.right l.succ) ∨ (b = z ∧ z ∉ V(L.path l.succ))) ∧
      b ∈ S.Ω.bar := by
  let U := S.deleteBarVertex v
  have hbarU : U.Ω.bar = S.Ω.bar \ {v} := S.Ω.restrict_bar sdiff_subset
  have hFrame {y : V} {j : Fin 5} (h : y ∈ V(L.path j.succ)) :
      y ∈ U.Ω.bar ∪ ⋃ j : Fin 5, V(L.path j.succ) :=
    Or.inr (mem_iUnion.mpr ⟨j,h⟩)
  have hFrameBar {y : V} (hy : y ∈ V(R)) (h : y ∈ S.Ω.bar) :
      y ∈ U.Ω.bar ∪ ⋃ j : Fin 5, V(L.path j.succ) :=
    Or.inl (hbarU.symm ▸ ⟨h,(hR.le.vertexSet_mono hy).2⟩)
  have hRi : V(R) ∩ V(L.path i.succ) ⊆ {x} := by
    rintro y ⟨hy,hyI⟩
    exact (hRclean y hy (hFrame hyI)).resolve_right (fun e => hz (e ▸ hyI))
  have hIl := L.disjoint ((Fin.succ_injective _).ne hil)
  have hRl : V(R) ∩ V(L.path l.succ) ⊆ {z} := by
    rintro y ⟨hy,hyL⟩
    exact (hRclean y hy (hFrame hyL)).resolve_left (fun e => disjoint_left.mp hIl hx (e ▸ hyL))
  have avoid {j : Fin 6} (hj : j ≠ 0) (hji : j ≠ i.succ) (hzj : z ∉ V(L.path j)) :
      Disjoint V(R) V(L.path j) := by
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    refine disjoint_left.mpr fun y hy hyJ => ?_
    rcases hRclean y hy (hFrame hyJ) with rfl | rfl
    · exact disjoint_left.mp (L.disjoint hji.symm) hx hyJ
    · exact hzj hyJ
  by_cases hzL : z ∈ V(L.path l.succ)
  · obtain ⟨K,b,hK,hKle,hFoot⟩ := L.exists_jump_stub hzL
    have hF : IsGraphPathWithEnds (L.path l.succ) K z b := hK.path.of_le hKle
    obtain ⟨D,hD,hDV,hDco⟩ := extend_path_to_coterminal_foot hR hF (hb l).1.1.le hRl hFoot
    refine ⟨D,b,hD,?_,?_,?_,?_,hDco,Or.inl hFoot,hK.foot⟩
    · rw [hDV]
      rintro y ⟨(hy | hy),hyI⟩
      · exact hRi ⟨hy,hyI⟩
      · exact (disjoint_left.mp hIl hyI (hKle.vertexSet_mono hy)).elim
    · have hKT : Disjoint V(K) V(T) := by
        refine disjoint_left.mpr fun y hy hyT => ?_
        rcases hTclean y hyT (hFrame (hKle.vertexSet_mono hy)) with rfl | rfl
        · exact disjoint_left.mp hIl hp (hKle.vertexSet_mono hy)
        · exact disjoint_left.mp hIl hq (hKle.vertexSet_mono hy)
      rw [hDV]
      exact hRT.union_left hKT
    · rw [hDV]
      rintro y ⟨(hy | hy),hbar⟩
      · rcases hRclean y hy (hFrameBar hy hbar) with rfl | rfl
        · exact (hxbar hbar).elim
        · exact hK.clean ⟨hF.left_mem,hbar⟩
      · exact hK.clean ⟨hy,hbar⟩
    · intro j hj hji hjl
      rw [hDV]
      exact (avoid hj hji (hzOrd j hj hji hjl)).union_left
        ((L.disjoint hjl.symm).mono_left hKle.vertexSet_mono)
  have hzU := hside.resolve_left hzL
  refine ⟨R,z,hR,hRi,hRT,?_,?_,Or.inl (avoid (Fin.succ_ne_zero _) ((Fin.succ_injective _).ne hil.symm)
    hzL),Or.inr ⟨rfl,hzL⟩,(hbarU ▸ hzU).1⟩
  · rintro y ⟨hy,hbar⟩
    exact (hRclean y hy (hFrameBar hy hbar)).resolve_left (fun e => hxbar (e ▸ hbar))
  · exact fun j hj hji hjl => avoid hj hji (hzOrd j hj hji hjl)

/-- The open arcs between adjacent ordinary bumps contain no foot of
another ordinary bump. -/
theorem Leap.middle_gap_avoids_other_ordinary {k : ℕ} (L : Leap S k)
    {r s j : Fin (k+1)} (hr : 0 < r) (hs : s.val = r.val + 1)
    (hj : 0 < j) (hjr : j ≠ r) (hjs : j ≠ s) {z : V}
    (hz : z ∈ S.Ω.interval (L.left r) (L.left s) ∪ S.Ω.interval (L.right s) (L.right r)) :
    z ∉ V(L.path j) := by
  have hrs : r < s := by change r.val < s.val; omega
  have ho := L.ordinary_nested_feet hr.ne' hrs
  have hls : L.left s ∈ S.Ω.interval (L.left r) (L.right r) :=
    S.Ω.mem_interval_of_lt ho (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
  have hrs' : L.right s ∈ S.Ω.interval (L.left r) (L.right r) :=
    S.Ω.mem_interval_of_lt ho (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
  have hlr : L.left r ∈ S.Ω.interval (L.right s) (L.left s) :=
    S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt ho (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by simp))
  have hrr : L.right r ∈ S.Ω.interval (L.right s) (L.left s) :=
    S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt ho (i₁ := 1) (i₂ := 2) (i₃ := 3)
      (by decide) (by decide) (by simp))
  have hIn : z ∈ S.Ω.interval (L.left r) (L.right r) :=
    hz.elim (fun h => S.Ω.interval_subset_interval_left hls h)
      (fun h => S.Ω.interval_subset_interval_right hrs' h)
  have hOut : z ∈ S.Ω.interval (L.right s) (L.left s) :=
    hz.elim (fun h => S.Ω.interval_subset_interval_right hlr h)
      (fun h => S.Ω.interval_subset_interval_left hrr h)
  intro hzj
  by_cases h : j < r
  · exact L.outside_bump_excludes_inner_region hj h hzj (Or.inr (Or.inr hIn))
  · have h' : s < j := by
      have hle : r.val ≤ j.val := le_of_not_gt h
      have hne1 := Fin.val_ne_of_ne hjr
      have hne2 := Fin.val_ne_of_ne hjs
      change s.val < j.val
      omega
    exact L.inside_bump_excludes_outer_region (hr.trans hrs) h' hzj (Or.inr (Or.inr hOut))

end Paper2.ExtKNTW18Leaps
