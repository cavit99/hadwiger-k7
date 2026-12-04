module

public import Paper2.ExtKNTW18Leaps.FrameLinkage
public import Paper2.ExtKNTW18Leaps.RegionLocalization
import Paper2.ExtKNTW18Leaps.DiverseLinkage
import Paper2.ExtKNTW18Leaps.TriangleTunnel
import Paper2.ExtKNTW18Leaps.MiddleStrip
import Paper2.ExtKNTW18.RuralLift
import GraphMinor.GM09.Section3c
import GraphMinor.GM14.AnnulusRural

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

/-- An exposed vertex on the crossing bump has a frame path to the
middle region. -/
def Leap.ExposedAt {k : ℕ} (L : Leap S k) (x : V) : Prop :=
  ∃ (H : Graph V E) (z : V), L.IsExposurePath H x z

private theorem Leap.frame_eq_ordinaryFrame_union {k : ℕ} (L : Leap S k) :
    L.frame = L.ordinaryFrame ∪ V(L.path 0) := by
  ext z
  constructor
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    by_cases h₀ : i = 0
    · exact Or.inr (h₀ ▸ hi)
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, h₀⟩, hi⟩))
  · rintro ((h | h) | h)
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i.val, hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨0, h⟩)

private theorem Leap.middle_contact_not_on_crossing {k : ℕ} (L : Leap S k) (hk : 3 ≤ k)
    {z : V} (hz : L.MiddleContact 1 (Fin.last k) z) :
    z ∈ L.ordinaryFrame ∧ z ∉ V(L.path 0) := by
  have hval : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₁ : (0 : Fin (k + 1)) < 1 := by
    change 0 < (1 : Fin (k + 1)).val
    rw [hval]
    decide
  have h₁k : (1 : Fin (k + 1)) < Fin.last k := by
    change (1 : Fin (k + 1)).val < k
    rw [hval]
    omega
  rcases hz with hz | ⟨i, h₁i, _, hi⟩
  · obtain ⟨hb, hP, _, _⟩ := L.middle_boundary_not_mem_extremes h₁ h₁k hz
    exact ⟨Or.inl hb, hP⟩
  · have hi₀ := (h₁.trans h₁i).ne'
    exact ⟨Or.inr (mem_iUnion.mpr ⟨⟨i, hi₀⟩, hi⟩), Set.disjoint_left.mp (L.disjoint hi₀) hi⟩

private def Leap.replaceCrossing {k : ℕ} (L : Leap S k) {P : Graph V E}
    (hP : IsBump S P (L.left 0) (L.right 0))
    (hD : ∀ i, i ≠ 0 → Disjoint V(P) V(L.path i)) : Leap S k where
  feet := L.feet
  path i := if i = 0 then P else L.path i
  clockwise := L.clockwise
  bump i := by
    by_cases hi : i = 0
    · subst i
      simpa using hP
    · simpa [hi] using L.bump i
  disjoint i j hij := by
    by_cases hi : i = 0
    · subst i
      simpa [hij.symm] using hD j hij.symm
    · by_cases hj : j = 0
      · subst j
        simpa [hi] using (hD i hi).symm
      · simpa [hi, hj] using L.disjoint hij

private theorem Leap.replaceCrossing_frame {k : ℕ} (L : Leap S k) {P : Graph V E}
    (hP : IsBump S P (L.left 0) (L.right 0))
    (hD : ∀ i, i ≠ 0 → Disjoint V(P) V(L.path i)) :
    (L.replaceCrossing hP hD).frame = L.ordinaryFrame ∪ V(P) := by
  rw [Leap.frame_eq_ordinaryFrame_union]
  have hF : (L.replaceCrossing hP hD).ordinaryFrame = L.ordinaryFrame := by
    unfold Leap.ordinaryFrame
    apply congrArg (fun t : Set V => S.Ω.bar ∪ t)
    apply congrArg (fun f : {i : Fin (k + 1) // i ≠ 0} → Set V => ⋃ i, f i)
    funext i
    simp [Leap.replaceCrossing, i.property]
  rw [hF]
  simp [Leap.replaceCrossing]

private theorem Leap.middleContact_of_same_ordinary_bumps {k : ℕ} (L M : Leap S k)
    {z : V} (hf : M.feet = L.feet) (hpaths : ∀ i, i ≠ 0 → M.path i = L.path i)
    (hz : L.MiddleContact 1 (Fin.last k) z) (hk : 3 ≤ k) :
    M.MiddleContact 1 (Fin.last k) z := by
  rcases hz with hz | ⟨i, h₁i, hik, hi⟩
  · exact Or.inl (by simpa only [Leap.middleBoundary, Leap.left, Leap.right, hf] using hz)
  · have hval : (1 : Fin (k + 1)).val = 1 := by
      change 1 % (k + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    have h₁ : (0 : Fin (k + 1)) < 1 := by
      change 0 < (1 : Fin (k + 1)).val
      rw [hval]
      decide
    exact Or.inr ⟨i, h₁i, hik, (hpaths i (h₁.trans h₁i).ne').symm ▸ hi⟩

private theorem path_after_join {G A B : Graph V E} {F : Set V} {a m z : V}
    (hA : IsGraphPathWithEnds G A a m) (hB : IsGraphPathWithEnds G B m z)
    (hA' : V(A) ∩ F ⊆ {a, z}) (hB' : V(B) ∩ F ⊆ {a, z}) :
    ∃ Q, IsGraphPathWithEnds G Q a z ∧ Disjoint (V(Q) \ {a, z}) F := by
  obtain ⟨Q, hQ, hQ'⟩ := Society.exists_path_subset_union_of_paths hA hB
  exact ⟨Q, hQ, Set.disjoint_left.mpr fun w hw hwF =>
    hw.2 ((hQ' hw.1).elim (fun h => hA' ⟨h, hwF⟩) (fun h => hB' ⟨h, hwF⟩))⟩

private theorem split_away_from_other_end {G P : Graph V E} {a b m : V}
    (hP : IsGraphPathWithEnds G P a b) (hm : m ∈ V(P)) (hma : m ≠ a) (hmb : m ≠ b) :
    ∃ A B, IsGraphPathWithEnds P A a m ∧ IsGraphPathWithEnds P B b m ∧
      b ∉ V(A) ∧ a ∉ V(B) := by
  obtain ⟨A, B, _, _, hA, hB, _, hI, _⟩ := hP.exists_split_at hm
  refine ⟨A, B, hA, hB.symm, ?_, ?_⟩
  · exact fun h => hmb (show b ∈ ({m} : Set V) from hI ▸ ⟨h, hB.right_mem⟩).symm
  · exact fun h => hma (show a ∈ ({m} : Set V) from hI ▸ ⟨hA.left_mem, h⟩).symm

private theorem Leap.contacts_after_bypass {k : ℕ} (L : Leap S k)
    {X Y T R H : Graph V E} {x y v z : V}
    (hX : IsGraphPathWithEnds (L.path 0) X (L.left 0) x)
    (hY : IsGraphPathWithEnds (L.path 0) Y y (L.right 0))
    (hT : IsGraphPathWithEnds (L.path 0) T x y)
    (hXY : Disjoint V(X) V(Y)) (hTX : V(T) ∩ V(X) ⊆ {x})
    (hTY : V(T) ∩ V(Y) ⊆ {y})
    (hv : v ∈ V(T) \ {x, y}) (hH : IsGraphPathWithEnds S.G H v z)
    (hHi : Disjoint (V(H) \ {v, z}) L.frame) (hz : z ∉ V(L.path 0))
    (hR : IsGraphPathWithEnds S.G R x y) (hRi : Disjoint (V(R) \ {x, y}) L.frame) :
    ∃ M : Leap S k, M.feet = L.feet ∧ (∀ i, i ≠ 0 → M.path i = L.path i) ∧
      Y ≤ M.path 0 ∧ ∀ p ∈ ({x, y} : Set V),
        p ∈ V(M.path 0) ∧ ∃ Q, IsGraphPathWithEnds S.G Q p z ∧
          Disjoint (V(Q) \ {p, z}) M.frame := by
  have hP : L.path 0 ≤ S.G := (L.bump 0).1.1.le
  have horig {p : V} (hp : p ∈ V(L.path 0)) : p ∈ L.frame := Or.inr (mem_iUnion.mpr ⟨0, hp⟩)
  have hforig : L.ordinaryFrame ⊆ L.frame := by
    rw [L.frame_eq_ordinaryFrame_union]
    exact subset_union_left
  have hx := hX.le.vertexSet_mono hX.right_mem
  have hy := hY.le.vertexSet_mono hY.left_mem
  have hRmeet : V(R) ∩ L.frame ⊆ {x, y} := fun _ hw => by
    by_contra hn
    exact Set.disjoint_left.mp hRi ⟨hw.1, hn⟩ hw.2
  have hHmeet : V(H) ∩ L.frame ⊆ {v, z} := fun _ hw => by
    by_contra hn
    exact Set.disjoint_left.mp hHi ⟨hw.1, hn⟩ hw.2
  have hHx : x ∉ V(H) := fun h => (hHmeet ⟨h, horig hx⟩).elim
    (fun e => hv.2 (Or.inl e.symm)) (fun e => hz (e ▸ hx))
  have hHy : y ∉ V(H) := fun h => (hHmeet ⟨h, horig hy⟩).elim
    (fun e => hv.2 (Or.inr e.symm)) (fun e => hz (e ▸ hy))
  have hRv : v ∉ V(R) := fun h => hv.2 (hRmeet ⟨h, horig (hT.le.vertexSet_mono hv.1)⟩)
  by_cases hd : Disjoint V(R) V(H)
  · have hXR : V(X) ∩ V(R) = {x} := by
      refine subset_antisymm (fun w hw => ?_) (singleton_subset_iff.mpr ⟨hX.right_mem, hR.left_mem⟩)
      exact (hRmeet ⟨hw.2, horig (hX.le.vertexSet_mono hw.1)⟩).resolve_right
        (fun e => Set.disjoint_left.mp hXY (e ▸ hw.1) hY.left_mem)
    have hYR : V(R) ∩ V(Y) ⊆ {y} := fun _ hw =>
      (hRmeet ⟨hw.1, horig (hY.le.vertexSet_mono hw.2)⟩).resolve_left
        (fun e => Set.disjoint_left.mp hXY hX.right_mem (e ▸ hw.2))
    let XR := subgraphUnion S.G X R
    have hXRp : IsGraphPathWithEnds S.G XR (L.left 0) y := (hX.mono hP).subgraphUnion hR hXR
    let P := subgraphUnion S.G XR Y
    have hPpath : IsGraphPathWithEnds S.G P (L.left 0) (L.right 0) := by
      apply hXRp.subgraphUnion (hY.mono hP)
      refine subset_antisymm (fun w hw => ?_) (singleton_subset_iff.mpr ⟨hXRp.right_mem, hY.left_mem⟩)
      exact hw.1.elim (fun h => (Set.disjoint_left.mp hXY h hw.2).elim) (fun h => hYR ⟨h, hw.2⟩)
    have hPV : V(P) = V(X) ∪ V(R) ∪ V(Y) := by simp [P, XR, vertexSet_subgraphUnion]
    have hPonOrd : V(P) ∩ L.ordinaryFrame ⊆ {L.left 0, L.right 0} := by
      have ends {w : V} (hp : w ∈ V(L.path 0)) (hf : w ∈ L.ordinaryFrame) :
          w ∈ ({L.left 0, L.right 0} : Set V) := by
        rcases hf with hb | hb
        · exact (L.bump 0).2 ⟨hp, hb⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp hb
        exact (Set.disjoint_left.mp (L.disjoint i.property) hi hp).elim
      intro w hw
      rw [hPV] at hw
      rcases hw with ⟨(h | h) | h, hF⟩
      · exact ends (hX.le.vertexSet_mono h) hF
      · rcases hRmeet ⟨h, hforig hF⟩ with rfl | rfl
        · exact ends hx hF
        · exact ends hy hF
      · exact ends (hY.le.vertexSet_mono h) hF
    have hPbumps : ∀ i, i ≠ 0 → Disjoint V(P) V(L.path i) := by
      intro i hi
      refine Set.disjoint_left.mpr fun w hwP hwI => ?_
      rcases hPonOrd ⟨hwP, Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hwI⟩)⟩ with rfl | rfl
      · exact Set.disjoint_left.mp (L.disjoint hi) hwI (L.bump 0).1.1.left_mem
      · exact Set.disjoint_left.mp (L.disjoint hi) hwI (L.bump 0).1.1.right_mem
    have hPbum : IsBump S P (L.left 0) (L.right 0) :=
      ⟨⟨hPpath, (L.bump 0).1.2.1, (L.bump 0).1.2.2⟩, fun _ h => hPonOrd ⟨h.1, Or.inl h.2⟩⟩
    let M := L.replaceCrossing hPbum hPbumps
    have hM : M.frame = L.ordinaryFrame ∪ V(P) := L.replaceCrossing_frame hPbum hPbumps
    have hM₀ : M.path 0 = P := by simp [M, Leap.replaceCrossing]
    have hV : V(T) ∩ V(P) ⊆ {x, y} := by
      intro w hw
      rw [hPV] at hw
      rcases hw.2 with (h | h) | h
      · exact Or.inl (hTX ⟨hw.1, h⟩)
      · exact hRmeet ⟨h, horig (hT.le.vertexSet_mono hw.1)⟩
      · exact Or.inr (hTY ⟨hw.1, h⟩)
    have hvP : v ∉ V(P) := fun h => hv.2 (hV ⟨hv.1, h⟩)
    have hvOrd : v ∉ L.ordinaryFrame := by
      intro h
      rcases h with hb | hb
      · rcases (L.bump 0).2 ⟨hT.le.vertexSet_mono hv.1, hb⟩ with rfl | rfl
        · exact hvP hPpath.left_mem
        · exact hvP hPpath.right_mem
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hb
        exact Set.disjoint_left.mp (L.disjoint i.property) hi (hT.le.vertexSet_mono hv.1)
    have hHM : V(H) ∩ M.frame ⊆ {z} := by
      intro w hw
      rw [hM] at hw
      have hv' : w ≠ v := fun e => hw.2.elim (fun h => hvOrd (e ▸ h)) (fun h => hvP (e ▸ h))
      by_cases ho : w ∈ L.ordinaryFrame
      · exact (hHmeet ⟨hw.1, hforig ho⟩).resolve_left hv'
      have hP' := hw.2.resolve_left ho
      rw [hPV] at hP'
      rcases hP' with (h | h) | h
      · exact (hHmeet ⟨hw.1, horig (hX.le.vertexSet_mono h)⟩).resolve_left hv'
      · exact (Set.disjoint_left.mp hd h hw.1).elim
      · exact (hHmeet ⟨hw.1, horig (hY.le.vertexSet_mono h)⟩).resolve_left hv'
    obtain ⟨A, B, hA, hB, hAy, hBx⟩ := split_away_from_other_end hT hv.1
      (fun h => hv.2 (Or.inl h)) (fun h => hv.2 (Or.inr h))
    have extend {p q : V} {U : Graph V E} (hU : IsGraphPathWithEnds T U p v)
        (hUq : q ∉ V(U)) (hpq : ({p, q} : Set V) = {x, y}) :
        p ∈ V(M.path 0) ∧ ∃ Q, IsGraphPathWithEnds S.G Q p z ∧
          Disjoint (V(Q) \ {p, z}) M.frame := by
      have hit {w : V} (hw : w ∈ V(U)) (hwF : w ∈ M.frame) : w ∈ ({p, z} : Set V) := by
        rw [hM] at hwF
        have hwT := hU.le.vertexSet_mono hw
        have he : w ∈ ({p, q} : Set V) := by
          rw [hpq]
          rcases hwF with ho | hP'
          · rcases ho with hb | hb
            · rcases (L.bump 0).2 ⟨hT.le.vertexSet_mono hwT, hb⟩ with rfl | rfl
              · exact hV ⟨hwT, hPpath.left_mem⟩
              · exact hV ⟨hwT, hPpath.right_mem⟩
            obtain ⟨i, hi⟩ := mem_iUnion.mp hb
            exact (Set.disjoint_left.mp (L.disjoint i.property) hi (hT.le.vertexSet_mono hwT)).elim
          · exact hV ⟨hwT, hP'⟩
        exact Or.inl (he.resolve_right (fun e => hUq (e ▸ hw)))
      have hp : p ∈ V(P) := by
        rw [hPV]
        have hm : p ∈ ({x, y} : Set V) := hpq ▸ Or.inl rfl
        rcases hm with rfl | rfl
        · exact Or.inl (Or.inl hX.right_mem)
        · exact Or.inr hY.left_mem
      obtain ⟨Q, hQ, hQi⟩ := path_after_join (hU.mono (hT.le.trans hP)) hH
        (fun _ h => hit h.1 h.2) (fun _ h => Or.inr (hHM h))
      exact ⟨hM₀.symm ▸ hp, Q, hQ, hQi⟩
    refine ⟨M, rfl, (fun i hi => by simp [M, Leap.replaceCrossing, hi]),
      hM₀.symm ▸ le_subgraphUnion_right hXRp.le (hY.mono hP).le, ?_⟩
    rintro p (rfl | rfl)
    · exact extend hA hAy rfl
    · exact extend hB hBx (pair_comm _ _)
  · obtain ⟨m, hmR, hmH⟩ := not_disjoint_iff_nonempty_inter.mp hd
    obtain ⟨A, B, hA, hB, hAy, hBx⟩ := split_away_from_other_end hR hmR
      (fun e => hHx (e ▸ hmH)) (fun e => hHy (e ▸ hmH))
    obtain ⟨U, W, _, _, hU, hW, _, hUW, _⟩ := hH.exists_split_at hmH
    have hWv : v ∉ V(W) := fun h =>
      hRv ((show v ∈ ({m} : Set V) from hUW ▸ ⟨hU.left_mem, h⟩).symm ▸ hmR)
    have extend {p q : V} {U : Graph V E} (hU : IsGraphPathWithEnds R U p m)
        (hUq : q ∉ V(U)) (hpq : ({p, q} : Set V) = {x, y})
        (hp : p ∈ V(L.path 0)) : p ∈ V(L.path 0) ∧
          ∃ Q, IsGraphPathWithEnds S.G Q p z ∧ Disjoint (V(Q) \ {p, z}) L.frame := by
      obtain ⟨Q, hQ, hQi⟩ := path_after_join (hU.mono hR.le) (hW.mono hH.le)
        (F := L.frame) (fun w hw => by
          have he : w ∈ ({p, q} : Set V) := hpq.symm ▸ hRmeet ⟨hU.le.vertexSet_mono hw.1, hw.2⟩
          exact Or.inl (he.resolve_right (fun e => hUq (e ▸ hw.1)))) (fun _ hw => by
          exact Or.inr ((hHmeet ⟨hW.le.vertexSet_mono hw.1, hw.2⟩).resolve_left (fun e => hWv (e ▸ hw.1))))
      exact ⟨hp, Q, hQ, hQi⟩
    refine ⟨L, rfl, (fun _ _ => rfl), hY.le, ?_⟩
    rintro p (rfl | rfl)
    · exact extend hA hAy rfl hx
    · exact extend hB hBx (pair_comm _ _) hy

/-- A frame bridge cannot bypass an exposed vertex along the crossing bump
if every leap with these ordinary bumps and feet has at most one exposed
vertex. A bridge meeting the exposure exposes both its endpoints on the
original bump. Otherwise, those endpoints are exposed on the rerouted bump. -/
theorem Leap.no_bypass_of_exposed_vertex {k : ℕ} (L : Leap S k) (hk : 3 ≤ k)
    (hone : ∀ M : Leap S k, M.feet = L.feet →
      (∀ i, i ≠ 0 → M.path i = L.path i) →
      ∀ a b, M.ExposedAt a → M.ExposedAt b → a = b)
    {X Y T R : Graph V E} {x y v : V}
    (hX : IsGraphPathWithEnds (L.path 0) X (L.left 0) x)
    (hY : IsGraphPathWithEnds (L.path 0) Y y (L.right 0))
    (hT : IsGraphPathWithEnds (L.path 0) T x y)
    (hXY : Disjoint V(X) V(Y)) (hTX : V(T) ∩ V(X) ⊆ {x})
    (hTY : V(T) ∩ V(Y) ⊆ {y})
    (hv : v ∈ V(T) \ {x, y}) (hexp : L.ExposedAt v)
    (hR : IsGraphPathWithEnds S.G R x y) (hRi : Disjoint (V(R) \ {x, y}) L.frame) :
    False := by
  obtain ⟨H, z, _, hH, hHi, hz⟩ := hexp
  have hz₀ := (L.middle_contact_not_on_crossing hk hz).2
  obtain ⟨M, hf, hp, _, hM⟩ := L.contacts_after_bypass hX hY hT hXY hTX hTY hv hH hHi hz₀ hR hRi
  have hzM := L.middleContact_of_same_ordinary_bumps M hf hp hz hk
  have exposeAt (p : V) (hm : p ∈ ({x, y} : Set V)) : M.ExposedAt p := by
    obtain ⟨h₀, Q, hQ, hQi⟩ := hM p hm
    exact ⟨Q, z, h₀, hQ, hQi, hzM⟩
  exact Set.disjoint_left.mp hXY hX.right_mem
    ((hone M hf hp x y (exposeAt x (Or.inl rfl)) (exposeAt y (Or.inr rfl))).symm ▸ hY.left_mem)

/-- A frame bridge cannot bypass a vertex chosen to minimise the path
length to the right foot among clean attachments to a fixed contact.
The rerouting retains the terminal subpath from the right end of the
bridge to the right foot. -/
theorem Leap.no_bypass_of_minimal_contact {k : ℕ} (L : Leap S k)
    {X Y T R H Tail : Graph V E} {x y v z : V}
    (hX : IsGraphPathWithEnds (L.path 0) X (L.left 0) x)
    (hY : IsGraphPathWithEnds (L.path 0) Y y (L.right 0))
    (hT : IsGraphPathWithEnds (L.path 0) T x y)
    (hXY : Disjoint V(X) V(Y)) (hTX : V(T) ∩ V(X) ⊆ {x})
    (hTY : V(T) ∩ V(Y) ⊆ {y}) (hv : v ∈ V(T) \ {x, y})
    (hTail : IsGraphPathWithEnds (L.path 0) Tail v (L.right 0))
    (hH : IsGraphPathWithEnds S.G H v z) (hHi : Disjoint (V(H) \ {v, z}) L.frame)
    (hz : z ∉ V(L.path 0))
    (hbest : ∀ (M : Leap S k) (p : V) (D Q : Graph V E), M.feet = L.feet →
      (∀ i, i ≠ 0 → M.path i = L.path i) →
      IsGraphPathWithEnds (M.path 0) D p (M.right 0) →
      IsGraphPathWithEnds S.G Q p z → Disjoint (V(Q) \ {p, z}) M.frame →
      V(Tail).ncard ≤ V(D).ncard)
    (hR : IsGraphPathWithEnds S.G R x y) (hRi : Disjoint (V(R) \ {x, y}) L.frame) :
    False := by
  obtain ⟨M, hf, hp, hY', hM⟩ := L.contacts_after_bypass hX hY hT hXY hTX hTY hv hH hHi hz hR hRi
  obtain ⟨_, Q, hQ, hQi⟩ := hM y (Or.inr rfl)
  have hYpath : IsGraphPathWithEnds (M.path 0) Y y (M.right 0) := by
    simpa only [Leap.right, hf] using hY.of_le hY'
  have hbound := hbest M y Y Q hf hp hYpath hQ hQi
  obtain ⟨_, U, _, _, _, hU, _, _, _⟩ := hT.exists_split_at hv.1
  have hUY : V(U) ∩ V(Y) = {y} := subset_antisymm
    (fun _ h => hTY ⟨hU.le.vertexSet_mono h.1, h.2⟩)
    (singleton_subset_iff.mpr ⟨hU.right_mem, hY.left_mem⟩)
  have hjoin := (hU.mono hT.le).subgraphUnion hY hUY
  have hEq := eq_of_isGraphPathWithEnds_le
    (L.bump 0).1.1 (hTail.mono (L.bump 0).1.1.le) hTail.le
    (hjoin.mono (L.bump 0).1.1.le) hjoin.le
  have hYproper : V(Y) ⊂ V(Tail) := by
    rw [hEq, vertexSet_subgraphUnion]
    refine (ssubset_iff_of_subset subset_union_right).mpr ⟨v, Or.inl hU.left_mem, ?_⟩
    exact fun h => hv.2 (Or.inr (hTY ⟨hv.1, h⟩))
  exact (not_lt_of_ge hbound) (ncard_lt_ncard hYproper hTail.vertexSet_finite)

/-- Among the three middle bumps of a length-five leap there is one
that can be discarded while retaining the witnesses of two exposed
vertices. The crossing bump and both extreme bumps are unchanged. -/
theorem Leap.restrict_exposures_to_four (L : Leap S 5) {x y : V}
    (hx : L.ExposedAt x) (hy : L.ExposedAt y) :
    ∃ M : Leap S 4, M.path 0 = L.path 0 ∧ M.path 1 = L.path 1 ∧
      M.path (Fin.last 4) = L.path (Fin.last 5) ∧ M.ExposedAt x ∧ M.ExposedAt y := by
  obtain ⟨X, a, hx, hX, hXi, ha⟩ := hx
  obtain ⟨Y, b, hy, hY, hYi, hb⟩ := hy
  have locate {z : V} (hz : L.MiddleContact 1 (Fin.last 5) z) :
      ∃ i : Fin 6, z ∈ L.middleBoundary 1 (Fin.last 5) ∨
        (1 < i ∧ i < Fin.last 5 ∧ z ∈ V(L.path i)) := by
    rcases hz with h | ⟨i, h₁i, hi₅, hi⟩
    · exact ⟨0, Or.inl h⟩
    · exact ⟨i, Or.inr ⟨h₁i, hi₅, hi⟩⟩
  obtain ⟨i, hi⟩ := locate ha
  obtain ⟨j, hj⟩ := locate hb
  let F : Finset (Fin 6) := {2, 3, 4}
  have hc : ({i, j} : Finset (Fin 6)).card < F.card := by
    have h : ({i, j} : Finset (Fin 6)).card ≤ 2 := by
      by_cases e : i = j <;> simp [e]
    have hF : F.card = 3 := by decide
    omega
  obtain ⟨d, hdF, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have h₁d : (1 : Fin 6) < d := by
    simp [F] at hdF
    rcases hdF with rfl | rfl | rfl <;> decide
  have hd₅ : d < Fin.last 5 := by
    simp [F] at hdF
    rcases hdF with rfl | rfl | rfl <;> decide
  have hf := Fin.strictMono_succAbove d
  have hf₀ := Fin.succAbove_ne_zero_zero ((show (0 : Fin 6) < d from lt_trans (by decide) h₁d).ne')
  have hf₁ : d.succAbove (1 : Fin 5) = (1 : Fin 6) :=
    Fin.succAbove_of_castSucc_lt d 1 h₁d
  have hf₄ := Fin.succAbove_ne_last_last hd₅.ne
  obtain ⟨M, hM⟩ := L.restrict d.succAbove hf hf₀
  have hframe : M.frame ⊆ L.frame := by
    rintro w (hw | hw)
    · exact Or.inl hw
    · obtain ⟨r, hr⟩ := mem_iUnion.mp hw
      exact Or.inr (mem_iUnion.mpr ⟨d.succAbove r, (hM r).1 ▸ hr⟩)
  have hM₀ : M.path 0 = L.path 0 := (hM 0).1.trans (congrArg L.path hf₀)
  have hM₁ : M.path 1 = L.path 1 := (hM 1).1.trans (congrArg L.path hf₁)
  have hM₄ : M.path (Fin.last 4) = L.path (Fin.last 5) :=
    (hM (Fin.last 4)).1.trans (congrArg L.path hf₄)
  have retain {w : V} {s : Fin 6} (hs : s ≠ d)
      (hw : w ∈ L.middleBoundary 1 (Fin.last 5) ∨
        (1 < s ∧ s < Fin.last 5 ∧ w ∈ V(L.path s))) :
      M.MiddleContact 1 (Fin.last 4) w := by
    rcases hw with hw | ⟨h₁s, hs₅, hws⟩
    · exact Or.inl (by
        simpa only [Leap.middleBoundary, (hM 1).2.1, (hM 1).2.2,
          (hM (Fin.last 4)).2.1, (hM (Fin.last 4)).2.2, hf₁, hf₄] using hw)
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hs
      exact Or.inr ⟨r, hf.lt_iff_lt.mp (hf₁.symm ▸ hr.symm ▸ h₁s),
        hf.lt_iff_lt.mp (hf₄.symm ▸ hr.symm ▸ hs₅),
        ((hM r).1.trans (congrArg L.path hr)).symm ▸ hws⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  exact ⟨M, hM₀, hM₁, hM₄,
    ⟨X, a, hM₀.symm ▸ hx, hX, hXi.mono_right hframe, retain (Ne.symm hd.1) hi⟩,
    ⟨Y, b, hM₀.symm ▸ hy, hY, hYi.mono_right hframe, retain (Ne.symm hd.2) hj⟩⟩

/-- The side of an ordinary bump reached by extending a frame contact
along a boundary stub disjoint from the crossing bump. -/
def Leap.StubSide {k : ℕ} (L : Leap S k) (i : Fin (k + 1)) (a b x : V) : Prop :=
  ∃ P z, L.JumpStub P x z ∧ Disjoint V(P) V(L.path 0) ∧
    Disjoint V(P) V(L.path i) ∧ z ∈ S.Ω.interval a b

theorem Leap.frame_contact_has_side_stub {k : ℕ} (L : Leap S k)
    {i : Fin (k + 1)} (hi : i ≠ 0) {x : V}
    (hx : x ∈ L.frame) (hx₀ : x ∉ V(L.path 0)) (hxi : x ∉ V(L.path i)) :
    L.StubSide i (L.right i) (L.left i) x ∨ L.StubSide i (L.left i) (L.right i) x := by
  rcases hx with hx | hx
  · obtain ⟨P, hP, hPV⟩ := L.jump_stub_at_boundary hx
    have hD₀ : Disjoint V(P) V(L.path 0) := hPV ▸ disjoint_singleton_left.mpr hx₀
    have hDi : Disjoint V(P) V(L.path i) := hPV ▸ disjoint_singleton_left.mpr hxi
    have e₁ : x ≠ L.left i := fun e => hxi (e.symm ▸ (L.bump i).1.1.left_mem)
    have e₂ : x ≠ L.right i := fun e => hxi (e.symm ▸ (L.bump i).1.1.right_mem)
    rcases S.Ω.mem_interval_or_interval_swap (L.bump i).1.2.2.1 (L.bump i).1.2.2.2
      hx (L.bump i).1.2.1 e₁ e₂ with h | h
    · exact Or.inr ⟨P, x, hP, hD₀, hDi, h⟩
    · exact Or.inl ⟨P, x, hP, hD₀, hDi, h⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hj₀ : j ≠ 0 := fun e => hx₀ (e ▸ hj)
    have hji : j ≠ i := fun e => hxi (e ▸ hj)
    obtain ⟨P, z, hP, hPj, hz⟩ := L.exists_jump_stub hj
    have hD₀ := (L.disjoint hj₀).mono_left hPj.vertexSet_mono
    have hDi := (L.disjoint hji).mono_left hPj.vertexSet_mono
    have order {r s : Fin (k + 1)} (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r < s) :
        S.Ω.IsClockwiseSeq [L.left r, L.left s, L.right s, L.right r] :=
      clockwise_map_of_increasing L.clockwise
        (I := [leapLeft r, leapLeft s, leapRight s, leapRight r])
        (List.isChain_iff_pairwise.mp (by
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          have := s.isLt
          simp only [Fin.lt_def, Leap.left_val, Leap.right_val hr, Leap.right_val hs] at *
          omega))
    rcases lt_or_gt_of_ne hji with hjlt | hjgt
    · have hcc := order hj₀ hi hjlt
      refine Or.inl ⟨P, z, hP, hD₀, hDi, ?_⟩
      rcases hz with rfl | rfl
      · exact S.Ω.mem_interval_rotate_right
          (S.Ω.mem_interval_of_lt hcc (i₁ := 0) (i₂ := 1) (i₃ := 2)
            (by decide) (by decide) (by simp))
      · exact S.Ω.mem_interval_rotate_left
          (S.Ω.mem_interval_of_lt hcc (i₁ := 1) (i₂ := 2) (i₃ := 3)
            (by decide) (by decide) (by simp))
    · have hcc := order hi hj₀ hjgt
      refine Or.inr ⟨P, z, hP, hD₀, hDi, ?_⟩
      rcases hz with rfl | rfl
      · exact S.Ω.mem_interval_of_lt hcc (i₁ := 0) (i₂ := 1) (i₃ := 3)
          (by decide) (by decide) (by simp)
      · exact S.Ω.mem_interval_of_lt hcc (i₁ := 0) (i₂ := 2) (i₃ := 3)
          (by decide) (by decide) (by simp)

/-- The part of Lemma 4.5 that extracts the offending frame path.
If bridges across the two sides of an ordinary bump cannot meet the
remaining crossing bump, no path links the boundary intervals while
avoiding the ordinary bump and the deleted vertex. -/
theorem Leap.no_jump_after_deleting_of_frame_separation {k : ℕ}
    (L : Leap S k) (hk : 2 ≤ k) (hno : ¬ HasSocietyObstruction S)
    {i : Fin (k + 1)} (hi : i ≠ 0)
    {A B : Set V} {v : V}
    (hsplit : V(L.path 0) \ {v} ⊆ A ∪ B)
    (hsep : ∀ (R : Graph V E) (x y : V), IsGraphPathWithEnds S.G R x y →
      Disjoint (V(R) \ {x, y}) L.frame → v ∉ V(R) →
      x ∈ L.frame → y ∈ L.frame →
      (x ∈ A ∨ L.StubSide i (L.right i) (L.left i) x) →
      (y ∈ B ∨ L.StubSide i (L.left i) (L.right i) y) →
      x ∉ V(L.path 0) ∧ y ∉ V(L.path 0))
    (hA : A ⊆ V(L.path 0)) (hB : B ⊆ V(L.path 0))
    {Q : Graph V E} {a b : V}
    (hQ : IsGraphPathWithEnds S.G Q a b) (hv : v ∉ V(Q)) (hQi : Disjoint V(Q) V(L.path i))
    (ha : a ∈ S.Ω.interval (L.right i) (L.left i)) (hb : b ∈ S.Ω.interval (L.left i) (L.right i))
    (ha_side : a ∈ V(L.path 0) → a ∈ A) (hb_side : b ∈ V(L.path 0) → b ∈ B) : False := by
  let X := {p ∈ L.frame | p ∈ A ∨ L.StubSide i (L.right i) (L.left i) p}
  let Y := {p ∈ L.frame | p ∈ B ∨ L.StubSide i (L.left i) (L.right i) p}
  have boundary_stub {p r s : V} (hp : p ∈ V(Q)) (h : p ∈ S.Ω.interval r s)
      (h₀ : p ∉ V(L.path 0)) : L.StubSide i r s p := by
    obtain ⟨T, hT, hV⟩ := L.jump_stub_at_boundary h.1.1
    refine ⟨T, p, hT, hV ▸ disjoint_singleton_left.mpr h₀, ?_, h⟩
    exact hV ▸ disjoint_singleton_left.mpr (Set.disjoint_left.mp hQi hp)
  have haX : a ∈ X := by
    by_cases h : a ∈ V(L.path 0)
    · exact ⟨Or.inl ha.1.1, Or.inl (ha_side h)⟩
    · exact ⟨Or.inl ha.1.1, Or.inr (boundary_stub hQ.left_mem ha h)⟩
  have hbY : b ∈ Y := by
    by_cases h : b ∈ V(L.path 0)
    · exact ⟨Or.inl hb.1.1, Or.inl (hb_side h)⟩
    · exact ⟨Or.inl hb.1.1, Or.inr (boundary_stub hQ.right_mem hb h)⟩
  obtain ⟨x, hx, y, hy, R, hRQ, hR⟩ := hQ.exists_isFromToPathWithEnds haX hbY
  have hRi : Disjoint (V(R) \ {x, y}) L.frame := by
    refine Set.disjoint_left.mpr fun w hw hwF => ?_
    have hwQ := hRQ.vertexSet_mono hw.1
    have finish (h : w ∈ X ∨ w ∈ Y) : False := by
      rcases h with h | h
      · exact hw.2 (Or.inl (show w ∈ ({x} : Set V) from hR.2.1 ▸ ⟨hw.1, h⟩))
      · exact hw.2 (Or.inr (show w ∈ ({y} : Set V) from hR.2.2 ▸ ⟨hw.1, h⟩))
    by_cases hw₀ : w ∈ V(L.path 0)
    · exact finish ((hsplit ⟨hw₀, fun e => hv (e ▸ hwQ)⟩).elim
        (fun h => Or.inl ⟨hwF, Or.inl h⟩) (fun h => Or.inr ⟨hwF, Or.inl h⟩))
    · exact finish ((L.frame_contact_has_side_stub hi hwF hw₀ (Set.disjoint_left.mp hQi hwQ)).elim
        (fun h => Or.inl ⟨hwF, Or.inr h⟩) (fun h => Or.inr ⟨hwF, Or.inr h⟩))
  obtain ⟨hx₀, hy₀⟩ := hsep R x y hR.1 hRi (fun h => hv (hRQ.vertexSet_mono h)) hx.1 hy.1 hx.2 hy.2
  obtain ⟨U, u, hU, hU₀, hUi, hu⟩ := hx.2.resolve_left (fun h => hx₀ (hA h))
  obtain ⟨W, w, hW, hW₀, hWi, hw⟩ := hy.2.resolve_left (fun h => hy₀ (hB h))
  exact hno (L.obstruction_of_frame_bridge hk hi hR.1 hRi hU hW hU₀ hW₀ hUi hWi
    (S.Ω.crosses_iff_interval.mpr (Or.inr ⟨hw, hu⟩)))

private theorem Leap.exposure_of_path_meeting_crossing {k : ℕ} (L : Leap S k)
    {Q : Graph V E} {a b x : V} (hQ : IsGraphPathWithEnds S.G Q a b)
    (ha : a ∈ S.Ω.bar) (hx : x ∈ V(Q) ∩ V(L.path 0))
    (hcontact : ∀ w ∈ V(Q) ∩ L.ordinaryFrame, L.MiddleContact 1 (Fin.last k) w) :
    ∃ p ∈ V(Q), L.ExposedAt p := by
  obtain ⟨T, _, hT, _⟩ := hQ.exists_subpath hx.1 hQ.left_mem
  obtain ⟨p, hp, q, hq, U, hU, hUP⟩ :=
    hT.exists_isFromToPathWithEnds hx.2 (show a ∈ L.ordinaryFrame from Or.inl ha)
  have hUQ := hU.trans hT.le
  refine ⟨p, hUQ.vertexSet_mono hUP.1.left_mem, U, q, hp, hUP.1.mono hQ.le, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun w hw hwF => ?_
    rw [L.frame_eq_ordinaryFrame_union] at hwF
    rcases hwF with hwF | hwF
    · exact hw.2 (Or.inr (show w ∈ ({q} : Set V) from hUP.2.2 ▸ ⟨hw.1, hwF⟩))
    · exact hw.2 (Or.inl (show w ∈ ({p} : Set V) from hUP.2.1 ▸ ⟨hw.1, hwF⟩))
  · exact hcontact q ⟨hUQ.vertexSet_mono hUP.1.right_mem, hq⟩

/-- A regional cross whose ordinary-frame contacts all lie in the
middle of the leap already gives an obstruction if it avoids the
only possible exposed vertex. -/
theorem Leap.obstruction_of_middle_region_cross {k : ℕ} (L : Leap S k)
    {P Q : Graph V E} {a b c d v : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hclock : S.Ω.IsClockwiseSeq [L.left 0, a, b, L.right 0, c, d])
    (hPcontact : ∀ w ∈ V(P) ∩ L.ordinaryFrame, L.MiddleContact 1 (Fin.last k) w)
    (hQcontact : ∀ w ∈ V(Q) ∩ L.ordinaryFrame, L.MiddleContact 1 (Fin.last k) w)
    (hunique : ∀ p, L.ExposedAt p → p = v) (havoid : v ∉ V(P) ∪ V(Q)) :
    HasSocietyObstruction S := by
  have avoid {R : Graph V E} {x y : V} (hR : IsBump S R x y)
      (hRcontact : ∀ w ∈ V(R) ∩ L.ordinaryFrame, L.MiddleContact 1 (Fin.last k) w)
      (hv : v ∉ V(R)) : Disjoint V(R) V(L.path 0) := by
    refine Set.disjoint_left.mpr fun w hw hw₀ => ?_
    obtain ⟨p, hp, he⟩ :=
      L.exposure_of_path_meeting_crossing hR.1.1 hR.1.2.2.1 ⟨hw, hw₀⟩ hRcontact
    exact hv (hunique p he ▸ hp)
  have hP₀ := avoid hP hPcontact (fun h => havoid (Or.inl h))
  have hQ₀ := avoid hQ hQcontact (fun h => havoid (Or.inr h))
  refine Or.inr (Or.inl ⟨![L.left 0, a, b], ![L.right 0, c, d], ![L.path 0, P, Q],
    hclock, ?_, ?_⟩)
  · intro i
    fin_cases i
    · exact L.bump 0
    · exact hP
    · exact hQ
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact hP₀ | exact hP₀.symm
      | exact hQ₀ | exact hQ₀.symm
      | exact hPQ | exact hPQ.symm

private theorem Leap.frame_path_contacts {k : ℕ} (L : Leap S k)
    {R : Graph V E} {x y : V} (hR : Disjoint (V(R) \ {x, y}) L.frame) :
    V(R) ∩ L.frame ⊆ {x, y} := by
  intro z hz
  by_contra h
  exact disjoint_left.mp hR ⟨hz.1, h⟩ hz.2

private theorem Leap.crossing_mem_frame {k : ℕ} (L : Leap S k) :
    V(L.path 0) ⊆ L.frame := by
  rw [L.frame_eq_ordinaryFrame_union]
  exact subset_union_right

private theorem Leap.flip_frame_for_exposure {k : ℕ} (L : Leap S k) :
    L.flip.frame = L.frame := by
  rw [L.flip.frame_eq_ordinaryFrame_union, L.frame_eq_ordinaryFrame_union,
    L.flip_ordinaryFrame, L.flip_crossing.1]

private theorem Leap.first_and_last_ordinary {k : ℕ} (hk : 3 ≤ k) :
    (0 : Fin (k + 1)) < 1 ∧ (1 : Fin (k + 1)) < Fin.last k := by
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_one', Fin.val_last]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem Leap.ordinary_nested_feet {k : ℕ} (L : Leap S k)
    {i j : Fin (k + 1)} (hi : i ≠ 0) (hij : i < j) :
    S.Ω.IsClockwiseSeq [L.left i, L.left j, L.right j, L.right i] := by
  have hj : j ≠ 0 := fun e => (Fin.zero_le i).not_gt (e ▸ hij)
  exact clockwise_map_of_increasing L.clockwise
    (I := [leapLeft i, leapLeft j, leapRight j, leapRight i])
    (List.isChain_iff_pairwise.mp (by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      have := j.isLt
      simp only [Fin.lt_def, Leap.left_val, Leap.right_val hi, Leap.right_val hj] at *
      omega))

private theorem Leap.exposure_of_intersecting_paths {k : ℕ} (L : Leap S k)
    {R H : Graph V E} {x y v z : V} (hx : x ∈ V(L.path 0))
    (hR : IsGraphPathWithEnds S.G R x y) (hRi : Disjoint (V(R) \ {x, y}) L.frame)
    (hH : L.IsExposurePath H v z) (hv : v ∉ V(R)) (hy : y ∉ V(H))
    (hRH : (V(R) ∩ V(H)).Nonempty) : L.ExposedAt x := by
  obtain ⟨m, hm, D, U, _, _, hD, hU, _, hDU, _, _⟩ := hR.exists_first_split_at_mem hRH
  have hDy : y ∉ V(D) := by
    intro h
    have he : y ∈ ({m} : Set V) := hDU ▸ ⟨h, hU.right_mem⟩
    exact hy (he.symm ▸ hm.2)
  obtain ⟨P, T, _, _, hP, hT, _, hPT, _⟩ := hH.path.exists_split_at hm.2
  have hTv : v ∉ V(T) := by
    intro h
    have he : v ∈ ({m} : Set V) := hPT ▸ ⟨hP.left_mem, h⟩
    exact hv (he.symm ▸ hm.1)
  obtain ⟨Q, hQ, hQi⟩ := path_after_join (hD.mono hR.le) (hT.mono hH.path.le)
    (fun _ hw => Or.inl ((L.frame_path_contacts hRi ⟨hD.le.vertexSet_mono hw.1, hw.2⟩).resolve_right
      (fun e => hDy (e ▸ hw.1))))
    (fun _ hw => Or.inr ((L.frame_path_contacts hH.interior ⟨hT.le.vertexSet_mono hw.1, hw.2⟩).resolve_left
      (fun e => hTv (e ▸ hw.1))))
  exact ⟨Q, z, hx, hQ, hQi, hH.contact⟩

private theorem Leap.no_inner_attachment_before_exposure {k : ℕ} (L : Leap S (k + 1))
    (hk : 3 ≤ k + 1) (hno : ¬ HasSocietyObstruction S)
    {X Y R H : Graph V E} {x y v z : V} (hunique : ∀ p, L.ExposedAt p → p = v)
    (hX : IsGraphPathWithEnds (L.path 0) X (L.left 0) x)
    (hY : IsGraphPathWithEnds (L.path 0) Y (L.right 0) v)
    (hXY : Disjoint V(X) V(Y))
    (hR : IsGraphPathWithEnds S.G R x y) (hRi : Disjoint (V(R) \ {x, y}) L.frame)
    (hH : L.IsExposurePath H v z) (hv : v ∉ V(R)) (hy₀ : y ∉ V(L.path 0))
    (hy : y ∈ V(L.path (Fin.last (k + 1))) ∨
      y ∈ S.Ω.interval (L.left (Fin.last (k + 1))) (L.right (Fin.last (k + 1)))) : False := by
  obtain ⟨h₁, h₁k⟩ := Leap.first_and_last_ordinary hk
  have hyOrd : y ∈ L.ordinaryFrame := hy.elim
    (fun h => Or.inr (mem_iUnion.mpr ⟨⟨_, (h₁.trans h₁k).ne'⟩, h⟩))
    (fun h => Or.inl h.1.1)
  have hzy : z ≠ y := by
    intro e
    have hx : L.ExposedAt x := ⟨R, y, hX.le.vertexSet_mono hX.right_mem, hR, hRi, e ▸ hH.contact⟩
    exact hv (hunique x hx ▸ hR.left_mem)
  have hyH : y ∉ V(H) := by
    intro hm
    have hc : y = v ∨ y = z :=
      L.frame_path_contacts hH.interior ⟨hm, by
        rw [L.frame_eq_ordinaryFrame_union]
        exact Or.inl hyOrd⟩
    exact hc.elim (fun e => hv (e ▸ hR.right_mem)) hzy.symm
  have hd : Disjoint V(R) V(H) := by
    by_contra hn
    have he := L.exposure_of_intersecting_paths (hX.le.vertexSet_mono hX.right_mem)
      hR hRi hH hv hyH (not_disjoint_iff_nonempty_inter.mp hn)
    exact hv (hunique x he ▸ hR.left_mem)
  apply hno
  rcases hy with hy | hy
  · exact L.obstruction_of_inside_and_middle_attachments h₁ h₁k hX hY hXY hR hH.path hd
      hy hH.contact hRi hH.interior
  · have hF := L.flip_frame_for_exposure
    have h₀ := L.flip_crossing
    have houter := L.flip_outside hk
    exact L.flip.obstruction_of_outer_gap_attachment hk
      (by rwa [h₀.1, h₀.2.2]) (by rwa [h₀.1, h₀.2.1]) hXY
      hR hH.path hd (hF.symm ▸ hRi) (hF.symm ▸ hH.interior)
      (by rwa [houter.2.1, houter.2.2]) (h₀.1.symm ▸ hy₀)
      (L.flip_middleContact hk hH.contact)

private theorem Leap.ordinary_zone_cases {k : ℕ} (L : Leap S k) (hk : 3 ≤ k)
    {b : V} (hb : b ∈ L.ordinaryFrame) :
    (b ∈ V(L.path 1) ∨ b ∈ S.Ω.interval (L.right 1) (L.left 1)) ∨
    L.MiddleContact 1 (Fin.last k) b ∨
    (b ∈ V(L.path (Fin.last k)) ∨
      b ∈ S.Ω.interval (L.left (Fin.last k)) (L.right (Fin.last k))) := by
  obtain ⟨h₁, h₁k⟩ := Leap.first_and_last_ordinary hk
  rcases hb with hb | hb
  · let hK := L.bump (Fin.last k)
    by_cases hbk : b ∈ V(L.path (Fin.last k))
    · exact Or.inr (Or.inr (Or.inl hbk))
    have ne_l : b ≠ L.left (Fin.last k) := fun e => hbk (e.symm ▸ hK.1.1.left_mem)
    have ne_r : b ≠ L.right (Fin.last k) := fun e => hbk (e.symm ▸ hK.1.1.right_mem)
    rcases S.Ω.mem_interval_or_interval_swap hK.1.2.2.1 hK.1.2.2.2 hb hK.1.2.1 ne_l ne_r
      with hin | hout
    · exact Or.inr (Or.inr (Or.inr hin))
    have ord := L.ordinary_nested_feet h₁.ne' h₁k
    have hv : L.right 1 ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)) :=
      S.Ω.mem_interval_rotate_left
      (S.Ω.mem_interval_of_lt ord (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp))
    have hu : L.left 1 ∈ S.Ω.interval (L.right 1) (L.left (Fin.last k)) :=
      S.Ω.mem_interval_rotate_right
      (S.Ω.mem_interval_of_lt ord (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp))
    rw [S.Ω.interval_eq_union_of_mem hv] at hout
    rcases hout with (h | h) | h
    · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl ((show b = L.right 1 from h).symm ▸ (L.bump 1).1.1.right_mem))
    rw [S.Ω.interval_eq_union_of_mem hu] at h
    rcases h with (h | h) | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl ((show b = L.left 1 from h).symm ▸ (L.bump 1).1.1.left_mem))
    · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
  · obtain ⟨⟨j, hj₀⟩, hj⟩ := mem_iUnion.mp hb
    rcases eq_or_ne j 1 with rfl | hj₁
    · exact Or.inl (Or.inl hj)
    rcases eq_or_ne j (Fin.last k) with rfl | hjk
    · exact Or.inr (Or.inr (Or.inl hj))
    have hlt : 1 < j := by
      have h₀ := Fin.val_ne_of_ne hj₀
      have h₁ := Fin.val_ne_of_ne hj₁
      simp only [Fin.lt_def, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (show 1 < k + 1 by omega)] at *
      omega
    exact Or.inr (Or.inl (Or.inr ⟨j, hlt, (Fin.le_last _).lt_of_ne hjk, hj⟩))

private theorem Leap.stub_towards_inside {k : ℕ} (L : Leap S k) (hk : 3 ≤ k)
    {i : Fin (k + 1)} (hi : i ≠ 0) {y : V} (hy : L.StubSide i (L.left i) (L.right i) y) :
    y ∉ V(L.path 1) ∪ S.Ω.interval (L.right 1) (L.left 1) := by
  obtain ⟨T, z, hT, _, hTi, hz⟩ := hy
  obtain ⟨h₁, _⟩ := Leap.first_and_last_ordinary hk
  rcases eq_or_ne i 1 with rfl | hi₁
  · rintro (h | h)
    · exact disjoint_left.mp hTi hT.path.left_mem h
    · exact disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) h
        ((hT.clean ⟨hT.path.left_mem, h.1.1⟩).symm ▸ hz)
  have h₁i : 1 < i := by
    have h₀ := Fin.val_ne_of_ne hi
    have h₁ := Fin.val_ne_of_ne hi₁
    simp only [Fin.lt_def, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (show 1 < k + 1 by omega)] at *
    omega
  rintro (h | h)
  · have hz₁ := hT.touches 1 (fun hd => disjoint_left.mp hd hT.path.left_mem h)
    exact L.outside_bump_excludes_inner_region h₁ h₁i hz₁ (Or.inr (Or.inr hz))
  · have ord := L.ordinary_nested_feet h₁.ne' h₁i
    have hu := S.Ω.mem_interval_of_lt ord (i₁ := 0) (i₂ := 1) (i₃ := 3)
      (by decide) (by decide) (by simp)
    have hv := S.Ω.mem_interval_of_lt ord (i₁ := 1) (i₂ := 2) (i₃ := 3)
      (by decide) (by decide) (by simp)
    have hzy : z = y := (hT.clean ⟨hT.path.left_mem, h.1.1⟩).symm
    exact disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) h
      (hzy ▸ S.Ω.interval_subset_interval_right hu (S.Ω.interval_subset_interval_left hv hz))

private theorem Leap.stub_towards_outside {k : ℕ} (L : Leap S k)
    {i : Fin (k + 1)} (hi : i ≠ 0) {y : V} (hy : L.StubSide i (L.right i) (L.left i) y) :
    y ∉ V(L.path (Fin.last k)) ∪ S.Ω.interval (L.left (Fin.last k)) (L.right (Fin.last k)) := by
  obtain ⟨T, z, hT, _, hTi, hz⟩ := hy
  rcases eq_or_ne i (Fin.last k) with rfl | hne
  · rintro (h | h)
    · exact disjoint_left.mp hTi hT.path.left_mem h
    · exact disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) h
        ((hT.clean ⟨hT.path.left_mem, h.1.1⟩).symm ▸ hz)
  have hlt := (Fin.le_last i).lt_of_ne hne
  rintro (h | h)
  · have hz₁ := hT.touches (Fin.last k) (fun hd => disjoint_left.mp hd hT.path.left_mem h)
    exact L.inside_bump_excludes_outer_region ((Fin.zero_le i).lt_of_ne hi.symm) hlt hz₁
      (Or.inr (Or.inr hz))
  · have ord := L.ordinary_nested_feet hi hlt
    have hu := S.Ω.mem_interval_of_lt ord (i₁ := 0) (i₂ := 1) (i₃ := 3)
      (by decide) (by decide) (by simp)
    have hv := S.Ω.mem_interval_of_lt ord (i₁ := 1) (i₂ := 2) (i₃ := 3)
      (by decide) (by decide) (by simp)
    have hzy : z = y := (hT.clean ⟨hT.path.left_mem, h.1.1⟩).symm
    exact disjoint_left.mp (S.Ω.disjoint_interval_swap _ _)
      (S.Ω.interval_subset_interval_right hu (S.Ω.interval_subset_interval_left hv h))
      (hzy ▸ hz)

private theorem Leap.crossing_feet_on_sides {k : ℕ} (L : Leap S k)
    {i : Fin (k + 1)} (hi : i ≠ 0) :
    L.left 0 ∈ S.Ω.interval (L.right i) (L.left i) ∧
    L.right 0 ∈ S.Ω.interval (L.left i) (L.right i) := by
  have ord : S.Ω.IsClockwiseSeq [L.left 0, L.left i, L.right 0, L.right i] :=
    clockwise_map_of_increasing L.clockwise
      (I := [leapLeft 0, leapLeft i, leapRight 0, leapRight i])
      (List.isChain_iff_pairwise.mp (by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        have hipos := Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))
        have := i.isLt
        simp only [Fin.lt_def, Leap.left_val, Leap.right_zero, Leap.right_val hi, Fin.val_zero]
        omega))
  exact ⟨S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt ord (i₁ := 0) (i₂ := 1) (i₃ := 3)
    (by decide) (by decide) (by simp)),
    S.Ω.mem_interval_of_lt ord (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)⟩

private theorem Leap.sections_through_split_vertex {k : ℕ} (L : Leap S k)
    {A B : Graph V E} {x y v : V}
    (hA : IsGraphPathWithEnds (L.path 0) A (L.left 0) v)
    (hB : IsGraphPathWithEnds (L.path 0) B v (L.right 0)) (hAB : V(A) ∩ V(B) = {v})
    (hx : x ∈ V(A)) (hy : y ∈ V(B)) (hxv : x ≠ v) (hyv : y ≠ v) :
    ∃ X Y T : Graph V E, IsGraphPathWithEnds (L.path 0) X (L.left 0) x ∧
      IsGraphPathWithEnds (L.path 0) Y y (L.right 0) ∧ IsGraphPathWithEnds (L.path 0) T x y ∧
      Disjoint V(X) V(Y) ∧ V(T) ∩ V(X) ⊆ {x} ∧ V(T) ∩ V(Y) ⊆ {y} ∧ v ∈ V(T) \ {x, y} := by
  obtain ⟨X, P, hxA, hpA, hX, hP, _, hXP, _⟩ := hA.exists_split_at hx
  obtain ⟨Q, Y, hqB, hyB, hQ, hY, _, hQY, _⟩ := hB.exists_split_at hy
  have hvX : v ∉ V(X) := fun h => hxv (show v ∈ ({x} : Set V) from hXP ▸ ⟨h, hP.right_mem⟩).symm
  have hvY : v ∉ V(Y) := fun h => hyv (show v ∈ ({y} : Set V) from hQY ▸ ⟨hQ.left_mem, h⟩).symm
  have hPQ : V(P) ∩ V(Q) = {v} := subset_antisymm
    (fun _ h => hAB ▸ ⟨hpA.vertexSet_mono h.1, hqB.vertexSet_mono h.2⟩)
    (singleton_subset_iff.mpr ⟨hP.right_mem, hQ.left_mem⟩)
  have hT := (hP.mono hA.le).subgraphUnion (hQ.mono hB.le) hPQ
  have hXY : Disjoint V(X) V(Y) := by
    refine disjoint_left.mpr fun w hx hy => ?_
    have e : w ∈ ({v} : Set V) := hAB ▸ ⟨hxA.vertexSet_mono hx, hyB.vertexSet_mono hy⟩
    exact hvX (e ▸ hx)
  refine ⟨X, Y, _, hX.mono hA.le, hY.mono hB.le, hT, hXY, ?_, ?_, ?_⟩
  · rintro w ⟨h | h, hw⟩
    · exact hXP ▸ ⟨hw, h⟩
    · exact (hvX ((show w ∈ ({v} : Set V) from hAB ▸ ⟨hxA.vertexSet_mono hw, hqB.vertexSet_mono h⟩) ▸ hw)).elim
  · rintro w ⟨h | h, hw⟩
    · exact (hvY ((show w ∈ ({v} : Set V) from hAB ▸ ⟨hpA.vertexSet_mono h, hyB.vertexSet_mono hw⟩) ▸ hw)).elim
    · exact hQY ▸ ⟨h, hw⟩
  · exact ⟨Or.inl hP.right_mem, fun h => h.elim hxv.symm hyv.symm⟩

private theorem Leap.exposure_on_flip {k : ℕ} (L : Leap S k) (hk : 3 ≤ k)
    {x : V} (h : L.ExposedAt x) : L.flip.ExposedAt x := by
  obtain ⟨R, z, hx, hR, hRi, hC⟩ := h
  exact ⟨R, z, L.flip_crossing.1.symm ▸ hx, hR, L.flip_frame_for_exposure.symm ▸ hRi,
    L.flip_middleContact hk hC⟩

private theorem Leap.no_jump_after_crossing_split {k : ℕ} (L : Leap S k)
    (hk : 3 ≤ k) (hno : ¬ HasSocietyObstruction S) {A B : Graph V E} {v : V}
    (hA : IsGraphPathWithEnds (L.path 0) A (L.left 0) v)
    (hB : IsGraphPathWithEnds (L.path 0) B v (L.right 0))
    (hsplit : V(L.path 0) ⊆ V(A) ∪ V(B))
    (hbypass : ∀ {R : Graph V E} {x y : V}, IsGraphPathWithEnds S.G R x y →
      Disjoint (V(R) \ {x, y}) L.frame → v ∉ V(R) → x ∈ V(A) → y ∈ V(B) → False)
    (hleft : ∀ {R : Graph V E} {x y : V}, IsGraphPathWithEnds S.G R x y →
      Disjoint (V(R) \ {x, y}) L.frame → v ∉ V(R) → x ∈ V(A) → y ∉ V(L.path 0) →
      (L.MiddleContact 1 (Fin.last k) y ∨ y ∈ V(L.path (Fin.last k)) ∨
        y ∈ S.Ω.interval (L.left (Fin.last k)) (L.right (Fin.last k))) → False)
    (hright : ∀ {R : Graph V E} {x y : V}, IsGraphPathWithEnds S.G R x y →
      Disjoint (V(R) \ {x, y}) L.frame → v ∉ V(R) → x ∈ V(B) → y ∉ V(L.path 0) →
      (L.MiddleContact 1 (Fin.last k) y ∨ y ∈ V(L.path 1) ∨
        y ∈ S.Ω.interval (L.right 1) (L.left 1)) → False)
    {i : Fin (k + 1)} (hi : i ≠ 0) {Q : Graph V E} {a b : V} (hQ : IsGraphPathWithEnds S.G Q a b)
    (hv : v ∉ V(Q)) (hQi : Disjoint V(Q) V(L.path i))
    (ha : a ∈ S.Ω.interval (L.right i) (L.left i))
    (hb : b ∈ S.Ω.interval (L.left i) (L.right i)) : False := by
  refine L.no_jump_after_deleting_of_frame_separation (by omega) hno hi (sdiff_subset.trans hsplit) ?_
    hA.le.vertexSet_mono hB.le.vertexSet_mono hQ hv hQi ha hb ?_ ?_
  · intro R x y hR hRi hn hxF hyF hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (hbypass hR hRi hn hx hy).elim
    · have hy₀ : y ∉ V(L.path 0) := by
        obtain ⟨T, _, hT, hd, _, _⟩ := hy
        exact disjoint_left.mp hd hT.path.left_mem
      have hyO : y ∈ L.ordinaryFrame := (L.frame_eq_ordinaryFrame_union ▸ hyF).resolve_right hy₀
      have hy' := (L.ordinary_zone_cases hk hyO).resolve_left (L.stub_towards_inside hk hi hy)
      exact (hleft hR hRi hn hx hy₀ hy').elim
    · have hx₀ : x ∉ V(L.path 0) := by
        obtain ⟨T, _, hT, hd, _, _⟩ := hx
        exact disjoint_left.mp hd hT.path.left_mem
      have hxO : x ∈ L.ordinaryFrame := (L.frame_eq_ordinaryFrame_union ▸ hxF).resolve_right hx₀
      rcases L.ordinary_zone_cases hk hxO with hxO | hxM | hxI
      · exact (hright hR.symm (pair_comm _ _ ▸ hRi) hn hy hx₀ (Or.inr hxO)).elim
      · exact (hright hR.symm (pair_comm _ _ ▸ hRi) hn hy hx₀ (Or.inl hxM)).elim
      · exact (L.stub_towards_outside hi hx hxI).elim
    · obtain ⟨X, _, hX, hX₀, _, _⟩ := hx
      obtain ⟨Y, _, hY, hY₀, _, _⟩ := hy
      exact ⟨disjoint_left.mp hX₀ hX.path.left_mem, disjoint_left.mp hY₀ hY.path.left_mem⟩
  · intro h
    rcases (L.bump 0).2 ⟨h, ha.1.1⟩ with rfl | rfl
    · exact hA.left_mem
    · exact (disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) ha (L.crossing_feet_on_sides hi).2).elim
  · intro h
    rcases (L.bump 0).2 ⟨h, hb.1.1⟩ with rfl | rfl
    · exact (disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hb (L.crossing_feet_on_sides hi).1).elim
    · exact hB.right_mem

/-- Deleting the exposed vertex leaves no path across an ordinary bump
if every leap of this length has at most one exposed vertex. -/
theorem Leap.no_jump_after_deleting_exposure {k : ℕ} (L : Leap S (k + 1))
    (hk : 3 ≤ k + 1) (hno : ¬ HasSocietyObstruction S)
    (hone : ∀ M : Leap S (k + 1), ∀ a b, M.ExposedAt a → M.ExposedAt b → a = b)
    {v : V} (hexp : L.ExposedAt v) {i : Fin (k + 1 + 1)} (hi : i ≠ 0)
    {Q : Graph V E} {a b : V} (hQ : IsGraphPathWithEnds S.G Q a b)
    (hv : v ∉ V(Q)) (hQi : Disjoint V(Q) V(L.path i))
    (ha : a ∈ S.Ω.interval (L.right i) (L.left i))
    (hb : b ∈ S.Ω.interval (L.left i) (L.right i)) : False := by
  obtain ⟨H, z, hv₀, hH, hHi, hz⟩ := hexp
  have hExp : L.ExposedAt v := ⟨H, z, hv₀, hH, hHi, hz⟩
  obtain ⟨A, B, _, _, hA, hB, hcover, hAB, _⟩ := (L.bump 0).1.1.exists_split_at hv₀
  have unique {M : Leap S (k + 1)} (h : M.ExposedAt v) (p : V) (hp : M.ExposedAt p) : p = v :=
    hone M p v hp h
  have hF := L.flip_frame_for_exposure
  have hExp' := L.exposure_on_flip hk hExp
  have forbid {M : Leap S (k + 1)} {U T R : Graph V E} {x y : V}
      (hU : IsGraphPathWithEnds (M.path 0) U (M.left 0) v)
      (hT : IsGraphPathWithEnds (M.path 0) T v (M.right 0))
      (hUT : V(U) ∩ V(T) = {v}) (hx : x ∈ V(U)) (hn : v ∉ V(R))
      (hR : IsGraphPathWithEnds S.G R x y) (hRi : Disjoint (V(R) \ {x, y}) M.frame)
      (hExp : M.ExposedAt v) (hy₀ : y ∉ V(M.path 0))
      (hy : M.MiddleContact 1 (Fin.last (k + 1)) y ∨ y ∈ V(M.path (Fin.last (k + 1))) ∨
        y ∈ S.Ω.interval (M.left (Fin.last (k + 1))) (M.right (Fin.last (k + 1)))) : False := by
    rcases hy with hy | hy
    · exact hn (unique hExp x ⟨R, y, hU.le.vertexSet_mono hx, hR, hRi, hy⟩ ▸ hR.left_mem)
    · obtain ⟨X, _, _, hxP, hX, hP, _, hiP, _⟩ := hU.exists_split_at hx
      have hXT : Disjoint V(X) V(T) := by
        refine disjoint_left.mpr fun w hw ht => ?_
        have he : w ∈ ({v} : Set V) := hUT ▸ ⟨hX.le.vertexSet_mono hw, ht⟩
        have ex : v ∈ ({x} : Set V) := hiP ▸ ⟨he ▸ hw, hP.right_mem⟩
        exact hn (ex.symm ▸ hR.left_mem)
      obtain ⟨J, w, hJ₀, hJ, hJi, hw⟩ := hExp
      exact M.no_inner_attachment_before_exposure hk hno (unique ⟨J, w, hJ₀, hJ, hJi, hw⟩)
        (hX.mono hU.le) hT.symm hXT hR hRi ⟨hJ₀, hJ, hJi, hw⟩ hn hy₀ hy
  have hsplit : V(L.path 0) ⊆ V(A) ∪ V(B) := by
    rw [← vertexSet_subgraphUnion (L.path 0) A B, hcover]
  refine L.no_jump_after_crossing_split hk hno hA hB hsplit ?_
    (fun hR hRi hn hx hy₀ hy => forbid hA hB hAB hx hn hR hRi hExp hy₀ hy)
    ?_ hi hQ hv hQi ha hb
  · intro R x y hR hRi hn hx hy
    obtain ⟨X, Y, T, hX, hY, hT, hd, hTX, hTY, hv⟩ :=
      L.sections_through_split_vertex hA hB hAB hx hy
        (fun e => hn (e ▸ hR.left_mem)) (fun e => hn (e ▸ hR.right_mem))
    exact L.no_bypass_of_exposed_vertex hk (fun M _ _ => hone M)
      hX hY hT hd hTX hTY hv hExp hR hRi
  · intro R x y hR hRi hn hx hy₀ hy
    rcases hy with hy | hy
    · exact hn (unique hExp x ⟨R, y, hB.le.vertexSet_mono hx, hR, hRi, hy⟩ ▸ hR.left_mem)
    · have hf := L.flip_crossing
      have hi' := L.flip_inside hk
      have hA' : IsGraphPathWithEnds (L.flip.path 0) B (L.flip.left 0) v := by
        rw [hf.1, hf.2.1]
        exact hB.symm
      have hB' : IsGraphPathWithEnds (L.flip.path 0) A v (L.flip.right 0) := by
        rw [hf.1, hf.2.2]
        exact hA.symm
      have hout : y ∈ V(L.flip.path (Fin.last (k + 1))) ∨
          y ∈ S.Ω.interval (L.flip.left (Fin.last (k + 1))) (L.flip.right (Fin.last (k + 1))) := by
        rwa [hi'.1, hi'.2.1, hi'.2.2]
      exact forbid hA' hB' ((inter_comm _ _).trans hAB) hx hn hR
        (hF.symm ▸ hRi) hExp' (hf.1.symm ▸ hy₀) (Or.inr hout)

/-- After deleting the specified vertex, no path joins the opposite
boundary intervals of any ordinary bump while avoiding that bump. -/
def Leap.NoJumpAfterDeleting {k : ℕ} (L : Leap S k) (v : V) : Prop :=
  ∀ (i : Fin (k + 1)) (_ : i ≠ 0) (Q : Graph V E) (a b : V),
    IsGraphPathWithEnds S.G Q a b → v ∉ V(Q) → Disjoint V(Q) V(L.path i) →
    a ∈ S.Ω.interval (L.right i) (L.left i) →
    b ∈ S.Ω.interval (L.left i) (L.right i) → False

/-- When deleting a vertex of the crossing bump leaves no jumps, a
failure of rurality gives a cross in a strip with its induced cyclic order. -/
theorem Leap.localize_cross_after_crossing_deletion {k : ℕ} (L : Leap S k)
    (hk : 0 < k) (hc : S.IsKConnected 5) {v : V} (hv : v ∈ V(L.path 0))
    (hno : L.NoJumpAfterDeleting v)
    (hnr : ¬ IsNearlyRural S) :
    ∃ (hb : ∀ j : Fin k, IsBump (S.deleteBarVertex v) (L.path j.succ) (L.left j.succ) (L.right j.succ))
      (i : Fin (k + 1)) (T : Society V E), T.G ≤ (S.deleteBarVertex v).G ∧ T.IsKConnected 4 ∧
      S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar ∧ T.Ω.IsOrbitList (stripOrbit hb i) ∧
      (∀ j : Fin k, i ≠ j.castSucc → i ≠ j.succ → Disjoint V(T.G) V(L.path j.succ)) ∧ ∃ P Q, T.IsCross P Q := by
  let U := S.deleteBarVertex v
  have hV := (L.bump 0).1.1.le.vertexSet_mono hv
  have hbar : U.Ω.bar = S.Ω.bar \ {v} := S.Ω.restrict_bar sdiff_subset
  have hΩ : S.Ω.IsRestriction ({v}ᶜ : Set V) U.Ω :=
    ⟨hbar, (S.Ω.isRestriction_restrict sdiff_subset).2⟩
  have hb (i : Fin k) : IsBump U (L.path i.succ) (L.left i.succ) (L.right i.succ) := by
    have h := L.bump i.succ
    have avoid : v ∉ V(L.path i.succ) :=
      disjoint_left.mp (L.disjoint (Fin.succ_ne_zero i).symm) hv
    have leU : L.path i.succ ≤ U.G := by
      refine ⟨fun _ hw => ⟨h.1.1.le.vertexSet_mono hw, fun e => avoid (e ▸ hw)⟩, ?_⟩
      intro e x y he
      exact (deleteVertices_isLink S.G {v}).mpr ⟨he.mono h.1.1.le,
        fun e => avoid (e ▸ he.left_mem), fun e => avoid (e ▸ he.right_mem)⟩
    exact ⟨⟨⟨leU, h.1.1.2⟩, h.1.2.1, hbar.symm ▸ ⟨h.1.2.2.1, fun e => avoid (e ▸ h.1.1.left_mem)⟩,
      hbar.symm ▸ ⟨h.1.2.2.2, fun e => avoid (e ▸ h.1.1.right_mem)⟩⟩,
      fun _ hw => h.2 ⟨hw.1, hΩ.bar_subset hw.2⟩⟩
  have order (i j : Fin k) (hij : i < j) :
      U.Ω.IsClockwiseSeq [L.left i.succ, L.left j.succ, L.right j.succ, L.right i.succ] := by
    apply hΩ.isClockwiseSeq_iff.mpr
    refine ⟨?_, L.ordinary_nested_feet (by simp) (Fin.succ_lt_succ_iff.mpr hij)⟩
    intro x hx
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hb i).1.2.2.1
    · exact (hb j).1.2.2.1
    · exact (hb j).1.2.2.2
    · exact (hb i).1.2.2.2
  have jump (i : Fin k) (Q : Graph V E) (a b : V) (hQ : IsGraphPathWithEnds U.G Q a b)
      (hd : Disjoint V(Q) V(L.path i.succ)) (ha : a ∈ U.Ω.interval (L.right i.succ) (L.left i.succ))
      (hb' : b ∈ U.Ω.interval (L.left i.succ) (L.right i.succ)) : False := by
    rw [hΩ.interval_eq (hb i).1.2.2.2 (hb i).1.2.2.1] at ha
    rw [hΩ.interval_eq (hb i).1.2.2.1 (hb i).1.2.2.2] at hb'
    exact hno i.succ (by simp) Q a b (hQ.mono (deleteVertices_le _ _))
      (fun h => (hQ.le.vertexSet_mono h).2 rfl) hd ha.1 hb'.1
  have hnU : ¬ U.IsRuralSociety :=
    fun h => hnr (nearlyRural_iff_deleteBarVertex.mpr ⟨v, hV, h⟩)
  obtain ⟨i, T, hT, hTc, hTb, _, hOrbit, hAvoid, hCross⟩ :=
    exists_ordered_cross_in_strip_of_not_rural U (fun i => L.path i.succ)
      (fun i => L.left i.succ) (fun i => L.right i.succ) (connected_after_deleting_vertex hV hc) hb
      (fun _ _ h => L.disjoint (Fin.succ_injective _ |>.ne h)) order jump hnU
  refine ⟨hb, i, T, hT, hTc, ?_, hOrbit hk.ne', hAvoid, hCross⟩
  rintro w ⟨hw, ht⟩
  exact hTb ⟨hbar.symm ▸ ⟨hw, (hT.vertexSet_mono ht).2⟩, ht⟩

/-- A non-nearly-rural society with an exposed vertex has a cross in an
ordered strip after that vertex is deleted, under the uniqueness premise
of KNTW Lemma 4.8. -/
theorem Leap.localize_cross_after_deleting_exposure {k : ℕ} (L : Leap S (k + 1))
    (hk : 3 ≤ k + 1) (hc : S.IsKConnected 5) (hno : ¬ HasSocietyObstruction S)
    (hone : ∀ M : Leap S (k + 1), ∀ a b, M.ExposedAt a → M.ExposedAt b → a = b)
    {v : V} (hexp : L.ExposedAt v) (hnr : ¬ IsNearlyRural S) :
    ∃ (hb : ∀ j : Fin (k + 1), IsBump (S.deleteBarVertex v) (L.path j.succ) (L.left j.succ) (L.right j.succ))
      (i : Fin (k + 1 + 1)) (T : Society V E), T.G ≤ (S.deleteBarVertex v).G ∧ T.IsKConnected 4 ∧
      S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar ∧ T.Ω.IsOrbitList (stripOrbit hb i) ∧
      (∀ j : Fin (k + 1), i ≠ j.castSucc → i ≠ j.succ → Disjoint V(T.G) V(L.path j.succ)) ∧ ∃ P Q, T.IsCross P Q := by
  obtain ⟨H, z, hv₀, hH, hHi, hz⟩ := hexp
  exact L.localize_cross_after_crossing_deletion (by omega) hc hv₀
    (fun i hi Q a b hQ hv hQi ha hb =>
      L.no_jump_after_deleting_exposure hk hno hone ⟨H, z, hv₀, hH, hHi, hz⟩ hi hQ hv hQi ha hb) hnr

private theorem Leap.extremal_stub {k : ℕ} (L : Leap S k)
    {i : Fin (k + 1)} {a b y : V} (hy : y ∈ V(L.path i) ∪ S.Ω.interval a b) :
    ∃ T z, L.JumpStub T y z ∧ V(T) ⊆ V(L.path i) ∪ {y} ∧
      z ∈ ({L.left i, L.right i} : Set V) ∪ S.Ω.interval a b := by
  rcases hy with h | h
  · obtain ⟨T, z, hT, hTi, hz⟩ := L.exists_jump_stub h
    exact ⟨T, z, hT, hTi.vertexSet_mono.trans subset_union_left, Or.inl hz⟩
  · obtain ⟨T, hT, hV⟩ := L.jump_stub_at_boundary h.1.1
    exact ⟨T, y, hT, hV ▸ subset_union_right, Or.inr h⟩

private theorem Leap.inner_feet_in_middle {k : ℕ} (L : Leap S k)
    {i j : Fin (k + 1)} (hi : i ≠ 0) (hij : i < j) {z : V}
    (hz : z ∈ ({L.left j, L.right j} : Set V) ∪ S.Ω.interval (L.left j) (L.right j)) :
    z ∈ S.Ω.interval (L.left i) (L.right i) := by
  have h := L.ordinary_nested_feet hi hij
  have hp : L.left j ∈ S.Ω.interval (L.left i) (L.right i) :=
    S.Ω.mem_interval_of_lt h (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
  have hq : L.right j ∈ S.Ω.interval (L.left j) (L.right i) :=
    S.Ω.mem_interval_of_lt h (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
  rcases hz with (rfl | rfl) | hz
  · exact hp
  · exact S.Ω.interval_subset_interval_right hp hq
  · exact S.Ω.interval_subset_interval_right hp (S.Ω.interval_subset_interval_left hq hz)

private theorem Leap.outer_feet_in_middle {k : ℕ} (L : Leap S k)
    {i j : Fin (k + 1)} (hi : i ≠ 0) (hij : i < j) {z : V}
    (hz : z ∈ ({L.left i, L.right i} : Set V) ∪ S.Ω.interval (L.right i) (L.left i)) :
    z ∈ S.Ω.interval (L.right j) (L.left j) := by
  have h := L.ordinary_nested_feet hi hij
  have hp : L.right i ∈ S.Ω.interval (L.right j) (L.left j) :=
    S.Ω.mem_interval_rotate_left
      (S.Ω.mem_interval_of_lt h (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp))
  have hq : L.left i ∈ S.Ω.interval (L.right i) (L.left j) :=
    S.Ω.mem_interval_rotate_right
      (S.Ω.mem_interval_of_lt h (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp))
  rcases hz with (rfl | rfl) | hz
  · exact S.Ω.interval_subset_interval_right hp hq
  · exact hp
  · exact S.Ω.interval_subset_interval_right hp (S.Ω.interval_subset_interval_left hq hz)

private theorem Leap.stub_avoids_crossed_bump {k : ℕ} (L : Leap S k)
    {P : Graph V E} {x z : V} (hP : L.JumpStub P x z) {i : Fin (k + 1)}
    (hz : z ∈ S.Ω.interval (L.left i) (L.right i) ∨
      z ∈ S.Ω.interval (L.right i) (L.left i)) : Disjoint V(P) V(L.path i) := by
  by_contra hn
  rcases (L.bump i).2 ⟨hP.touches i hn, hP.foot⟩ with rfl | rfl
  · exact hz.elim (S.Ω.not_mem_interval_left _ _) (S.Ω.not_mem_interval_right _ _)
  · exact hz.elim (S.Ω.not_mem_interval_right _ _) (S.Ω.not_mem_interval_left _ _)

private theorem Leap.disjoint_from_frame_away_from_ends {k : ℕ} (L : Leap S k)
    {R : Graph V E} {x y : V} {W : Set V}
    (hRi : Disjoint (V(R) \ {x, y}) L.frame) (hW : W ⊆ L.frame)
    (hx : x ∉ W) (hy : y ∉ W) : Disjoint V(R) W := by
  refine disjoint_left.mpr fun z hz hw => ?_
  exact (L.frame_path_contacts hRi ⟨hz, hW hw⟩).elim (fun e => hx (e ▸ hw)) (fun e => hy (e ▸ hw))

private theorem Leap.bump_of_section_bridge_stub {k : ℕ} (L : Leap S k)
    {X R T : Graph V E} {a x y z : V}
    (hX : IsGraphPathWithEnds (L.path 0) X a x) (ha : a ∈ S.Ω.bar)
    (hXbar : V(X) ∩ S.Ω.bar ⊆ {a})
    (hR : IsGraphPathWithEnds S.G R x y) (hRi : Disjoint (V(R) \ {x, y}) L.frame)
    (hT : L.JumpStub T y z) (hT₀ : Disjoint V(T) V(L.path 0)) :
    ∃ P, IsBump S P a z ∧ V(P) ⊆ V(X) ∪ V(R) ∪ V(T) := by
  obtain ⟨K, hK, hKs⟩ := Society.exists_path_subset_union_of_paths (hX.mono (L.bump 0).1.1.le) hR
  obtain ⟨P, hP, hPs⟩ := Society.exists_path_subset_union_of_paths hK hT.path
  have hs := hPs.trans (union_subset_union hKs Subset.rfl)
  refine ⟨P, ⟨⟨hP, ?_, ha, hT.foot⟩, ?_⟩, hs⟩
  · rintro rfl
    exact disjoint_left.mp hT₀ hT.path.right_mem (hX.le.vertexSet_mono hX.left_mem)
  rintro w ⟨hw, hbar⟩
  rcases hs hw with (hwX | hwR) | hwT
  · exact Or.inl (hXbar ⟨hwX, hbar⟩)
  · rcases L.frame_path_contacts hRi ⟨hwR, Or.inl hbar⟩ with rfl | rfl
    · exact Or.inl (hXbar ⟨hX.right_mem, hbar⟩)
    · exact Or.inr (hT.clean ⟨hT.path.left_mem, hbar⟩)
  · exact Or.inr (hT.clean ⟨hwT, hbar⟩)

private theorem Leap.obstruction_of_opposite_extreme_attachments {k : ℕ} (L : Leap S k)
    (hk : 4 ≤ k) {X Y R H : Graph V E} {x y v z : V}
    (hX : IsGraphPathWithEnds (L.path 0) X (L.left 0) x)
    (hY : IsGraphPathWithEnds (L.path 0) Y (L.right 0) v) (hXY : Disjoint V(X) V(Y))
    (hR : IsGraphPathWithEnds S.G R x y) (hRi : Disjoint (V(R) \ {x, y}) L.frame)
    (hH : IsGraphPathWithEnds S.G H v z) (hHi : Disjoint (V(H) \ {v, z}) L.frame)
    (hv : v ∉ V(R)) (hy₀ : y ∉ V(L.path 0)) (hz₀ : z ∉ V(L.path 0))
    (hy : y ∈ V(L.path (Fin.last k)) ∪ S.Ω.interval (L.left (Fin.last k)) (L.right (Fin.last k)))
    (hz : z ∈ V(L.path 1) ∪ S.Ω.interval (L.right 1) (L.left 1)) : HasSocietyObstruction S := by
  obtain ⟨h₁, h₁k⟩ := Leap.first_and_last_ordinary (show 3 ≤ k by omega)
  let r : Fin (k + 1) := ⟨2, by omega⟩
  let s : Fin (k + 1) := ⟨3, by omega⟩
  have hrs : r < s := by change 2 < 3; decide
  have h₁r : 1 < r := by
    simp only [Fin.lt_def, Fin.val_one', r, Nat.mod_eq_of_lt (show 1 < k + 1 by omega)]
    decide
  have hsk : s < Fin.last k := by change 3 < k; omega
  have h₀r := h₁.trans h₁r
  have h₀s := h₀r.trans hrs
  have h₀k := h₁.trans h₁k
  obtain ⟨T, t, hT, hTsub, ht⟩ := L.extremal_stub hy
  obtain ⟨U, u, hU, hUsub, hu⟩ := L.extremal_stub hz
  have htr := L.inner_feet_in_middle h₀r.ne' (hrs.trans hsk) ht
  have hts := L.inner_feet_in_middle h₀s.ne' hsk ht
  have hur := L.outer_feet_in_middle h₁.ne' h₁r hu
  have hus := L.outer_feet_in_middle h₁.ne' (h₁r.trans hrs) hu
  have hTr := L.stub_avoids_crossed_bump hT (Or.inl htr)
  have hUr := L.stub_avoids_crossed_bump hU (Or.inr hur)
  have hTs := L.stub_avoids_crossed_bump hT (Or.inl hts)
  have hUs := L.stub_avoids_crossed_bump hU (Or.inr hus)
  have avoid₀ {J : Graph V E} {i : Fin (k + 1)} (hi : i ≠ 0) {w : V}
      (hw : w ∉ V(L.path 0)) (hJ : V(J) ⊆ V(L.path i) ∪ {w}) : Disjoint V(J) V(L.path 0) :=
    ((L.disjoint hi).union_left (disjoint_singleton_left.mpr hw)).mono_left hJ
  have hT₀ := avoid₀ h₀k.ne' hy₀ hTsub
  have hU₀ := avoid₀ h₁.ne' hz₀ hUsub
  by_cases hd : Disjoint V(R) V(H)
  · have hXF : V(X) ⊆ L.frame := hX.le.vertexSet_mono.trans L.crossing_mem_frame
    have hYF : V(Y) ⊆ L.frame := hY.le.vertexSet_mono.trans L.crossing_mem_frame
    have bumpFrame (i : Fin (k + 1)) : V(L.path i) ⊆ L.frame :=
      fun _ h => Or.inr (mem_iUnion.mpr ⟨i, h⟩)
    have stubFrame {J : Graph V E} {i : Fin (k + 1)} {a b y : V}
        (hj : V(J) ⊆ V(L.path i) ∪ {y}) (hy : y ∈ V(L.path i) ∪ S.Ω.interval a b) :
        V(J) ⊆ L.frame := hj.trans (union_subset (bumpFrame i)
          (singleton_subset_iff.mpr (hy.elim (fun h => bumpFrame i h) (fun h => Or.inl h.1.1))))
    have hTF := stubFrame hTsub hy
    have hUF := stubFrame hUsub hz
    have hTU : Disjoint V(T) V(U) := by
      refine disjoint_left.mpr fun w hwT hwU => ?_
      by_cases hw : w ∈ S.Ω.bar
      · have he : t = u := (hT.clean ⟨hwT, hw⟩).symm.trans (hU.clean ⟨hwU, hw⟩)
        exact disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) htr (he.symm ▸ hur)
      · have take {i : Fin (k + 1)} {a b y : V} (hy : y ∈ V(L.path i) ∪ S.Ω.interval a b)
            (hp : w ∈ V(L.path i) ∪ {y}) : w ∈ V(L.path i) := hp.elim id
          (fun e => hy.elim (fun h => e.symm ▸ h) (fun h => (hw (e.symm ▸ h.1.1)).elim))
        exact disjoint_left.mp (L.disjoint h₁k.ne.symm) (take hy (hTsub hwT)) (take hz (hUsub hwU))
    have hRHt : Disjoint V(R) V(U) := L.disjoint_from_frame_away_from_ends hRi hUF
      (fun h => disjoint_left.mp hU₀ h (hX.le.vertexSet_mono hX.right_mem))
      (fun h => disjoint_left.mp hTU hT.path.left_mem h)
    have hHRt : Disjoint V(H) V(T) := L.disjoint_from_frame_away_from_ends hHi hTF
      (fun h => disjoint_left.mp hT₀ h (hY.le.vertexSet_mono hY.right_mem))
      (fun h => disjoint_left.mp hTU h hU.path.left_mem)
    have hRY : Disjoint V(R) V(Y) := L.disjoint_from_frame_away_from_ends hRi hYF
      (disjoint_left.mp hXY hX.right_mem) (fun h => hy₀ (hY.le.vertexSet_mono h))
    have hHX : Disjoint V(H) V(X) := L.disjoint_from_frame_away_from_ends hHi hXF
      (disjoint_left.mp hXY.symm hY.right_mem) (fun h => hz₀ (hX.le.vertexSet_mono h))
    have hXbar : V(X) ∩ S.Ω.bar ⊆ {L.left 0} := by
      rintro w ⟨hw, hbar⟩
      rcases (L.bump 0).2 ⟨hX.le.vertexSet_mono hw, hbar⟩ with e | rfl
      · exact e
      · exact (disjoint_left.mp hXY hw hY.left_mem).elim
    have hYbar : V(Y) ∩ S.Ω.bar ⊆ {L.right 0} := by
      rintro w ⟨hw, hbar⟩
      rcases (L.bump 0).2 ⟨hY.le.vertexSet_mono hw, hbar⟩ with rfl | e
      · exact (disjoint_left.mp hXY hX.left_mem hw).elim
      · exact e
    obtain ⟨P, hP, hPs⟩ := L.bump_of_section_bridge_stub hX (L.bump 0).1.2.2.1 hXbar hR hRi hT hT₀
    obtain ⟨Q, hQ, hQs⟩ := L.bump_of_section_bridge_stub hY (L.bump 0).1.2.2.2 hYbar hH hHi hU hU₀
    have hPQ : Disjoint V(P) V(Q) := by
      exact (((hXY.union_right hHX.symm).union_right (hU₀.symm.mono_left hX.le.vertexSet_mono)).union_left
        ((hRY.union_right hd).union_right hRHt)).union_left
          (((hT₀.mono_right hY.le.vertexSet_mono).union_right hHRt.symm).union_right hTU) |>.mono hPs hQs
    have crossAvoid {j : Fin (k + 1)} (hj : j ≠ 0) {B J K Z : Graph V E} {p q : V}
        (hB : B ≤ L.path 0) (hp : p ∈ V(B))
        (hJ : Disjoint (V(J) \ {p, q}) L.frame) (hKq : q ∈ V(K))
        (hK : Disjoint V(K) V(L.path j)) (hs : V(Z) ⊆ V(B) ∪ V(J) ∪ V(K)) :
        Disjoint V(Z) V(L.path j) := by
      have hBd := (L.disjoint hj.symm).mono_left hB.vertexSet_mono
      have hJd := L.disjoint_from_frame_away_from_ends hJ (bumpFrame j)
        (disjoint_left.mp hBd hp) (disjoint_left.mp hK hKq)
      exact ((hBd.union_left hJd).union_left hK).mono_left hs
    have hPr := crossAvoid h₀r.ne' hX.le hX.right_mem hRi hT.path.left_mem hTr hPs
    have hPs' := crossAvoid h₀s.ne' hX.le hX.right_mem hRi hT.path.left_mem hTs hPs
    have hQr := crossAvoid h₀r.ne' hY.le hY.right_mem hHi hU.path.left_mem hUr hQs
    have hQs' := crossAvoid h₀s.ne' hY.le hY.right_mem hHi hU.path.left_mem hUs hQs
    have hclock : S.Ω.IsClockwiseSeq [L.left 0, L.left r, L.left s, L.right s, L.right r] :=
      clockwise_map_of_increasing L.clockwise
        (I := [leapLeft 0, leapLeft r, leapLeft s, leapRight s, leapRight r])
        (List.isChain_iff_pairwise.mp (by
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          have := s.isLt
          simp only [Fin.lt_def, Leap.left_val, Leap.right_val h₀r.ne', Leap.right_val h₀s.ne',
            Fin.val_zero] at *
          omega))
    exact obstruction_of_jump_and_two_bumps
      (clockwise_insert_between S.Ω (L := [L.left 0, L.left r]) (M := [L.right r]) hclock hts)
      hP (L.bump r) (L.bump s) hQ (by
        intro i j hij
        fin_cases i <;> fin_cases j
        all_goals first
          | exact (hij rfl).elim
          | exact hPr | exact hPr.symm | exact hPs' | exact hPs'.symm
          | exact hQr | exact hQr.symm | exact hQs' | exact hQs'.symm
          | exact hPQ | exact hPQ.symm | exact L.disjoint hrs.ne | exact L.disjoint hrs.ne.symm)
      (Or.inl (S.Ω.crosses_iff_interval.mpr (Or.inl ⟨(L.crossing_feet_on_sides h₀r.ne').2, hur⟩)))
  · obtain ⟨m, hm, P, D, _, _, hP, hD, _, hPD, _, _⟩ :=
      hR.symm.exists_first_split_at_mem (not_disjoint_iff_nonempty_inter.mp hd)
    have hxH : x ∉ V(H) := by
      intro hw
      rcases L.frame_path_contacts hHi ⟨hw, L.crossing_mem_frame (hX.le.vertexSet_mono hX.right_mem)⟩ with e | e
      · exact hv (e ▸ hR.left_mem)
      · exact hz₀ (e ▸ hX.le.vertexSet_mono hX.right_mem)
    have hxP : x ∉ V(P) := fun h => hxH
      ((show x ∈ ({m} : Set V) from hPD ▸ ⟨h, hD.right_mem⟩).symm ▸ hm.2)
    obtain ⟨J, M, _, _, hJ, hM, _, hJM, _⟩ := hH.exists_split_at hm.2
    have hvM : v ∉ V(M) := fun h => hv
      ((show v ∈ ({m} : Set V) from hJM ▸ ⟨hJ.left_mem, h⟩).symm ▸ hm.1)
    obtain ⟨W, hW, hWi⟩ := path_after_join (hP.mono hR.le) (hM.mono hH.le)
      (fun _ h => Or.inl ((L.frame_path_contacts hRi ⟨hP.le.vertexSet_mono h.1, h.2⟩).resolve_left
        (fun e => hxP (e ▸ h.1))))
      (fun _ h => Or.inr ((L.frame_path_contacts hHi ⟨hM.le.vertexSet_mono h.1, h.2⟩).resolve_left
        (fun e => hvM (e ▸ h.1))))
    exact L.obstruction_of_frame_bridge (by omega) h₀r.ne' hW hWi hT hU hT₀ hU₀ hTr hUr
      (S.Ω.crosses_iff_interval.mpr (Or.inl ⟨htr, hur⟩))

/-- A crossing-bump vertex is eligible for the minimum-tail choice
when it is the outside foot or has a clean attachment to the exterior. -/
def Leap.OuterContactAt {k : ℕ} (L : Leap S k) (v : V) : Prop :=
  v = L.left 0 ∨ ∃ (H : Graph V E) (z : V), IsGraphPathWithEnds S.G H v z ∧
    Disjoint (V(H) \ {v, z}) L.frame ∧ z ∉ V(L.path 0) ∧
    z ∈ V(L.path 1) ∪ S.Ω.interval (L.right 1) (L.left 1)

private theorem Leap.subpath_from_later_vertex {k : ℕ} (L : Leap S k)
    {B : Graph V E} {v x : V} (hB : IsGraphPathWithEnds (L.path 0) B v (L.right 0))
    (hx : x ∈ V(B)) (hn : x ≠ v) :
    ∃ D, IsGraphPathWithEnds (L.path 0) D x (L.right 0) ∧ V(D).ncard < V(B).ncard := by
  obtain ⟨C, D, _, hDB, hC, hD, _, hCD, _⟩ := hB.exists_split_at hx
  have hvD : v ∉ V(D) := fun h =>
    hn (show v ∈ ({x} : Set V) from hCD ▸ ⟨hC.left_mem, h⟩).symm
  have hlt : V(D) ⊂ V(B) := (ssubset_iff_of_subset hDB.vertexSet_mono).mpr ⟨v, hB.left_mem, hvD⟩
  exact ⟨D, hD.mono hB.le, ncard_lt_ncard hlt hB.vertexSet_finite⟩

open GraphMinor.Surface in
theorem Leap.no_jump_after_deleting_minimum_contact {k : ℕ} (L : Leap S k)
    (hk : 4 ≤ k) (hno : ¬ HasSocietyObstruction S)
    (hnot_exp : ∀ p, ¬ L.ExposedAt p)
    {v : V} {B : Graph V E} (hB : IsGraphPathWithEnds (L.path 0) B v (L.right 0))
    (hvc : L.OuterContactAt v)
    (hmin : ∀ (M : Leap S k) (p : V) (D : Graph V E), M.feet = L.feet →
      (∀ i, i ≠ 0 → M.path i = L.path i) → M.OuterContactAt p →
      IsGraphPathWithEnds (M.path 0) D p (M.right 0) → V(B).ncard ≤ V(D).ncard)
    {i : Fin (k + 1)} (hi : i ≠ 0) {Q : Graph V E} {a b : V} (hQ : IsGraphPathWithEnds S.G Q a b)
    (hv : v ∉ V(Q)) (hQi : Disjoint V(Q) V(L.path i))
    (ha : a ∈ S.Ω.interval (L.right i) (L.left i))
    (hb : b ∈ S.Ω.interval (L.left i) (L.right i)) : False := by
  have hright {R : Graph V E} {x y : V} (hR : IsGraphPathWithEnds S.G R x y)
      (hRi : Disjoint (V(R) \ {x, y}) L.frame) (hn : v ∉ V(R)) (hx : x ∈ V(B)) (hy₀ : y ∉ V(L.path 0))
      (hy : L.MiddleContact 1 (Fin.last k) y ∨ y ∈ V(L.path 1) ∨
        y ∈ S.Ω.interval (L.right 1) (L.left 1)) : False := by
    rcases hy with hy | hy
    · exact hnot_exp x ⟨R, y, hB.le.vertexSet_mono hx, hR, hRi, hy⟩
    · obtain ⟨D, hD, hlt⟩ := L.subpath_from_later_vertex hB hx (fun e => hn (e ▸ hR.left_mem))
      exact (not_lt_of_ge (hmin L x D rfl (fun _ _ => rfl) (Or.inr ⟨R, y, hR, hRi, hy₀, hy⟩) hD)) hlt
  rcases hvc with rfl | ⟨H, z, hH, hHi, hz₀, hz⟩
  · let W : GraphWalk (L.path 0) (L.left 0) (L.left 0) := .nil (L.bump 0).1.1.left_mem
    have hA : IsGraphPathWithEnds (L.path 0) (walkSubgraph W) (L.left 0) (L.left 0) :=
      isGraphPathWithEnds_walkSubgraph (List.nodup_singleton _)
    have hA' : V(walkSubgraph W) = {L.left 0} := by
      rw [vertexSet_walkSubgraph]
      exact Set.ext (by simp [W])
    have hB' : B = L.path 0 := eq_of_isGraphPathWithEnds_le
      (L.bump 0).1.1 (L.bump 0).1.1 le_rfl (hB.mono (L.bump 0).1.1.le) hB.le |>.symm
    refine L.no_jump_after_crossing_split (by omega) hno hA hB (hB'.symm ▸ subset_union_right)
      ?_ ?_ hright hi hQ hv hQi ha hb
    · intro R x y hR _ hn hx _
      exact hn ((show x ∈ ({L.left 0} : Set V) from hA' ▸ hx) ▸ hR.left_mem)
    · intro R x y hR _ hn hx _ _
      exact hn ((show x ∈ ({L.left 0} : Set V) from hA' ▸ hx) ▸ hR.left_mem)
  have hv₀ := hB.le.vertexSet_mono hB.left_mem
  obtain ⟨A, D, _, _, hA, hD, hcover, hAD, _⟩ := (L.bump 0).1.1.exists_split_at hv₀
  have e : D = B := (L.bump 0).1.1.symm.subpath_unique_of_left hD.symm hB.symm
  subst D
  have hsplit : V(L.path 0) ⊆ V(A) ∪ V(B) := by
    rw [← vertexSet_subgraphUnion (L.path 0) A B, hcover]
  refine L.no_jump_after_crossing_split (by omega) hno hA hB hsplit ?_ ?_ hright hi hQ hv hQi ha hb
  · intro R x y hR hRi hn hx hy
    obtain ⟨X, Y, T, hX, hY, hT, hd, hTX, hTY, hv⟩ :=
      L.sections_through_split_vertex hA hB hAD hx hy
        (fun e => hn (e ▸ hR.left_mem)) (fun e => hn (e ▸ hR.right_mem))
    refine L.no_bypass_of_minimal_contact hX hY hT hd hTX hTY hv hB hH hHi hz₀ ?_ hR hRi
    intro M p D Q hf hpaths hD hQ hQi
    apply hmin M p D hf hpaths (Or.inr ⟨Q, z, hQ, hQi, ?_, ?_⟩) hD
    · intro h
      have hzF : z ∈ L.ordinaryFrame := hz.elim
        (fun h => Or.inr (mem_iUnion.mpr
          ⟨⟨_, (Leap.first_and_last_ordinary (k := k) (by omega)).1.ne'⟩, h⟩))
        (fun h => Or.inl h.1.1)
      rcases hzF with hzB | hzB
      · rcases (M.bump 0).2 ⟨h, hzB⟩ with e | e
        · exact hz₀ ((e.trans (congrFun hf (leapLeft 0))).symm ▸ (L.bump 0).1.1.left_mem)
        · exact hz₀ ((e.trans (congrFun hf (leapRight 0))).symm ▸ (L.bump 0).1.1.right_mem)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hzB
        exact disjoint_left.mp (M.disjoint j.property.symm) h ((hpaths j.val j.property).symm ▸ hj)
    · rcases hz with hz | hz
      · exact Or.inl ((hpaths 1 (Leap.first_and_last_ordinary (k := k) (by omega)).1.ne').symm ▸ hz)
      · exact Or.inr (by simpa only [Leap.left, Leap.right, hf] using hz)
  · intro R x y hR hRi hn hx hy₀ hy
    rcases hy with hy | hy
    · exact hnot_exp x ⟨R, y, hA.le.vertexSet_mono hx, hR, hRi, hy⟩
    · obtain ⟨X, P, _, _, hX, hP, _, hXP, _⟩ := hA.exists_split_at hx
      have hXB : Disjoint V(X) V(B) := by
        refine disjoint_left.mpr fun w hw hwB => ?_
        have he : w ∈ ({v} : Set V) := hAD ▸ ⟨hX.le.vertexSet_mono hw, hwB⟩
        have ee : v ∈ ({x} : Set V) := hXP ▸ ⟨he ▸ hw, hP.right_mem⟩
        exact hn (ee.symm ▸ hR.left_mem)
      exact hno (L.obstruction_of_opposite_extreme_attachments hk
        (hX.mono hA.le) hB.symm hXB hR hRi hH hHi hn hy₀ hz₀ hy hz)

/-- The vertex choice in KNTW Lemma 4.8 excludes jumps across every
ordinary bump. The exposed case uses uniqueness, and the other case
minimises the tail of the crossing bump over all exterior attachments. -/
theorem Leap.exists_crossing_deletion_without_jumps {k : ℕ} (L : Leap S (k + 1))
    (hk : 4 ≤ k + 1) (hno : ¬ HasSocietyObstruction S)
    (hone : ∀ M : Leap S (k + 1), ∀ a b, M.ExposedAt a → M.ExposedAt b → a = b) :
    ∃ (M : Leap S (k + 1)) (v : V), M.feet = L.feet ∧
      (∀ i, i ≠ 0 → M.path i = L.path i) ∧ v ∈ V(M.path 0) ∧ (M.ExposedAt v ∨ M.OuterContactAt v) ∧
      M.NoJumpAfterDeleting v := by
  classical
  by_cases h : ∃ (M : Leap S (k + 1)) (v : V), M.feet = L.feet ∧
      (∀ i, i ≠ 0 → M.path i = L.path i) ∧ M.ExposedAt v
  · obtain ⟨M, v, hf, hpaths, H, z, hv, hH, hHi, hz⟩ := h
    exact ⟨M, v, hf, hpaths, hv, Or.inl ⟨H, z, hv, hH, hHi, hz⟩, fun i hi Q a b hQ hv' hQi ha hb =>
      M.no_jump_after_deleting_exposure (by omega) hno hone ⟨H, z, hv, hH, hHi, hz⟩ hi hQ hv' hQi ha hb⟩
  let eligible (n : ℕ) := ∃ (M : Leap S (k + 1)) (v : V) (D : Graph V E),
    M.feet = L.feet ∧ (∀ i, i ≠ 0 → M.path i = L.path i) ∧ M.OuterContactAt v ∧
      IsGraphPathWithEnds (M.path 0) D v (M.right 0) ∧ V(D).ncard = n
  have hn : ∃ n, eligible n :=
    ⟨_, L, L.left 0, L.path 0, rfl, (fun _ _ => rfl), Or.inl rfl, (L.bump 0).1.1.of_le le_rfl, rfl⟩
  obtain ⟨M, v, D, mf, mp, hD, hDp, hc⟩ := Nat.find_spec hn
  refine ⟨M, v, mf, mp, hDp.le.vertexSet_mono hDp.left_mem, Or.inr hD,
    fun i hi Q a b hQ hv hQi ha hb => ?_⟩
  refine M.no_jump_after_deleting_minimum_contact hk hno (fun p hp => h ⟨M, p, mf, mp, hp⟩)
    hDp hD ?_ hi hQ hv hQi ha hb
  intro N p T nf np hT hTp
  rw [hc]
  exact Nat.find_min' hn ⟨N, p, T, nf.trans mf, (fun i hi => (np i hi).trans (mp i hi)), hT, hTp, rfl⟩

/-- In the absence of two exposed vertices on any length-four leap,
a non-nearly-rural society containing a length-five leap has an
ordered strip cross after deletion of the chosen vertex. -/
theorem Leap.localize_cross_after_chosen_deletion (L : Leap S 5)
    (hc : S.IsKConnected 5) (hno : ¬ HasSocietyObstruction S)
    (hone : ∀ M : Leap S 4, ∀ a b, M.ExposedAt a → M.ExposedAt b → a = b)
    (hnr : ¬ IsNearlyRural S) :
    ∃ (M : Leap S 5) (v : V), M.feet = L.feet ∧
      (∀ i, i ≠ 0 → M.path i = L.path i) ∧ v ∈ V(M.path 0) ∧ (M.ExposedAt v ∨ M.OuterContactAt v) ∧
      M.NoJumpAfterDeleting v ∧
      ∃ (hb : ∀ j : Fin 5, IsBump (S.deleteBarVertex v) (M.path j.succ) (M.left j.succ) (M.right j.succ))
      (i : Fin 6) (T : Society V E), T.G ≤ (S.deleteBarVertex v).G ∧ T.IsKConnected 4 ∧
      S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar ∧ T.Ω.IsOrbitList (stripOrbit hb i) ∧
      (∀ j : Fin 5, i ≠ j.castSucc → i ≠ j.succ → Disjoint V(T.G) V(M.path j.succ)) ∧ ∃ P Q, T.IsCross P Q := by
  have hone' (N : Leap S 5) (a b : V) (ha : N.ExposedAt a) (hb : N.ExposedAt b) : a = b := by
    obtain ⟨M, _, _, _, ha', hb'⟩ := N.restrict_exposures_to_four ha hb
    exact hone M a b ha' hb'
  obtain ⟨M, v, mf, mp, hv, hvc, hn⟩ := L.exists_crossing_deletion_without_jumps (by decide) hno hone'
  exact ⟨M, v, mf, mp, hv, hvc, hn, M.localize_cross_after_crossing_deletion (by decide) hc hv hn hnr⟩

private theorem Leap.path_from_crossing_foot_avoiding_deleted_vertex {k : ℕ} (L : Leap S k)
    {X R : Graph V E} {a v x b : V} (hX : IsGraphPathWithEnds (L.path 0) X a v)
    (hx : x ∈ V(X)) (hR : IsGraphPathWithEnds S.G R x b) (hv : v ∉ V(R))
    {i : Fin (k + 1)} (hi : i ≠ 0) (hRi : Disjoint V(R) V(L.path i)) :
    ∃ P, IsGraphPathWithEnds S.G P a b ∧ v ∉ V(P) ∧ Disjoint V(P) V(L.path i) := by
  obtain ⟨D, T, hDX, _, hD, hT, _, hDT, _⟩ := hX.exists_split_at hx
  have hvD : v ∉ V(D) := by
    intro h
    have he : v ∈ ({x} : Set V) := hDT ▸ ⟨h, hT.right_mem⟩
    exact hv (he.symm ▸ hR.left_mem)
  have hDi := (L.disjoint hi.symm).mono_left (hDX.trans hX.le).vertexSet_mono
  obtain ⟨P, hP, hPV⟩ :=
    Society.exists_path_subset_union_of_paths (hD.mono (hX.le.trans (L.bump 0).1.1.le)) hR
  exact ⟨P, hP, fun h => (hPV h).elim hvD hv, (hDi.union_left hRi).mono_left hPV⟩

/-- The absence of jumps forbids a crossing-bump contact with paths to
the middle side of both extreme bumps that avoid the chosen deletion. -/
theorem Leap.crossing_disjoint_of_surviving_middle_access {k : ℕ} (L : Leap S k)
    (hk : 3 ≤ k) {v : V} (hv : v ∈ V(L.path 0))
    (hjump : L.NoJumpAfterDeleting v)
    {P : Graph V E}
    (hAccess : ∀ x ∈ V(P), x ∈ V(L.path 0) →
      (∃ a R, a ∈ S.Ω.interval (L.left 1) (L.right 1) ∧ v ∉ V(R) ∧
        IsGraphPathWithEnds S.G R x a ∧ Disjoint V(R) V(L.path 1)) ∧
      (∃ b R, b ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)) ∧ v ∉ V(R) ∧
        IsGraphPathWithEnds S.G R x b ∧ Disjoint V(R) V(L.path (Fin.last k)))) :
    Disjoint V(P) V(L.path 0) := by
  obtain ⟨h₁, h₁k⟩ := Leap.first_and_last_ordinary hk
  have h₀k := (h₁.trans h₁k).ne'
  obtain ⟨X, Y, _, _, hX, hY, hXY, _, _⟩ := (L.bump 0).1.1.exists_split_at hv
  refine disjoint_left.mpr fun x hx hx₀ => ?_
  have hSplit : x ∈ V(X) ∪ V(Y) := by rwa [← vertexSet_subgraphUnion (L.path 0) X Y, hXY]
  obtain ⟨hA, hB⟩ := hAccess x hx hx₀
  rcases hSplit with hxX | hxY
  · obtain ⟨a, R, ha, hvR, hR, hRi⟩ := hA
    obtain ⟨Q, hQ, hvQ, hQi⟩ := L.path_from_crossing_foot_avoiding_deleted_vertex hX hxX hR
      hvR h₁.ne' hRi
    exact hjump 1 h₁.ne' Q _ a hQ hvQ hQi (L.crossing_feet_on_sides h₁.ne').1 ha
  · obtain ⟨b, R, hb, hvR, hR, hRi⟩ := hB
    obtain ⟨Q, hQ, hvQ, hQi⟩ := L.path_from_crossing_foot_avoiding_deleted_vertex hY.symm hxY hR
      hvR h₀k hRi
    exact hjump (Fin.last k) h₀k Q b _ hQ.symm hvQ hQi hb (L.crossing_feet_on_sides h₀k).2

/-- If a path can reach the middle side of both extreme bumps from
any of its crossing-bump contacts, the absence of jumps forces it to
avoid the entire crossing bump after the selected vertex is deleted. -/
theorem Leap.crossing_disjoint_of_middle_access_after_deletion {k : ℕ} (L : Leap S k)
    (hk : 3 ≤ k) {v : V} (hv : v ∈ V(L.path 0))
    (hjump : L.NoJumpAfterDeleting v)
    {P : Graph V E} (hvP : v ∉ V(P))
    (hAccess : ∀ x ∈ V(P), x ∈ V(L.path 0) →
      (∃ a R, a ∈ S.Ω.interval (L.left 1) (L.right 1) ∧ R ≤ P ∧
        IsGraphPathWithEnds S.G R x a ∧ Disjoint V(R) V(L.path 1)) ∧
      (∃ b R, b ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)) ∧ R ≤ P ∧
        IsGraphPathWithEnds S.G R x b ∧ Disjoint V(R) V(L.path (Fin.last k)))) :
    Disjoint V(P) V(L.path 0) := by
  apply L.crossing_disjoint_of_surviving_middle_access hk hv hjump
  intro x hx hx₀
  obtain ⟨⟨a,R,ha,hRP,hR,hRi⟩,⟨b,T,hb,hTP,hT,hTi⟩⟩ := hAccess x hx hx₀
  exact ⟨⟨a,R,ha,fun h => hvP (hRP.vertexSet_mono h),hR,hRi⟩,
    ⟨b,T,hb,fun h => hvP (hTP.vertexSet_mono h),hT,hTi⟩⟩

/-- Two middle paths with side access cannot cross each other across
the two arcs of the middle region after the chosen vertex is deleted. -/
theorem Leap.no_middle_cross_of_access_after_deletion {k : ℕ} (L : Leap S k)
    (hk : 3 ≤ k) (hno : ¬ HasSocietyObstruction S) {v : V} (hv : v ∈ V(L.path 0))
    (hjump : L.NoJumpAfterDeleting v)
    {P Q : Graph V E} {a b c d : V} (hP : IsBump S P a c) (hQ : IsBump S Q b d)
    (hPQ : Disjoint V(P) V(Q)) (hvPQ : v ∉ V(P) ∪ V(Q))
    (hclock : S.Ω.IsClockwiseSeq [L.left 0, a, b, L.right 0, c, d])
    (hAccess : ∀ T ∈ ({P, Q} : Set (Graph V E)), ∀ x ∈ V(T), x ∈ V(L.path 0) →
      (∃ a R, a ∈ S.Ω.interval (L.left 1) (L.right 1) ∧ R ≤ T ∧
        IsGraphPathWithEnds S.G R x a ∧ Disjoint V(R) V(L.path 1)) ∧
      (∃ b R, b ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)) ∧ R ≤ T ∧
        IsGraphPathWithEnds S.G R x b ∧ Disjoint V(R) V(L.path (Fin.last k)))) : False := by
  have hP₀ := L.crossing_disjoint_of_middle_access_after_deletion hk hv hjump
    (fun h => hvPQ (Or.inl h)) (hAccess P (Or.inl rfl))
  have hQ₀ := L.crossing_disjoint_of_middle_access_after_deletion hk hv hjump
    (fun h => hvPQ (Or.inr h)) (hAccess Q (Or.inr rfl))
  apply hno
  refine Or.inr (Or.inl ⟨![L.left 0, a, b], ![L.right 0, c, d], ![L.path 0, P, Q],
    hclock, ?_, ?_⟩)
  · intro i
    fin_cases i
    · exact L.bump 0
    · exact hP
    · exact hQ
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact hP₀ | exact hP₀.symm
      | exact hQ₀ | exact hQ₀.symm
      | exact hPQ | exact hPQ.symm

/-- A middle cross with two feet on each arc is excluded even when the
paths have terminal stubs on either extreme ordinary bump. -/
theorem Leap.no_middle_coterminal_cross_after_deletion {k : ℕ} (L : Leap S k)
    (hk : 3 ≤ k) (hno : ¬ HasSocietyObstruction S) {v : V} (hv : v ∈ V(L.path 0))
    (hjump : L.NoJumpAfterDeleting v)
    {P Q : Graph V E} {a b c d : V} (hP : IsBump S P a c) (hQ : IsBump S Q b d)
    (hPQ : Disjoint V(P) V(Q)) (hvPQ : v ∉ V(P) ∪ V(Q))
    (hc₁ : c ∈ S.Ω.interval (L.left 1) (L.right 1))
    (hb₁ : b ∈ S.Ω.interval (L.left 1) (L.right 1))
    (hak : a ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)))
    (hdk : d ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)))
    (hP₁ : IsCoterminalOn (L.path 1) P (L.left 1) (L.right 1) a c)
    (hPk : IsCoterminalOn (L.path (Fin.last k)) P (L.left (Fin.last k)) (L.right (Fin.last k)) a c)
    (hQ₁ : IsCoterminalOn (L.path 1) Q (L.left 1) (L.right 1) b d)
    (hQk : IsCoterminalOn (L.path (Fin.last k)) Q (L.left (Fin.last k)) (L.right (Fin.last k)) b d)
    (hclock : S.Ω.IsClockwiseSeq [L.left 0, a, b, L.right 0, c, d]) : False := by
  obtain ⟨h₁, h₁k⟩ := Leap.first_and_last_ordinary hk
  have h₀k := h₁.trans h₁k
  have avoid {R : Graph V E} {u w y : V} {i : Fin (k + 1)}
      (hi : (0 : Fin (k + 1)) ≠ i) (h : IsGraphPathWithEnds S.G R u y)
      (hco : IsCoterminalOn (L.path i) R (L.left i) (L.right i) u y)
      (hu : u ∈ S.Ω.bar) (hue : u ∉ ({L.left i, L.right i} : Set V))
      (hw : w ∈ V(R)) (hw₀ : w ∈ V(L.path 0)) :
      ∃ J, J ≤ R ∧ IsGraphPathWithEnds S.G J w u ∧ Disjoint V(J) V(L.path i) :=
    coterminal_subpath_avoiding_border h hco (fun h => hue ((L.bump i).2 ⟨h, hu⟩)) hw
      (disjoint_left.mp (L.disjoint hi) hw₀)
  refine L.no_middle_cross_of_access_after_deletion hk hno hv hjump hP hQ hPQ hvPQ hclock ?_
  rintro T (rfl | rfl) w hw hw₀
  · exact ⟨⟨c, (avoid h₁.ne hP.1.1.symm (coterminal_swap hP₁) hc₁.1.1 hc₁.1.2 hw hw₀).imp
        (fun _ h => ⟨hc₁, h⟩)⟩,
      ⟨a, (avoid h₀k.ne hP.1.1 hPk hak.1.1 (fun h => hak.1.2 (pair_comm _ _ ▸ h)) hw hw₀).imp
        (fun _ h => ⟨hak, h⟩)⟩⟩
  · exact ⟨⟨b, (avoid h₁.ne hQ.1.1 hQ₁ hb₁.1.1 hb₁.1.2 hw hw₀).imp
        (fun _ h => ⟨hb₁, h⟩)⟩,
      ⟨d, (avoid h₀k.ne hQ.1.1.symm (coterminal_swap hQk) hdk.1.1
        (fun h => hdk.1.2 (pair_comm _ _ ▸ h)) hw hw₀).imp (fun _ h => ⟨hdk, h⟩)⟩⟩


/-- An exterior cross together with a middle attachment from the
inside crossing foot gives a separated doublecross, with a spare
middle bump as the connector. -/
theorem Leap.separated_doublecross_of_exterior_cross_and_middle_arm {k : ℕ} (L : Leap S k)
    (hk : 3 ≤ k) {j : Fin (k + 1)} (hj₁ : 1 < j) (hjk : j < Fin.last k)
    {P Q H : Graph V E} {a b c d z : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d)
    (hH : IsBump S H (L.right 0) z) (hz : z ∈ L.middleBoundary 1 (Fin.last k))
    (hPQ : Disjoint V(P) V(Q)) (hPH : Disjoint V(P) V(H)) (hQH : Disjoint V(Q) V(H))
    (hPj : Disjoint V(P) V(L.path j)) (hQj : Disjoint V(Q) V(L.path j))
    (hHj : Disjoint V(H) V(L.path j))
    (hPk : Disjoint V(P) V(L.path (Fin.last k))) (hQk : Disjoint V(Q) V(L.path (Fin.last k)))
    (hHk : Disjoint V(H) V(L.path (Fin.last k)))
    (horder : ∀ {W : List V}, S.Ω.IsClockwiseSeq (L.right 1 :: L.left 1 :: W) →
      S.Ω.IsClockwiseSeq ([a,b,c,d] ++ W)) : HasSeparatedDoublecross S := by
  let u := L.left 1
  let v := L.right 1
  let r := L.right 0
  let s := L.left (Fin.last k)
  let t := L.right (Fin.last k)
  let u' := L.left j
  let v' := L.right j
  obtain ⟨h₁, h₁k⟩ := Leap.first_and_last_ordinary hk
  have h₀j := h₁.trans hj₁
  have h₀k := h₁.trans h₁k
  have base : S.Ω.IsClockwiseSeq [v,u,u',s,r,t,v'] := by
    have ord : S.Ω.IsClockwiseSeq [u,u',s,r,t,v',v] := clockwise_map_of_increasing L.clockwise
      (I := [leapLeft 1, leapLeft j, leapLeft (Fin.last k), leapRight 0,
        leapRight (Fin.last k), leapRight j, leapRight 1])
      (List.isChain_iff_pairwise.mp (by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        simp only [Fin.lt_def, Leap.left_val, Leap.right_zero, Leap.right_val h₁.ne',
          Leap.right_val h₀j.ne', Leap.right_val h₀k.ne', Fin.val_zero, Fin.val_last] at *
        omega))
    exact ord.append_comm (L₂ := [v])
  have order := horder base
  have hJk : Disjoint (V(L.path j) \ {v',u'}) V(L.path (Fin.last k)) :=
    (L.disjoint hjk.ne).mono_left sdiff_subset
  have bare : S.Ω.IsClockwiseSeq [v,u,s,r,t] := base.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have connector {p q x y : V} {Ω : CyclicPerm V}
      (hx : x ∈ Ω.interval p q) (he : x ≠ y) :
      x ∈ closedSocietyInterval Ω p q \ {q, y, p} := by
    refine ⟨Or.inr hx, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact hx.1.2 (Or.inr rfl)
    · exact he rfl
    · exact hx.1.2 (Or.inl rfl)
  have rev {P : Graph V E} {x y : V} (h : IsBump S P x y) : IsBump S P y x :=
    ⟨Society.IsOmegaPathWithEnds.symm S h.1, h.2.trans (pair_comm _ _).subset⟩
  rcases hz with hzu | hzv
  · have hlast : S.Ω.IsClockwiseSeq [a,b,c,d,z,s,r,t] :=
      horder (clockwise_insert_between S.Ω (L := [v]) (M := [r,t]) bare hzu)
    have hvb : v' ∈ S.Ω.interval t b := S.Ω.mem_interval_rotate_left
      (S.Ω.mem_interval_of_lt order (i₁ := 1) (i₂ := 7) (i₃ := 8) (by decide) (by decide) (by simp))
    have hud : u' ∈ S.Ω.interval d s :=
      S.Ω.mem_interval_of_lt order (i₁ := 3) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)
    have hvc : v' ≠ c := fun e => disjoint_left.mp hPj hP.1.1.right_mem
      (e ▸ (L.bump j).1.1.right_mem)
    have hur : u' ≠ r := by
      intro e
      apply disjoint_left.mp (L.disjoint h₀j.ne) (L.bump 0).1.1.right_mem
      change L.right 0 ∈ V(L.path j)
      rw [← show L.left j = L.right 0 from e]
      exact (L.bump j).1.1.left_mem
    exact separated_doublecross_of_free_connector (Or.inl rfl) hlast hP hQ (rev hH)
      (L.bump (Fin.last k)) hPQ hPH hPk hQH hQk hHk (L.bump j).1.1.symm
      (let h := connector hvb hvc; ⟨Or.inr h.1, h.2⟩)
      (let h := connector hud hur; ⟨Or.inr h.1, fun hz => h.2
        (hz.elim (fun e => Or.inr (Or.inr e)) (fun hz => hz.elim (fun e => Or.inr (Or.inl e)) Or.inl))⟩)
      (hPj.symm.mono_left sdiff_subset) (hQj.symm.mono_left sdiff_subset)
      (hHj.symm.mono_left sdiff_subset) hJk
  · have rot : S.Ω.IsClockwiseSeq [t,z,v,u,s,r] :=
      clockwise_insert_in_gap S.Ω (bare.append_comm (L₂ := [t])) hzv
    have hlast : S.Ω.IsClockwiseSeq [a,b,c,d,s,r,t,z] := horder
      (rot.append_comm (L₁ := [t,z]))
    have krev := clockwise_reverse _ hlast
    have hrev : S.Ω.reverse.IsClockwiseSeq [d,c,b,a,z,t,r,s] := by
      change S.Ω.reverse.IsClockwiseSeq ([z,t,r,s] ++ [d,c,b,a]) at krev
      exact krev.append_comm
    have hreverse (x y : V) : S.Ω.reverse.interval x y = S.Ω.interval y x :=
      GraphMinor.GM14.interval_reverse S.Ω x y
    have huc : u' ∈ S.Ω.reverse.interval s c := by
      rw [hreverse]
      exact S.Ω.mem_interval_of_lt order (i₁ := 2) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)
    have hva : v' ∈ S.Ω.reverse.interval a t := by
      rw [hreverse]
      exact S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt order
        (i₁ := 0) (i₂ := 7) (i₃ := 8) (by decide) (by decide) (by simp))
    have hub : u' ≠ b := fun e => disjoint_left.mp hQj hQ.1.1.left_mem
      (e ▸ (L.bump j).1.1.left_mem)
    have hvr : v' ≠ r := by
      intro e
      apply disjoint_left.mp (L.disjoint h₀j.ne) (L.bump 0).1.1.right_mem
      change L.right 0 ∈ V(L.path j)
      rw [← show L.right j = L.right 0 from e]
      exact (L.bump j).1.1.right_mem
    exact separated_doublecross_of_free_connector (Or.inr rfl) hrev (rev hQ)
      (rev hP) (rev hH) (rev (L.bump (Fin.last k))) hPQ.symm hQH hQk hPH hPk hHk
      (L.bump j).1.1
      (let h := connector huc hub; ⟨Or.inr h.1, h.2⟩)
      (let h := connector hva hvr; ⟨Or.inr h.1, fun hz => h.2
        (hz.elim (fun e => Or.inr (Or.inr e)) (fun hz => hz.elim (fun e => Or.inr (Or.inl e)) Or.inl))⟩)
      (hQj.symm.mono_left sdiff_subset) (hPj.symm.mono_left sdiff_subset)
      (hHj.symm.mono_left sdiff_subset) ((L.disjoint hjk.ne).mono_left sdiff_subset)

theorem Leap.exposure_to_boundary_with_spare_bump {k : ℕ} (L : Leap S k) (hk : 4 ≤ k)
    {v : V} (hexp : L.ExposedAt v) :
    ∃ (J : Graph V E) (z : V) (j : Fin (k + 1)), 1 < j ∧ j < Fin.last k ∧
      IsGraphPathWithEnds S.G J v z ∧ z ∈ L.middleBoundary 1 (Fin.last k) ∧
      V(J) ∩ S.Ω.bar ⊆ {v, z} ∧ V(J) ∩ V(L.path 0) ⊆ {v} ∧
      Disjoint V(J) V(L.path 1) ∧ Disjoint V(J) V(L.path (Fin.last k)) ∧
      Disjoint V(J) V(L.path j) := by
  obtain ⟨H, w, hv, hH, hHi, hw⟩ := hexp
  obtain ⟨h₁, h₁k⟩ := Leap.first_and_last_ordinary (show 3 ≤ k by omega)
  have hw₀ := (L.middle_contact_not_on_crossing (by omega) hw).2
  have hH₀ : V(H) ∩ V(L.path 0) ⊆ {v} := fun _ h =>
    (L.frame_path_contacts hHi ⟨h.1, L.crossing_mem_frame h.2⟩).resolve_right (fun e => hw₀ (e ▸ h.2))
  have hHd {i : Fin (k + 1)} (hi : i ≠ 0) (hw : w ∉ V(L.path i)) : Disjoint V(H) V(L.path i) :=
    L.disjoint_from_frame_away_from_ends hHi (fun _ h => Or.inr (mem_iUnion.mpr ⟨i, h⟩))
      (disjoint_left.mp (L.disjoint hi.symm) hv) hw
  let j₂ : Fin (k + 1) := ⟨2, by omega⟩
  let j₃ : Fin (k + 1) := ⟨3, by omega⟩
  have hv₁ : (1 : Fin (k + 1)).val = 1 := Fin.val_one' _ |>.trans (Nat.mod_eq_of_lt (by omega))
  have hj₂ : 1 < j₂ ∧ j₂ < Fin.last k := by
    simp only [Fin.lt_def, j₂, hv₁, Fin.val_last]
    omega
  have hj₃ : 1 < j₃ ∧ j₃ < Fin.last k := by
    simp only [Fin.lt_def, j₃, hv₁, Fin.val_last]
    omega
  rcases hw with hw | ⟨i, hi, hik, hwi⟩
  · obtain ⟨_, _, hw₁, hwk⟩ := L.middle_boundary_not_mem_extremes h₁ h₁k hw
    obtain ⟨j, hj₁, hjk, hwj⟩ : ∃ j : Fin (k + 1), 1 < j ∧ j < Fin.last k ∧ w ∉ V(L.path j) := by
      by_cases h : w ∈ V(L.path j₂)
      · have hj₂₃ : j₂ ≠ j₃ := fun h => (by decide : (2 : ℕ) ≠ 3) (congrArg Fin.val h)
        exact ⟨j₃, hj₃.1, hj₃.2, disjoint_left.mp (L.disjoint hj₂₃) h⟩
      · exact ⟨j₂, hj₂.1, hj₂.2, h⟩
    exact ⟨H, w, j, hj₁, hjk, hH, hw,
      fun _ h => L.frame_path_contacts hHi ⟨h.1, Or.inl h.2⟩, hH₀,
      hHd h₁.ne' hw₁, hHd (h₁.trans h₁k).ne' hwk, hHd (h₁.trans hj₁).ne' hwj⟩
  · obtain ⟨T, z, hT, hTi, hz⟩ := L.exists_jump_stub hwi
    have hi₀ := (h₁.trans hi).ne'
    have hT₀ := (L.disjoint hi₀).mono_left hTi.vertexSet_mono
    have hT₁ := (L.disjoint hi.ne.symm).mono_left hTi.vertexSet_mono
    have hTk := (L.disjoint hik.ne).mono_left hTi.vertexSet_mono
    have hH₁ := hHd h₁.ne' (disjoint_left.mp (L.disjoint hi.ne.symm) hwi)
    have hHk := hHd (h₁.trans h₁k).ne' (disjoint_left.mp (L.disjoint hik.ne) hwi)
    have hzMid : z ∈ L.middleBoundary 1 (Fin.last k) := by
      rcases hz with rfl | rfl
      · exact Or.inl (S.Ω.mem_interval_of_lt
          (clockwise_map_of_increasing L.clockwise
            (I := [leapLeft 1, leapLeft i, leapLeft (Fin.last k)])
            (List.isChain_iff_pairwise.mp (by
              simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, Fin.lt_def, Leap.left_val]
              exact ⟨hi, hik⟩)))
          (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp))
      · exact Or.inr (S.Ω.mem_interval_of_lt
          (clockwise_map_of_increasing L.clockwise
            (I := [leapRight (Fin.last k), leapRight i, leapRight 1])
            (List.isChain_iff_pairwise.mp (by
              simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
              simp only [Fin.lt_def, Leap.right_val h₁.ne', Leap.right_val hi₀,
                Leap.right_val (h₁.trans h₁k).ne', Fin.val_last] at *
              omega)))
          (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp))
    obtain ⟨J, hJ, hJs⟩ := Society.exists_path_subset_union_of_paths hH hT.path
    have hJbar : V(J) ∩ S.Ω.bar ⊆ {v, z} := by
      intro q hq
      rcases hJs hq.1 with h | h
      · rcases L.frame_path_contacts hHi ⟨h, Or.inl hq.2⟩ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (hT.clean ⟨hT.path.left_mem, hq.2⟩)
      · exact Or.inr (hT.clean ⟨h, hq.2⟩)
    have hJ₀ : V(J) ∩ V(L.path 0) ⊆ {v} := fun _ h =>
      (hJs h.1).elim (fun hp => hH₀ ⟨hp, h.2⟩) (fun hp => (disjoint_left.mp hT₀ hp h.2).elim)
    have spare {j : Fin (k + 1)} (hj₁ : 1 < j) (hne : i ≠ j) :
        Disjoint V(J) V(L.path j) :=
      ((hHd (h₁.trans hj₁).ne' (disjoint_left.mp (L.disjoint hne) hwi)).union_left
        ((L.disjoint hne).mono_left hTi.vertexSet_mono)).mono_left hJs
    obtain ⟨j, hj₁, hjk, hne⟩ : ∃ j : Fin (k + 1), 1 < j ∧ j < Fin.last k ∧ i ≠ j := by
      by_cases h : i = j₂
      · exact ⟨j₃, hj₃.1, hj₃.2,
          fun e => (by decide : (2 : ℕ) ≠ 3) (congrArg Fin.val (h.symm.trans e))⟩
      · exact ⟨j₂, hj₂.1, hj₂.2, h⟩
    exact ⟨J, z, j, hj₁, hjk, hJ, hzMid, hJbar, hJ₀, (hH₁.union_left hT₁).mono_left hJs,
      (hHk.union_left hTk).mono_left hJs, spare hj₁ hne⟩

/-- A path can reach its exterior foot from every point off the first
ordinary bump, without meeting that bump or the deleted vertex. -/
def Leap.HasOuterAccess {k : ℕ} (L : Leap S k) (T : Graph V E) (v p : V) : Prop :=
  ∀ w ∈ V(T), w ∉ V(L.path 1) →
    ∃ R, v ∉ V(R) ∧ IsGraphPathWithEnds S.G R w p ∧ Disjoint V(R) V(L.path 1)

theorem Leap.outer_access_of_coterminal {k : ℕ} (L : Leap S k) {T : Graph V E}
    {v p q : V} (hT : IsGraphPathWithEnds S.G T p q)
    (hv : v ∉ V(T)) (hp : p ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hc : IsCoterminalOn (L.path 1) T (L.left 1) (L.right 1) p q) :
    L.HasOuterAccess T v p := by
  have hp₁ : p ∉ V(L.path 1) := fun h =>
    hp.1.2 (pair_comm _ _ ▸ (L.bump 1).2 ⟨h,hp.1.1⟩)
  intro x hx hx₁
  obtain ⟨R,hRT,hR,hR₁⟩ := coterminal_subpath_avoiding_border hT hc hp₁ hx hx₁
  exact ⟨R,fun h => hv (hRT.vertexSet_mono h),hR,hR₁⟩

/-- If the exposed vertex is different from the outside crossing foot,
an exterior coterminal cross cannot survive its deletion. The two
middle feet of the cross are in the open exterior arc. -/
theorem Leap.no_outer_cross_after_deleting_exposure_of_access {k : ℕ} (L : Leap S k)
    (hk : 4 ≤ k) (hno : ¬ HasSocietyObstruction S) {v : V} (hexp : L.ExposedAt v)
    (hv₀ : v ≠ L.left 0) (hjump : L.NoJumpAfterDeleting v)
    {P Q : Graph V E} {a b c d : V} (hP : IsBump S P a c) (hQ : IsBump S Q b d)
    (hPQ : Disjoint V(P) V(Q)) (hvPQ : v ∉ V(P) ∪ V(Q))
    (hPord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(L.path i))
    (hPa : L.HasOuterAccess P v c) (hQa : L.HasOuterAccess Q v b)
    (hb : b ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hc : c ∈ S.Ω.interval (L.right 1) (L.left 1))
    (horder : ∀ {W : List V}, S.Ω.IsClockwiseSeq (L.right 1 :: L.left 1 :: W) →
      S.Ω.IsClockwiseSeq ([a,b,c,d] ++ W)) : False := by
  obtain ⟨h₁, h₁k⟩ := Leap.first_and_last_ordinary (show 3 ≤ k by omega)
  have h₀k := h₁.trans h₁k
  obtain ⟨J, z, j, hj₁, hjk, hJ, hz, hJbar, hJ₀, hJ₁, hJk, hJj⟩ :=
    L.exposure_to_boundary_with_spare_bump hk hexp
  have hvP₀ : v ∈ V(L.path 0) := by
    obtain ⟨_, _, hv, _⟩ := hexp
    exact hv
  obtain ⟨X, Y, _, _, hX, hY, _, hXY, _⟩ := (L.bump 0).1.1.exists_split_at hvP₀
  have hYbar : V(Y) ∩ S.Ω.bar ⊆ {L.right 0} := by
    rintro x ⟨hx, hbar⟩
    rcases (L.bump 0).2 ⟨hY.le.vertexSet_mono hx, hbar⟩ with rfl | e
    · exact (hv₀ (show L.left 0 ∈ ({v} : Set V) from hXY ▸ ⟨hX.left_mem, hx⟩).symm).elim
    · exact e
  have hz_in : z ∈ S.Ω.interval (L.left 1) (L.right 1) := by
    have hclk := L.ordinary_nested_feet h₁.ne' h₁k
    rcases hz with hp | hq
    · exact S.Ω.interval_subset_interval_left (S.Ω.mem_interval_of_lt hclk
        (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)) hp
    · exact S.Ω.interval_subset_interval_right (S.Ω.mem_interval_of_lt hclk
        (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)) hq
  have hj₀ := (h₁.trans hj₁).ne'
  have avoid {T : Graph V E} {p : V} (hTa : L.HasOuterAccess T v p)
      (hp : p ∈ S.Ω.interval (L.right 1) (L.left 1)) (hvT : v ∉ V(T)) :
      Disjoint V(T) (V(Y) ∪ V(J)) := by
    refine disjoint_left.mpr fun w hw hwYJ => ?_
    have hw₁ : w ∉ V(L.path 1) := hwYJ.elim
      (fun h => disjoint_left.mp (L.disjoint h₁.ne) (hY.le.vertexSet_mono h))
      (fun h => disjoint_left.mp hJ₁ h)
    obtain ⟨D, hvD, hD, hD₁⟩ := hTa w hw hw₁
    rcases hwYJ with hwY | hwJ
    · obtain ⟨N, hN, hvN, hN₁⟩ :=
        L.path_from_crossing_foot_avoiding_deleted_vertex hY.symm hwY hD hvD h₁.ne' hD₁
      exact hjump 1 h₁.ne' N p _ hN.symm hvN hN₁ hp (L.crossing_feet_on_sides h₁.ne').2
    · obtain ⟨A, B, _, _, hA, hB, _, hAB, _⟩ := hJ.exists_split_at hwJ
      have hvB : v ∉ V(B) := fun h =>
        hvT ((show v ∈ ({w} : Set V) from hAB ▸ ⟨hA.left_mem, h⟩) ▸ hw)
      obtain ⟨N, hN, hNV⟩ := Society.exists_path_subset_union_of_paths hD.symm (hB.mono hJ.le)
      exact hjump 1 h₁.ne' N p z hN (fun h => (hNV h).elim hvD hvB)
        ((hD₁.union_left (hJ₁.mono_left hB.le.vertexSet_mono)).mono_left hNV) hp hz_in
  have hPH' := avoid hPa hc (fun h => hvPQ (Or.inl h))
  have hQH' := avoid hQa hb (fun h => hvPQ (Or.inr h))
  obtain ⟨H, hH, hHV⟩ :=
    Society.exists_path_subset_union_of_paths (hY.symm.mono (L.bump 0).1.1.le) hJ
  have hz_info := L.middle_boundary_not_mem_extremes h₁ h₁k hz
  have hHb : IsBump S H (L.right 0) z := by
    refine ⟨⟨hH, fun e => hz_info.2.1 (e ▸ (L.bump 0).1.1.right_mem),
      (L.bump 0).1.2.2.2, hz_info.1⟩, ?_⟩
    rintro w ⟨hw, hb⟩
    rcases hHV hw with hw | hw
    · exact Or.inl (hYbar ⟨hw, hb⟩)
    · rcases hJbar ⟨hw, hb⟩ with rfl | e
      · exact Or.inl (hYbar ⟨hY.left_mem, hb⟩)
      · exact Or.inr e
  have hHj := (((L.disjoint hj₀.symm).mono_left hY.le.vertexSet_mono).union_left hJj).mono_left hHV
  have hHk := (((L.disjoint h₀k.ne).mono_left hY.le.vertexSet_mono).union_left hJk).mono_left hHV
  exact hno (Or.inr (Or.inr (Or.inr (L.separated_doublecross_of_exterior_cross_and_middle_arm
    (by omega) hj₁ hjk hP hQ hHb hz hPQ (hPH'.mono_right hHV) (hQH'.mono_right hHV)
    (hPord j hj₀ hj₁.ne') (hQord j hj₀ hj₁.ne') hHj
    (hPord _ h₀k.ne' h₁k.ne') (hQord _ h₀k.ne' h₁k.ne') hHk horder))))

theorem Leap.no_outer_coterminal_cross_after_deleting_exposure {k : ℕ} (L : Leap S k)
    (hk : 4 ≤ k) (hno : ¬ HasSocietyObstruction S) {v : V} (hexp : L.ExposedAt v)
    (hv₀ : v ≠ L.left 0) (hjump : L.NoJumpAfterDeleting v)
    {P Q : Graph V E} {a b c d : V} (hP : IsBump S P a c) (hQ : IsBump S Q b d)
    (hPQ : Disjoint V(P) V(Q)) (hvPQ : v ∉ V(P) ∪ V(Q))
    (hPord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(L.path i))
    (hPco : IsCoterminalOn (L.path 1) P (L.left 1) (L.right 1) a c)
    (hQco : IsCoterminalOn (L.path 1) Q (L.left 1) (L.right 1) b d)
    (hb : b ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hc : c ∈ S.Ω.interval (L.right 1) (L.left 1))
    (horder : ∀ {W : List V}, S.Ω.IsClockwiseSeq (L.right 1 :: L.left 1 :: W) →
      S.Ω.IsClockwiseSeq ([a,b,c,d] ++ W)) : False := by
  exact L.no_outer_cross_after_deleting_exposure_of_access hk hno hexp hv₀ hjump hP hQ hPQ hvPQ hPord hQord
    (L.outer_access_of_coterminal hP.1.1.symm (fun h => hvPQ (Or.inl h)) hc (coterminal_swap hPco))
    (L.outer_access_of_coterminal hQ.1.1 (fun h => hvPQ (Or.inr h)) hb hQco) hb hc horder

theorem intervalList_sublist_of_restriction {Ω Ω' : CyclicPerm V} {X : Set V}
    (hΩ : Ω.IsRestriction X Ω') {p q : V} (hp : p ∈ Ω'.bar) (hq : q ∈ Ω'.bar)
    (hpq : p ≠ q) (hclock : Ω.IsClockwiseSeq [p,q]) :
    List.Sublist (Ω'.intervalList hp hq) (Ω.intervalList (hΩ.bar_subset hp) (hΩ.bar_subset hq)) := by
  classical
  let I := Ω.intervalList (hΩ.bar_subset hp) (hΩ.bar_subset hq)
  let J := Ω'.intervalList hp hq
  have hpair : Ω'.IsClockwiseSeq [p,q] := by
    refine hΩ.isClockwiseSeq_iff.mpr ⟨?_, hclock⟩
    intro x hx
    simp only [mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  have hI : Ω.IsClockwiseSeq (p :: (I ++ [q])) :=
    by simpa only [List.append_nil, List.nil_append, List.singleton_append, List.cons_append, List.append_assoc, I, J] using
      clockwise_refine_interval Ω (hΩ.bar_subset hp) (hΩ.bar_subset hq) hclock
  have hJ : Ω.IsClockwiseSeq (p :: (J ++ [q])) :=
    by simpa only [List.append_nil, List.nil_append, List.singleton_append, List.cons_append, List.append_assoc, I, J] using
      (hΩ.isClockwiseSeq_iff.mp (clockwise_refine_interval Ω' hp hq hpair)).2
  have order {K : List V} (hK : Ω.IsClockwiseSeq (p :: (K ++ [q])))
      {i j : Fin K.length} (h : i < j) : K.get i ∈ Ω.interval p (K.get j) := by
    have hq' : j.val + 1 < (p :: (K ++ [q])).length := by simp
    have hp' : 0 < i.val + 1 := by omega
    have hij' : i.val + 1 < j.val + 1 := by omega
    have hx := Ω.mem_interval_of_lt hK (i₁ := 0) hp' hij' hq'
    simpa only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_append_left i.isLt,
      List.getElem_append_left j.isLt, List.get_eq_getElem] using hx
  have find (i : Fin J.length) : ∃ j : Fin I.length, I.get j = J.get i := by
    have hmem : J.get i ∈ Ω'.interval p q :=
      (Ω'.mem_intervalList_iff hp hq hpq _).mp (List.get_mem _ _)
    rw [hΩ.interval_eq hp hq] at hmem
    exact List.mem_iff_get.mp ((Ω.mem_intervalList_iff (hΩ.bar_subset hp) (hΩ.bar_subset hq) hpq _).mpr hmem.1)
  choose f hf using find
  have hfmono : StrictMono f := by
    intro i j hij
    have h := order hJ hij
    rcases lt_trichotomy (f i) (f j) with hlt | he | hgt
    · exact hlt
    · exact (h.1.2 (Or.inr ((hf i).symm.trans ((congrArg I.get he).trans (hf j))))).elim
    · have hh := Ω.mem_interval_rotate_left (order hI hgt)
      rw [hf i, hf j] at hh
      exact (disjoint_left.mp (Ω.disjoint_interval_swap _ _) h hh).elim
  exact List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr ⟨OrderEmbedding.ofStrictMono f hfmono, fun i => (hf i).symm⟩


private theorem insert_member_in_four_term_sublist {K : List V} {a b c d x : V}
    (hs : List.Sublist [a,b,c,d] K) (hx : x ∈ K) (hne : x ∉ [a,b,c,d]) :
    List.Sublist [x,a,b,c,d] K ∨ List.Sublist [a,x,b,c,d] K ∨
      List.Sublist [a,b,x,c,d] K ∨ List.Sublist [a,b,c,x,d] K ∨ List.Sublist [a,b,c,d,x] K := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  obtain ⟨U, W, e, hU, hW⟩ := List.sublist_append_iff.mp hs
  have hw : W.Sublist B := by
    rcases List.sublist_cons_iff.mp hW with h | ⟨D, he, _⟩
    · exact h
    · exact (hne (e.symm ▸ List.mem_append_right U (he.symm ▸ List.mem_cons_self))).elim
  have splice {L R : List V} (hL : L.Sublist A) (hR : R.Sublist B) :
      (L ++ x :: R).Sublist (A ++ x :: B) := hL.append (hR.cons_cons x)
  rcases U with _ | ⟨u, U⟩
  · change [a,b,c,d] = W at e
    subst W
    exact Or.inl (splice hU hw)
  obtain ⟨e₁, t₁⟩ := List.cons.inj e
  subst u
  rcases U with _ | ⟨u, U⟩
  · change [b,c,d] = W at t₁
    subst W
    exact Or.inr (Or.inl (splice hU hw))
  obtain ⟨e₂, t₂⟩ := List.cons.inj t₁
  subst u
  rcases U with _ | ⟨u, U⟩
  · change [c,d] = W at t₂
    subst W
    exact Or.inr (Or.inr (Or.inl (splice hU hw)))
  obtain ⟨e₃, t₃⟩ := List.cons.inj t₂
  subst u
  rcases U with _ | ⟨u, U⟩
  · change [d] = W at t₃
    subst W
    exact Or.inr (Or.inr (Or.inr (Or.inl (splice hU hw))))
  obtain ⟨e₄, t₄⟩ := List.cons.inj t₃
  subst u
  have hU' : U = [] := List.append_eq_nil_iff.mp t₄.symm |>.1
  have hW' : W = [] := List.append_eq_nil_iff.mp t₄.symm |>.2
  subst U W
  exact Or.inr (Or.inr (Or.inr (Or.inr (splice hU hw))))

private theorem four_disjoint_bumps {A B C D : Graph V E}
    (hAB : Disjoint V(A) V(B)) (hAC : Disjoint V(A) V(C)) (hAD : Disjoint V(A) V(D))
    (hBC : Disjoint V(B) V(C)) (hBD : Disjoint V(B) V(D)) (hCD : Disjoint V(C) V(D)) :
    Pairwise fun i j : Fin 4 => Disjoint V((![A,B,C,D] : Fin 4 → Graph V E) i)
      V((![A,B,C,D] : Fin 4 → Graph V E) j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact hAB | exact hAB.symm | exact hAC | exact hAC.symm
    | exact hAD | exact hAD.symm | exact hBC | exact hBC.symm
    | exact hBD | exact hBD.symm | exact hCD | exact hCD.symm

private theorem gridlet_of_bumps_in_order {A B C D : Graph V E} {a b c d e f g h : V}
    (horder : S.Ω.IsClockwiseSeq [a,b,c,f,d,e,h,g])
    (hA : IsBump S A a e) (hB : IsBump S B b f) (hC : IsBump S C c g) (hD : IsBump S D d h)
    (hdis : Pairwise fun i j : Fin 4 => Disjoint V((![A,B,C,D] : Fin 4 → Graph V E) i)
      V((![A,B,C,D] : Fin 4 → Graph V E) j)) : HasSocietyObstruction S := by
  refine Or.inr (Or.inr (Or.inl ⟨![a,b,c,d], ![e,f,g,h], ![A,B,C,D], Or.inl horder, ?_, ?_⟩))
  · intro i
    fin_cases i <;> assumption
  · intro i j hij x hx
    exact (disjoint_left.mp (hdis hij) hx.1 hx.2).elim

/-- An exterior cross disjoint from the crossing bump of the leap
forces an obstruction using that bump and two ordinary bumps. -/
theorem Leap.obstruction_of_disjoint_exterior_cross {k : ℕ} (L : Leap S k) (hk : 3 ≤ k)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hP₀ : Disjoint V(P) V(L.path 0)) (hQ₀ : Disjoint V(Q) V(L.path 0))
    (hPord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(L.path i))
    (hord : List.Sublist [a,b,c,d] ([L.right 1] ++
      S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 ++ [L.left 1])) :
    HasSocietyObstruction S := by
  obtain ⟨h₁, h₁k⟩ := Leap.first_and_last_ordinary hk
  have h₀k := h₁.trans h₁k
  let j : Fin (k + 1) := ⟨2, by omega⟩
  have hj₁ : 1 < j := by
    simp only [Fin.lt_def, Fin.val_one', j, Nat.mod_eq_of_lt (show 1 < k + 1 by omega)]
    decide
  have hjk : j < Fin.last k := by change 2 < k; omega
  have hj₀ := (h₁.trans hj₁).ne'
  let p := L.left j
  let q := L.right j
  let u := L.left (Fin.last k)
  let w := L.right (Fin.last k)
  let x := L.left 0
  let y := L.right 0
  let K := [L.right 1] ++ S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 ++ [L.left 1]
  have hbase : S.Ω.IsClockwiseSeq (K ++ [p,u,y,w,q]) := by
    apply clockwise_refine_interval S.Ω (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1
    have ord : S.Ω.IsClockwiseSeq [L.left 1,p,u,y,w,q,L.right 1] :=
      clockwise_map_of_increasing L.clockwise
        (I := [leapLeft 1, leapLeft j, leapLeft (Fin.last k), leapRight 0,
          leapRight (Fin.last k), leapRight j, leapRight 1])
        (List.isChain_iff_pairwise.mp (by
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          simp only [Fin.lt_def, Leap.left_val, Leap.right_zero, Leap.right_val h₁.ne',
            Leap.right_val hj₀, Leap.right_val h₀k.ne', Fin.val_zero, Fin.val_last] at *
          omega))
    exact ord.append_comm (L₂ := [L.right 1])
  have hx : x ∈ K := by
    have h := (L.crossing_feet_on_sides h₁.ne').1
    exact List.mem_append_left _ (List.mem_append_right _
      ((S.Ω.mem_intervalList_iff _ _ (L.bump 1).1.2.1.symm _).mpr h))
  have hne : x ∉ [a,b,c,d] := by
    intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    have hx₀ := (L.bump 0).1.1.left_mem
    rcases h with rfl | rfl | rfl | rfl
    · exact disjoint_left.mp hP₀ hP.1.1.left_mem hx₀
    · exact disjoint_left.mp hQ₀ hQ.1.1.left_mem hx₀
    · exact disjoint_left.mp hP₀ hP.1.1.right_mem hx₀
    · exact disjoint_left.mp hQ₀ hQ.1.1.right_mem hx₀
  have hPj := hPord j hj₀ hj₁.ne'
  have hQj := hQord j hj₀ hj₁.ne'
  have hPk := hPord _ h₀k.ne' h₁k.ne'
  have hQk := hQord _ h₀k.ne' h₁k.ne'
  have hjk' := L.disjoint hjk.ne
  have h₀j := L.disjoint hj₀.symm
  have rev {P : Graph V E} {x y : V} (h : IsBump S P x y) : IsBump S P y x :=
    ⟨Society.IsOmegaPathWithEnds.symm S h.1, h.2.trans (pair_comm _ _).subset⟩
  have connector {p q x y : V} {Ω : CyclicPerm V}
      (hx : x ∈ Ω.interval p q) (he : x ≠ y) :
      x ∈ closedSocietyInterval Ω p q \ {q, y, p} := by
    refine ⟨Or.inr hx, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact hx.1.2 (Or.inr rfl)
    · exact he rfl
    · exact hx.1.2 (Or.inl rfl)
  rcases insert_member_in_four_term_sublist hord hx hne with h | h | h | h | h
  · have hcw : S.Ω.IsClockwiseSeq [x,a,b,c,d,p,u,y,w,q] :=
      hbase.sublist (h.append (List.Sublist.refl _))
    have hrev := clockwise_reverse S.Ω hcw
    change S.Ω.reverse.IsClockwiseSeq ([q,w,y,u,p] ++ [d,c,b,a,x]) at hrev
    have order : S.Ω.reverse.IsClockwiseSeq [d,c,b,a,x,q,w,y,u,p] := hrev.append_comm
    have hpc : p ∈ S.Ω.reverse.interval u c := S.Ω.reverse.mem_interval_rotate_left
      (S.Ω.reverse.mem_interval_of_lt order (i₁ := 1) (i₂ := 8) (i₃ := 9)
        (by decide) (by decide) (by simp))
    have hqw : q ∈ S.Ω.reverse.interval a w :=
      S.Ω.reverse.mem_interval_of_lt order (i₁ := 3) (i₂ := 5) (i₃ := 6)
        (by decide) (by decide) (by simp)
    have hpb : p ≠ b := fun e => disjoint_left.mp hQj hQ.1.1.left_mem
      (e ▸ (show p ∈ V(L.path j) from (L.bump j).1.1.left_mem))
    have hqy : q ≠ y := by
      intro e
      apply disjoint_left.mp h₀j (L.bump 0).1.1.right_mem
      change y ∈ V(L.path j)
      exact e ▸ (show q ∈ V(L.path j) from (L.bump j).1.1.right_mem)
    refine Or.inr (Or.inr (Or.inr (separated_doublecross_of_free_connector (Or.inr rfl)
      (order.sublist (M := [d,c,b,a,x,w,y,u]) (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
      (rev hQ) (rev hP) (L.bump 0) (rev (L.bump (Fin.last k))) hPQ.symm hQ₀ hQk hP₀ hPk
      (L.disjoint h₀k.ne) (L.bump j).1.1
      (let h := connector hpc hpb; ⟨Or.inr h.1, h.2⟩)
      (let h := connector hqw hqy; ⟨Or.inr h.1, fun hz => h.2
        (hz.elim (fun e => Or.inr (Or.inr e)) (fun hz => hz.elim (fun e => Or.inr (Or.inl e)) Or.inl))⟩)
      (hQj.symm.mono_left sdiff_subset) (hPj.symm.mono_left sdiff_subset)
      (h₀j.symm.mono_left sdiff_subset) (hjk'.mono_left sdiff_subset))))
  · have hcw : S.Ω.IsClockwiseSeq [a,x,b,c,d,p,u,y,w,q] :=
      hbase.sublist (h.append (List.Sublist.refl _))
    have hrep : S.Ω.IsClockwiseSeq ([a] ++ [x,b,c,d,p,y,q]) := hcw.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    exact gridlet_of_bumps_in_order hrep.append_comm (L.bump 0) hQ (rev hP) (L.bump j)
      (four_disjoint_bumps hQ₀.symm hP₀.symm h₀j hPQ.symm hQj hPj)
  · have hcw : S.Ω.IsClockwiseSeq [a,b,x,c,d,p,u,y,w,q] :=
      hbase.sublist (h.append (List.Sublist.refl _))
    refine Or.inr (Or.inl ⟨![a,b,x], ![c,d,y], ![P,Q,L.path 0],
      hcw.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil), ?_, ?_⟩)
    · intro i
      fin_cases i <;> first | exact hP | exact hQ | exact L.bump 0
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact (hij rfl).elim | exact hPQ | exact hPQ.symm
        | exact hP₀ | exact hP₀.symm | exact hQ₀ | exact hQ₀.symm
  · have hcw : S.Ω.IsClockwiseSeq [a,b,c,x,d,p,u,y,w,q] :=
      hbase.sublist (h.append (List.Sublist.refl _))
    have hrep : S.Ω.IsClockwiseSeq ([a,b,c,x] ++ [d,p,y,q]) := hcw.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    exact gridlet_of_bumps_in_order hrep.append_comm (rev hQ) (L.bump j) (rev (L.bump 0)) hP
      (four_disjoint_bumps hQj hQ₀ hPQ.symm h₀j.symm hPj.symm hP₀.symm)
  · have hcw : S.Ω.IsClockwiseSeq [a,b,c,d,x,p,u,y,w,q] :=
      hbase.sublist (h.append (List.Sublist.refl _))
    have hqb : q ∈ S.Ω.interval w b := S.Ω.mem_interval_rotate_left
      (S.Ω.mem_interval_of_lt hcw (i₁ := 1) (i₂ := 8) (i₃ := 9) (by decide) (by decide) (by simp))
    have hpu : p ∈ S.Ω.interval d u :=
      S.Ω.mem_interval_of_lt hcw (i₁ := 3) (i₂ := 5) (i₃ := 6) (by decide) (by decide) (by simp)
    have hqc : q ≠ c := fun e => disjoint_left.mp hPj hP.1.1.right_mem
      (e ▸ (show q ∈ V(L.path j) from (L.bump j).1.1.right_mem))
    have hpy : p ≠ y := by
      intro e
      apply disjoint_left.mp h₀j (L.bump 0).1.1.right_mem
      change y ∈ V(L.path j)
      exact e ▸ (show p ∈ V(L.path j) from (L.bump j).1.1.left_mem)
    refine Or.inr (Or.inr (Or.inr (separated_doublecross_of_free_connector (Or.inl rfl)
      (hcw.sublist (M := [a,b,c,d,x,u,y,w]) (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
      hP hQ (L.bump 0) (L.bump (Fin.last k)) hPQ hP₀ hPk hQ₀ hQk (L.disjoint h₀k.ne)
      (L.bump j).1.1.symm
      (let h := connector hqb hqc; ⟨Or.inr h.1, h.2⟩)
      (let h := connector hpu hpy; ⟨Or.inr h.1, fun hz => h.2
        (hz.elim (fun e => Or.inr (Or.inr e)) (fun hz => hz.elim (fun e => Or.inr (Or.inl e)) Or.inl))⟩)
      (hPj.symm.mono_left sdiff_subset) (hQj.symm.mono_left sdiff_subset)
      (h₀j.symm.mono_left sdiff_subset) (hjk'.mono_left sdiff_subset))))

/-- No perimeter-compatible exterior cross survives deletion of the
outside crossing foot, once all jumps in that deletion are excluded. -/
theorem Leap.no_outer_coterminal_cross_after_deleting_outside_foot {k : ℕ} (L : Leap S k)
    (hk : 3 ≤ k) (hno : ¬ HasSocietyObstruction S)
    (hjump : L.NoJumpAfterDeleting (L.left 0))
    {P Q : Graph V E} {a b c d : V} (hP : IsBump S P a c) (hQ : IsBump S Q b d)
    (hPQ : Disjoint V(P) V(Q)) (hvPQ : L.left 0 ∉ V(P) ∪ V(Q))
    (hPord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(L.path i))
    (hPco : IsCoterminalOn (L.path 1) P (L.left 1) (L.right 1) a c)
    (hQco : IsCoterminalOn (L.path 1) Q (L.left 1) (L.right 1) b d)
    (hord : List.Sublist [a,b,c,d] ([L.right 1] ++
      S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 ++ [L.left 1])) : False := by
  obtain ⟨h₁, _⟩ := Leap.first_and_last_ordinary hk
  obtain ⟨hb, hc⟩ := middle_feet_of_closed_interval_sublist S.Ω
    (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 (L.bump 1).1.2.1.symm hord
  have avoid {T : Graph V E} {x y : V} (hT : IsGraphPathWithEnds S.G T x y)
      (hTco : IsCoterminalOn (L.path 1) T (L.left 1) (L.right 1) x y)
      (hx : x ∈ S.Ω.interval (L.right 1) (L.left 1)) (hvT : L.left 0 ∉ V(T)) :
      Disjoint V(T) V(L.path 0) := by
    refine disjoint_left.mpr fun w hwT hw₀ => ?_
    have hw₁ := disjoint_left.mp (L.disjoint h₁.ne) hw₀
    have hx₁ : x ∉ V(L.path 1) := fun h =>
      hx.1.2 (pair_comm _ _ ▸ (L.bump 1).2 ⟨h, hx.1.1⟩)
    obtain ⟨R, hRT, hR, hR₁⟩ := coterminal_subpath_avoiding_border hT hTco hx₁ hwT hw₁
    have h₀ : IsGraphPathWithEnds (L.path 0) (L.path 0) (L.right 0) (L.left 0) :=
      (L.bump 0).1.1.symm.of_le le_rfl
    obtain ⟨N, hN, hvN, hN₁⟩ := L.path_from_crossing_foot_avoiding_deleted_vertex h₀ hw₀ hR
      (fun h => hvT (hRT.vertexSet_mono h)) h₁.ne' hR₁
    exact hjump 1 h₁.ne' N x _ hN.symm hvN hN₁ hx (L.crossing_feet_on_sides h₁.ne').2
  exact hno (L.obstruction_of_disjoint_exterior_cross hk hP hQ hPQ
    (avoid hP.1.1.symm (coterminal_swap hPco) hc (fun h => hvPQ (Or.inl h)))
    (avoid hQ.1.1 hQco hb (fun h => hvPQ (Or.inr h))) hPord hQord hord)

/-- Compress a cross with at most two contacts on the outside bump,
then apply the supplied conclusion to the coterminal pair. -/
theorem Leap.no_outer_rim_cross_of_no_coterminal_cross {k : ℕ} (L : Leap S k)
    (hk : 3 ≤ k) {v : V} {out : Prop}
    (hfinish : ∀ {P Q : Graph V E} {a b c d : V}, IsBump S P a c → IsBump S Q b d →
      Disjoint V(P) V(Q) → v ∉ V(P) ∪ V(Q) →
      (∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(P) V(L.path i)) →
      (∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(L.path i)) →
      IsCoterminalOn (L.path 1) P (L.left 1) (L.right 1) a c →
      IsCoterminalOn (L.path 1) Q (L.left 1) (L.right 1) b d →
      List.Sublist [a,b,c,d] ([L.right 1] ++
        S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 ++ [L.left 1]) → out)
    (hb : IsBump (S.deleteBarVertex v) (L.path 1) (L.left 1) (L.right 1))
    (C : RimCross (S.deleteBarVertex v).G ((pathWalkTS hb.1.1.symm).support ++
      (S.deleteBarVertex v).Ω.intervalList hb.1.2.2.2 hb.1.2.2.1))
    (hRim : ((pathWalkTS hb.1.1.symm).support ++
      (S.deleteBarVertex v).Ω.intervalList hb.1.2.2.2 hb.1.2.2.1).Nodup)
    (hbar : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x | x ∈ (pathWalkTS hb.1.1.symm).support ++
      (S.deleteBarVertex v).Ω.intervalList hb.1.2.2.2 hb.1.2.2.1})
    (hPord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(C.P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(C.Q) V(L.path i))
    (hcount : ((V(C.P) ∪ V(C.Q)) ∩ V(L.path 1)).ncard ≤ 2) : out := by
  let U := S.deleteBarVertex v
  let p := L.right 1
  let q := L.left 1
  let J := U.Ω.intervalList hb.1.2.2.2 hb.1.2.2.1
  let I := S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1
  let W := pathWalkTS hb.1.1.symm
  obtain ⟨h₁, _⟩ := Leap.first_and_last_ordinary hk
  have hbarU : U.Ω.bar = S.Ω.bar \ {v} := S.Ω.restrict_bar sdiff_subset
  have hΩ : S.Ω.IsRestriction ({v}ᶜ : Set V) U.Ω :=
    ⟨hbarU, (S.Ω.isRestriction_restrict sdiff_subset).2⟩
  have hpair : S.Ω.IsClockwiseSeq [p,q] := by
    have h := (L.crossing_feet_on_sides h₁.ne').2.2
    change S.Ω.IsClockwiseSeq ([q,L.right 0] ++ [p]) at h
    exact h.append_comm.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have hJI : J.Sublist I := intervalList_sublist_of_restriction hΩ hb.1.2.2.2 hb.1.2.2.1 hb.1.2.1.symm hpair
  have Wv := vertexSet_eq_support_pathWalkTS hb.1.1.symm
  let C' : RimCross U.G ([] ++ W.support ++ J) :=
    ⟨C.P, C.Q, C.a, C.b, C.c, C.d, C.pathP, C.pathQ, C.disjoint,
      by simpa only [List.nil_append] using C.ordered,
      by simpa only [List.nil_append] using C.cleanP,
      by simpa only [List.nil_append] using C.cleanQ⟩
  obtain ⟨D, _, hDP, _, hDQ, hDPco, hDQco⟩ := C'.compress_bump hb W (isSimple_pathWalkTS _) Wv
    (by simpa only [List.nil_append] using hRim) hcount
  have in_rim {x : V} (hx : x ∈ V(C.P) ∪ V(C.Q) ∪ V(L.path 1)) (hxB : x ∈ S.Ω.bar) :
      x ∈ [q,p] ++ J := by
    by_cases hxP : x ∈ V(L.path 1)
    · rcases (L.bump 1).2 ⟨hxP, hxB⟩ with rfl | rfl <;> simp [p, q]
    · have hm := List.mem_append.mp (hbar ⟨hx.resolve_right hxP, hxB⟩)
      exact List.mem_append_right _ (hm.resolve_left (fun h => hxP (Wv.symm ▸ h)))
  have hDPclean : V(D.P) ∩ S.Ω.bar ⊆ {D.a,D.c} := by
    intro x hx
    exact D.cleanP ⟨hx.1, in_rim ((hDP hx.1).elim (fun h => Or.inl (Or.inl h)) Or.inr) hx.2⟩
  have hDQclean : V(D.Q) ∩ S.Ω.bar ⊆ {D.b,D.d} := by
    intro x hx
    exact D.cleanQ ⟨hx.1, in_rim ((hDQ hx.1).elim (fun h => Or.inl (Or.inr h)) Or.inr) hx.2⟩
  have hDPord (i : Fin (k + 1)) (hi : i ≠ 0) (hi₁ : i ≠ 1) :
      Disjoint V(D.P) V(L.path i) := ((hPord i hi hi₁).union_left (L.disjoint hi₁.symm)).mono_left hDP
  have hDQord (i : Fin (k + 1)) (hi : i ≠ 0) (hi₁ : i ≠ 1) :
      Disjoint V(D.Q) V(L.path i) := ((hQord i hi hi₁).union_left (L.disjoint hi₁.symm)).mono_left hDQ
  have hvD : v ∉ V(D.P) ∪ V(D.Q) := fun h => h.elim
    (fun h => (D.pathP.le.vertexSet_mono h).2 rfl) (fun h => (D.pathQ.le.vertexSet_mono h).2 rfl)
  have ambient_order {a b c d : V} (ho : List.Sublist [a,b,c,d] ([p] ++ J ++ [q])) :
      List.Sublist [a,b,c,d] ([p] ++ I ++ [q]) :=
    ho.trans (((List.Sublist.refl [p]).append hJI).append (List.Sublist.refl [q]))
  have finish {P Q : Graph V E} {a b c d : V} (hp : IsGraphPathWithEnds U.G P a c)
      (hq : IsGraphPathWithEnds U.G Q b d)
      (hPc : V(P) ∩ S.Ω.bar ⊆ {a,c}) (hQc : V(Q) ∩ S.Ω.bar ⊆ {b,d})
      (hd : Disjoint V(P) V(Q)) (hvPQ : v ∉ V(P) ∪ V(Q))
      (hpo : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(P) V(L.path i))
      (hqo : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(L.path i))
      (hPco : IsCoterminalOn (L.path 1) P q p a c) (hQco : IsCoterminalOn (L.path 1) Q q p b d)
      (hord : List.Sublist [a,b,c,d] ([p] ++ J ++ [q])) : out := by
    have hSub := ambient_order hord
    have horder {Z : List V} (h : S.Ω.IsClockwiseSeq (p :: q :: Z)) :
        S.Ω.IsClockwiseSeq ([a,b,c,d] ++ Z) :=
      (clockwise_refine_interval S.Ω (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 h).sublist
        (hSub.append (List.Sublist.refl Z))
    have hpc : S.Ω.IsClockwiseSeq [a,b,c,d] := by simpa only [List.append_nil] using horder hpair
    have hbP : IsBump S P a c := ⟨⟨hp.mono (deleteVertices_le _ _),
      fun e => (List.nodup_cons.mp hpc.1).1 (e.symm ▸ (by simp)),
      hpc.2.1 a (by simp), hpc.2.1 c (by simp)⟩, hPc⟩
    have hbQ : IsBump S Q b d := ⟨⟨hq.mono (deleteVertices_le _ _),
      fun e => (List.nodup_cons.mp (List.nodup_cons.mp hpc.1).2).1 (e.symm ▸ (by simp)),
      hpc.2.1 b (by simp), hpc.2.1 d (by simp)⟩, hQc⟩
    exact hfinish hbP hbQ hd hvPQ hpo hqo hPco hQco hSub
  have hDord : List.Sublist [D.a,D.b,D.c,D.d] (q :: p :: J) := D.ordered
  rcases List.sublist_cons_iff.mp hDord with hD | ⟨N, he, hN⟩
  · exact finish D.pathP D.pathQ hDPclean hDQclean D.disjoint hvD hDPord hDQord hDPco hDQco
      (hD.trans (List.prefix_append _ _).sublist)
  · obtain ⟨ha, rfl⟩ := List.cons.inj he
    have hOrder : List.Sublist [D.b,D.c,D.d,D.a] ([p] ++ J ++ [q]) := ha.symm ▸
      List.Sublist.append hN (List.Sublist.refl [q])
    exact finish D.pathQ D.pathP.symm hDQclean (by simpa only [pair_comm] using hDPclean)
      D.disjoint.symm (union_comm _ _ ▸ hvD) hDQord hDPord hDQco (coterminal_swap hDPco) hOrder

/-- Compressing an exterior strip cross with at most two contacts on
its ordinary border gives an obstruction if the chosen deletion is at the
outside foot or at an exposed vertex. -/
theorem Leap.no_outer_rim_cross_after_chosen_deletion {k : ℕ} (L : Leap S k)
    (hk : 4 ≤ k) (hno : ¬ HasSocietyObstruction S) {v : V}
    (hchoice : v = L.left 0 ∨ L.ExposedAt v) (hjump : L.NoJumpAfterDeleting v)
    (hb : IsBump (S.deleteBarVertex v) (L.path 1) (L.left 1) (L.right 1))
    (C : RimCross (S.deleteBarVertex v).G ((pathWalkTS hb.1.1.symm).support ++
      (S.deleteBarVertex v).Ω.intervalList hb.1.2.2.2 hb.1.2.2.1))
    (hRim : ((pathWalkTS hb.1.1.symm).support ++
      (S.deleteBarVertex v).Ω.intervalList hb.1.2.2.2 hb.1.2.2.1).Nodup)
    (hbar : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x | x ∈ (pathWalkTS hb.1.1.symm).support ++
      (S.deleteBarVertex v).Ω.intervalList hb.1.2.2.2 hb.1.2.2.1})
    (hPord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(C.P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(C.Q) V(L.path i))
    (hcount : ((V(C.P) ∪ V(C.Q)) ∩ V(L.path 1)).ncard ≤ 2) : False := by
  refine L.no_outer_rim_cross_of_no_coterminal_cross (by omega) (v := v) ?_
    hb C hRim hbar hPord hQord hcount
  intro P Q a b c d hP hQ hd hvPQ hpo hqo hPco hQco hord
  rcases eq_or_ne v (L.left 0) with rfl | hv₀
  · exact L.no_outer_coterminal_cross_after_deleting_outside_foot (by omega) hno hjump
      hP hQ hd hvPQ hpo hqo hPco hQco hord
  · obtain ⟨hbo, hco⟩ := middle_feet_of_closed_interval_sublist S.Ω
      (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 (L.bump 1).1.2.1.symm hord
    exact L.no_outer_coterminal_cross_after_deleting_exposure hk hno (hchoice.resolve_left hv₀) hv₀ hjump
      hP hQ hd hvPQ hpo hqo hPco hQco hbo hco (fun h =>
        (clockwise_refine_interval S.Ω (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 h).sublist
          (hord.append (List.Sublist.refl _)))

private theorem Leap.three_outer_bump_contacts_of_no_small_rim_cross {k : ℕ} (L : Leap S k)
    {v : V}
    (hb : IsBump (S.deleteBarVertex v) (L.path 1) (L.left 1) (L.right 1))
    {T : Society V E} (hT : T.G ≤ (S.deleteBarVertex v).G)
    (hTbar : S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar)
    (hTo : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(T.G) V(L.path i))
    (hRim : T.Ω.IsOrbitList ((pathWalkTS hb.1.1.symm).support ++
      (S.deleteBarVertex v).Ω.intervalList hb.1.2.2.2 hb.1.2.2.1))
    {P Q : Graph V E} (hcross : T.IsCross P Q)
    (hsmall_cross : ∀ (C : RimCross (S.deleteBarVertex v).G ((pathWalkTS hb.1.1.symm).support ++
        (S.deleteBarVertex v).Ω.intervalList hb.1.2.2.2 hb.1.2.2.1)),
      ((pathWalkTS hb.1.1.symm).support ++
        (S.deleteBarVertex v).Ω.intervalList hb.1.2.2.2 hb.1.2.2.1).Nodup →
      (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x | x ∈ (pathWalkTS hb.1.1.symm).support ++
        (S.deleteBarVertex v).Ω.intervalList hb.1.2.2.2 hb.1.2.2.1} →
      (∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(C.P) V(L.path i)) →
      (∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(C.Q) V(L.path i)) →
      ((V(C.P) ∪ V(C.Q)) ∩ V(L.path 1)).ncard ≤ 2 → False) :
    3 ≤ ((V(P) ∪ V(Q)) ∩ V(L.path 1)).ncard := by
  obtain ⟨C, hC'⟩ := RimCross.of_cross_in_orbit hT hRim hcross
  have hsub : V(C.P) ∪ V(C.Q) ⊆ V(P) ∪ V(Q) := by
    rcases hC' with h | h
    · exact union_subset_union h.1.vertexSet_mono h.2.vertexSet_mono
    · exact (union_subset_union h.1.vertexSet_mono h.2.vertexSet_mono).trans (union_comm _ _).subset
  obtain ⟨_, _, _, _, _, hp, hq, _⟩ := hcross
  have hPU := hp.1.le.vertexSet_mono
  have hQU := hq.1.le.vertexSet_mono
  have hCsub := hsub.trans (union_subset hPU hQU)
  have hbar :
      (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x | x ∈ (pathWalkTS hb.1.1.symm).support ++
        (S.deleteBarVertex v).Ω.intervalList hb.1.2.2.2 hb.1.2.2.1} :=
    fun _ hx => hRim.2.2.1.symm ▸ hTbar ⟨hx.2, hCsub hx.1⟩
  have hPord (i : Fin (k + 1)) (hi : i ≠ 0) (hi₁ : i ≠ 1) :
      Disjoint V(C.P) V(L.path i) := (hTo i hi hi₁).mono_left (subset_union_left.trans hCsub)
  have hQord (i : Fin (k + 1)) (hi : i ≠ 0) (hi₁ : i ≠ 1) :
      Disjoint V(C.Q) V(L.path i) := (hTo i hi hi₁).mono_left (subset_union_right.trans hCsub)
  by_contra! hcount
  have hfin : ((V(P) ∪ V(Q)) ∩ V(L.path 1)).Finite :=
    T.finite_V.subset (inter_subset_left.trans (union_subset hPU hQU))
  have hsmall := ncard_le_ncard (inter_subset_inter_left _ hsub) hfin
  exact hsmall_cross C hRim.1 hbar hPord hQord (by omega)

/-- An exterior strip cross after deletion of the outside crossing
foot or an exposed vertex must meet its ordinary border in at least
three vertices. -/
theorem Leap.three_outer_bump_contacts_after_chosen_deletion {k : ℕ} (L : Leap S k)
    (hk : 4 ≤ k) (hno : ¬ HasSocietyObstruction S) {v : V}
    (hchoice : v = L.left 0 ∨ L.ExposedAt v) (hjump : L.NoJumpAfterDeleting v)
    (hb : IsBump (S.deleteBarVertex v) (L.path 1) (L.left 1) (L.right 1))
    {T : Society V E} (hT : T.G ≤ (S.deleteBarVertex v).G)
    (hTbar : S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar)
    (hTo : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(T.G) V(L.path i))
    (hRim : T.Ω.IsOrbitList ((pathWalkTS hb.1.1.symm).support ++
      (S.deleteBarVertex v).Ω.intervalList hb.1.2.2.2 hb.1.2.2.1))
    {P Q : Graph V E} (hcross : T.IsCross P Q) :
    3 ≤ ((V(P) ∪ V(Q)) ∩ V(L.path 1)).ncard :=
  L.three_outer_bump_contacts_of_no_small_rim_cross hb hT hTbar hTo hRim hcross
    (L.no_outer_rim_cross_after_chosen_deletion hk hno hchoice hjump hb)

private theorem Leap.no_jump_after_deleting_flip {k : ℕ} (L : Leap S k) {v : V}
    (hjump : L.NoJumpAfterDeleting v) : L.flip.NoJumpAfterDeleting v := by
  intro i hi Q a b hQ hv hQi ha hb
  have hm₀ : Leap.mirror (0 : Fin (k + 1)) = 0 := by simp [Leap.mirror]
  have hmi : Leap.mirror i ≠ 0 := hm₀ ▸ Leap.mirror_injective.ne hi
  have hl : L.flip.left i = L.right (Leap.mirror i) := congrArg L.feet (Leap.oppositeFoot_left i)
  have hr : L.flip.right i = L.left (Leap.mirror i) := congrArg L.feet (Leap.oppositeFoot_right i)
  rw [hl, hr] at ha hb
  exact hjump (Leap.mirror i) hmi Q b a hQ.symm hv hQi hb ha

/-- By reversing the leap, an inner strip cross after deleting the
inside crossing foot or an exposed vertex also needs three contacts
on its ordinary border. -/
theorem Leap.three_inner_bump_contacts_after_chosen_deletion {k : ℕ} (L : Leap S k)
    (hk : 4 ≤ k) (hno : ¬ HasSocietyObstruction S) {v : V}
    (hchoice : v = L.right 0 ∨ L.ExposedAt v) (hjump : L.NoJumpAfterDeleting v)
    (hb : IsBump (S.deleteBarVertex v) (L.path (Fin.last k)) (L.left (Fin.last k)) (L.right (Fin.last k)))
    {T : Society V E} (hT : T.G ≤ (S.deleteBarVertex v).G)
    (hTbar : S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar)
    (hTo : ∀ i, i ≠ 0 → i ≠ Fin.last k → Disjoint V(T.G) V(L.path i))
    (hRim : T.Ω.IsOrbitList ((pathWalkTS hb.1.1).support ++
      (S.deleteBarVertex v).Ω.intervalList hb.1.2.2.1 hb.1.2.2.2))
    {P Q : Graph V E} (hcross : T.IsCross P Q) :
    3 ≤ ((V(P) ∪ V(Q)) ∩ V(L.path (Fin.last k))).ncard := by
  have hk₃ : 3 ≤ k := by omega
  obtain ⟨hpath, hright, hleft⟩ := L.flip_outside hk₃
  have hchoose : v = L.flip.left 0 ∨ L.flip.ExposedAt v :=
    hchoice.imp (fun h => h.trans L.flip_crossing.2.1.symm) (L.exposure_on_flip hk₃)
  have hb' : IsBump (S.deleteBarVertex v) (L.flip.path 1) (L.flip.left 1) (L.flip.right 1) := by
    rw [hpath, hright, hleft]
    exact ⟨Society.IsOmegaPathWithEnds.symm _ hb.1, hb.2.trans (pair_comm _ _).subset⟩
  have hflipOrd (i : Fin (k + 1)) (hi : i ≠ 0) (hi₁ : i ≠ 1) :
      Disjoint V(T.G) V(L.flip.path i) := by
    have hm₀ : Leap.mirror (0 : Fin (k + 1)) = 0 := by simp [Leap.mirror]
    have hm₁ : Leap.mirror (1 : Fin (k + 1)) = Fin.last k := by
      apply Fin.ext
      change (-(1 : Fin (k + 1))).val = k
      rw [Fin.val_neg, ite_eq_right (Leap.first_and_last_ordinary hk₃).1.ne',
        Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      omega
    exact hTo _ (hm₀ ▸ Leap.mirror_injective.ne hi) (hm₁ ▸ Leap.mirror_injective.ne hi₁)
  have hRim' : T.Ω.IsOrbitList ((pathWalkTS hb'.1.1.symm).support ++
      (S.deleteBarVertex v).Ω.intervalList hb'.1.2.2.2 hb'.1.2.2.1) := by
    convert hRim using 2
    · congr 2
      apply proof_irrel_heq
    · congr 1
  rw [← hpath]
  exact L.flip.three_outer_bump_contacts_after_chosen_deletion hk hno hchoose
    (L.no_jump_after_deleting_flip hjump) hb' hT hTbar hflipOrd hRim' hcross

/-- The part of the left crossing tail or the selected exterior
attachment up to its first contact with one path of the cross. -/
structure Leap.IsExteriorCrossArm {k : ℕ} (L : Leap S k) (P Q T A : Graph V E) (v x : V) : Prop where
  path : IsGraphPathWithEnds S.G A v x
  contact : V(A) ∩ V(P) ⊆ {x}
  meets_tail : V(A) ∩ V(T) ⊆ {v}
  clean : V(A) ∩ S.Ω.bar ⊆ {v, x}
  other_cross : Disjoint V(A) V(Q)
  ordinary : ∀ i : Fin (k + 1), i ≠ 0 → i ≠ 1 → Disjoint V(A) V(L.path i)

private def leapMiddlePosition {k : ℕ} (i : Fin (2*k-1)) : Fin (2*(k+1)) :=
  ⟨i.val+2, by have := i.isLt; omega⟩

private theorem leap_feet_order {k : ℕ} (hk : 3 ≤ k) (F : Fin (2*(k+1)) → V) :
    List.ofFn F = [F (leapLeft 0), F (leapLeft 1)] ++
      List.ofFn (fun i => F (leapMiddlePosition i)) ++ [F (leapRight 1)] := by
  obtain ⟨h₁,_⟩ := Leap.first_and_last_ordinary hk
  have one : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  apply List.ext_getElem (by simp; omega)
  intro n hn hnm
  rw [List.getElem_ofFn]
  by_cases hlo : n < 2
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlo]
    interval_cases n
    · rfl
    · congr 1
      exact Fin.ext (by simpa [Leap.left_val] using one.symm)
  · by_cases hmid : n < 2 + (2*k-1)
    · rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons,
          List.length_nil, List.length_ofFn]; omega),
        List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      congr 1
      apply Fin.ext
      simp only [leapMiddlePosition, List.length_cons, List.length_nil]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      have hval : n - ([F (leapLeft 0), F (leapLeft 1)] ++ List.ofFn (fun i => F (leapMiddlePosition i))).length = 0 := by
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn] at *
        omega
      simp only [hval, List.getElem_cons_zero]
      congr 1
      apply Fin.ext
      rw [Leap.right_val h₁.ne']
      change n = 2*(k+1) - (1 : Fin (k+1)).val
      simp only [List.length_ofFn, one] at *
      omega

private theorem Leap.replacing_exterior_pair {k : ℕ} (L : Leap S k) (hk : 3 ≤ k)
    {C Q : Graph V E} {a b c d : V}
    (hC : IsBump S C c (L.right 0)) (hQ : IsBump S Q d b) (hCQ : Disjoint V(C) V(Q))
    (hCord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(C) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(L.path i))
    (horder : ∀ {W : List V}, S.Ω.IsClockwiseSeq (L.right 1 :: L.left 1 :: W) →
      S.Ω.IsClockwiseSeq ([a,b,c,d] ++ W) ∨ S.Ω.IsClockwiseSeq ([b,c,d,a] ++ W)) :
    ∃ M : Leap S k, M.path 0 = C ∧ M.path 1 = Q ∧
      (∀ i, i ≠ 0 → i ≠ 1 → M.path i = L.path i) ∧
      a ∈ M.middleBoundary 1 (Fin.last k) := by
  obtain ⟨h₁,h₁k⟩ := Leap.first_and_last_ordinary hk
  have one : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  let W := List.ofFn (fun i => L.feet (leapMiddlePosition i))
  have hold : S.Ω.IsClockwiseSeq ([L.left 0,L.left 1] ++ W ++ [L.right 1]) :=
    leap_feet_order hk L.feet ▸ L.clockwise
  have hW : S.Ω.IsClockwiseSeq (L.right 1 :: L.left 1 :: W) := by
    have hu : S.Ω.IsClockwiseSeq ((L.left 1 :: W) ++ [L.right 1]) := by
      exact hold.sublist (List.Sublist.cons _ (List.Sublist.refl _))
    exact hu.append_comm
  have hlast₀ := (h₁.trans h₁k).ne'
  have hlast₁ := h₁k.ne'
  have hfeet : [L.left (Fin.last k),L.right (Fin.last k)].Sublist W := by
    let f (j : Fin 2) : Fin (2*k - 1) :=
      ⟨if j = 0 then k - 2 else k, by have := j.isLt; split <;> omega⟩
    have hm : StrictMono f := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first | exact (lt_irrefl _ hij).elim | exact (by change k - 2 < k; omega) | contradiction
    have hWlen : W.length = 2*k - 1 := List.length_ofFn
    let g : Fin [L.left (Fin.last k),L.right (Fin.last k)].length ↪o Fin W.length :=
      (OrderEmbedding.ofStrictMono f hm).trans (Fin.castOrderIso hWlen.symm).toOrderEmbedding
    refine List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr ⟨g, ?_⟩
    intro i
    fin_cases i
    · change L.left (Fin.last k) = W.get (g 0)
      simp only [W, List.get_ofFn]
      apply congrArg L.feet
      apply Fin.ext
      change k = (k - 2) + 2
      omega
    · change L.right (Fin.last k) = W.get (g 1)
      simp only [W, List.get_ofFn]
      apply congrArg L.feet
      apply Fin.ext
      rw [Leap.right_val hlast₀]
      change 2 * (k + 1) - k = k + 2
      omega
  have order_middle : S.Ω.IsClockwiseSeq ([c,d] ++ W ++ [b]) ∧
      a ∈ S.Ω.interval d (L.left (Fin.last k)) ∪ S.Ω.interval (L.right (Fin.last k)) b := by
    have hNew (h : S.Ω.IsClockwiseSeq ([b] ++ ([c,d] ++ W))) :
        S.Ω.IsClockwiseSeq ([c,d] ++ W ++ [b]) := h.append_comm
    rcases horder hW with hAll | hAll
    · have h := hAll.sublist (List.Sublist.cons a (List.Sublist.refl ([b] ++ [c,d] ++ W)))
      have ho := hAll.sublist ((List.Sublist.refl [a,b,c,d]).append hfeet)
      exact ⟨hNew h, Or.inr (S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt ho
        (i₁ := 0) (i₂ := 1) (i₃ := 5) (by decide) (by decide) (by simp)))⟩
    · have hsub : List.Sublist [b,c,d] [b,c,d,a] := (List.prefix_append _ [a]).sublist
      have h := hAll.sublist (hsub.append (List.Sublist.refl W))
      have ho := hAll.sublist ((List.Sublist.refl [b,c,d,a]).append hfeet)
      exact ⟨hNew h, Or.inl (S.Ω.mem_interval_of_lt ho
        (i₁ := 2) (i₂ := 3) (i₃ := 4) (by decide) (by decide) (by simp))⟩
  let t (p : Fin (2*(k+1))) : V :=
    if p.val = 0 then c else if p.val = 1 then d else if p.val = 2*(k+1)-1 then b else L.feet p
  let P (i : Fin (k+1)) : Graph V E := if i = 0 then C else if i = 1 then Q else L.path i
  have tL₀ : t (leapLeft 0) = c := by simp only [t, Leap.left_val, Fin.val_zero, ite_true]
  have tL₁ : t (leapLeft 1) = d := by simp only [t, Leap.left_val, one, one_ne_zero, ite_false, ite_true]
  have tR₁ : t (leapRight 1) = b := by
    dsimp only [t]
    rw [Leap.right_val h₁.ne', one]
    split <;> try omega
    split <;> try omega
    simp
  have tR₀ : t (leapRight 0) = L.right 0 := by
    dsimp only [t]
    rw [Leap.right_zero]
    repeat first | split | omega | rfl
  have tL (i : Fin (k+1)) (hi : i ≠ 0) (hii : i ≠ 1) : t (leapLeft i) = L.left i := by
    have hp := Fin.val_ne_of_ne hi
    have hq := Fin.val_ne_of_ne hii
    have hz := i.isLt
    dsimp only [t]
    rw [Leap.left_val]
    simp only [Fin.val_zero, one] at hp hq
    repeat first | split | omega | rfl
  have tR (i : Fin (k+1)) (hi : i ≠ 0) (hii : i ≠ 1) : t (leapRight i) = L.right i := by
    have hp := Fin.val_ne_of_ne hi
    have hq := Fin.val_ne_of_ne hii
    have hz := i.isLt
    dsimp only [t]
    rw [Leap.right_val hi]
    simp only [Fin.val_zero, one] at hp hq
    repeat first | split | omega | rfl
  have tmid : List.ofFn (fun i => t (leapMiddlePosition i)) = W := by
    apply congrArg List.ofFn
    funext i
    have hh := i.isLt
    simp only [t, leapMiddlePosition]
    repeat first | split | omega | rfl
  let M : Leap S k :=
    { feet := t
      path := P
      clockwise := by rw [leap_feet_order hk t, tL₀, tL₁, tR₁, tmid]; exact order_middle.1
      bump := by
        intro i
        by_cases hi : i = 0
        · subst i; simpa only [P, ite_eq_left rfl, tL₀, tR₀] using hC
        by_cases hj : i = 1
        · subst i; simpa only [P, ite_eq_right h₁.ne', ite_true, tL₁, tR₁] using hQ
        simpa only [P, ite_eq_right hi, ite_eq_right hj, tL i hi hj, tR i hi hj] using L.bump i
      disjoint := by
        intro i j hij
        by_cases hi : i = 0
        · subst i
          by_cases hj : j = 1
          · subst j; simpa [P, h₁.ne'] using hCQ
          · simpa [P, hij.symm, hj] using hCord j hij.symm hj
        by_cases hj : j = 0
        · subst j
          by_cases hi' : i = 1
          · subst i; simpa [P, h₁.ne'] using hCQ.symm
          · simpa [P, hi, hi'] using (hCord i hi hi').symm
        by_cases hi' : i = 1
        · subst i; simpa [P, h₁.ne', hj, hij.symm] using hQord j hj hij.symm
        by_cases hj' : j = 1
        · subst j; simpa [P, h₁.ne', hi, hi'] using (hQord i hi hi').symm
        simpa [P, hi, hj, hi', hj'] using L.disjoint hij }
  refine ⟨M, by simp [M, P], by simp [M, P, h₁.ne'], fun i hi hii => by simp [M, P, hi, hii], ?_⟩
  change a ∈ S.Ω.interval (t (leapLeft 1)) (t (leapLeft (Fin.last k))) ∪
    S.Ω.interval (t (leapRight (Fin.last k))) (t (leapRight 1))
  rw [tL₁,tL _ hlast₀ hlast₁,tR _ hlast₀ hlast₁,tR₁]
  exact order_middle.2

private theorem Leap.exposed_of_outer_replacement {k : ℕ} {L M : Leap S k}
    {C Q R : Graph V E} {x a : V} (hM₀ : M.path 0 = C) (hM₁ : M.path 1 = Q)
    (hMord : ∀ i, i ≠ 0 → i ≠ 1 → M.path i = L.path i)
    (ha : a ∈ M.middleBoundary 1 (Fin.last k))
    (hx : x ∈ V(C)) (hR : IsGraphPathWithEnds S.G R x a)
    (hR₀ : V(R) ∩ V(C) ⊆ {x}) (hRQ : Disjoint V(R) V(Q))
    (hRo : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(R) V(L.path i))
    (hRbar : V(R) ∩ S.Ω.bar ⊆ {x,a}) : M.ExposedAt x := by
  refine ⟨R, a, hM₀.symm ▸ hx, hR, disjoint_left.mpr ?_, Or.inl ha⟩
  rintro w hw (h | h)
  · exact hw.2 (hRbar ⟨hw.1, h⟩)
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  by_cases h₀ : i = 0
  · subst i
    exact hw.2 (Or.inl (hR₀ ⟨hw.1, hM₀ ▸ hi⟩))
  by_cases h₁ : i = 1
  · subst i
    exact disjoint_left.mp hRQ hw.1 (hM₁ ▸ hi)
  exact disjoint_left.mp (hRo i h₀ h₁) hw.1 (hMord i h₀ h₁ ▸ hi)

/-- Two clean arms from the deleted vertex meeting the same path of
an exterior cross give two exposed vertices after replacing the
outside ordinary bump by the other path of the cross. -/
theorem Leap.two_exposures_after_same_exterior_cross_arm {k : ℕ} (L : Leap S k) (hk : 3 ≤ k)
    {P Q T A H : Graph V E} {a b c d v p q : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hT : IsGraphPathWithEnds (L.path 0) T (L.right 0) v)
    (hTbar : V(T) ∩ S.Ω.bar ⊆ {L.right 0})
    (hTP : Disjoint V(T) V(P)) (hTQ : Disjoint V(T) V(Q))
    (hA : L.IsExteriorCrossArm P Q T A v p) (hH : L.IsExteriorCrossArm P Q T H v q)
    (hArms : V(A) ∩ V(H) ⊆ {v}) (hp : p ∈ V(P)) (hq : q ∈ V(P))
    (hPord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(L.path i))
    (horder : ∀ {W : List V}, S.Ω.IsClockwiseSeq (L.right 1 :: L.left 1 :: W) →
      S.Ω.IsClockwiseSeq ([a,b,c,d] ++ W) ∨ S.Ω.IsClockwiseSeq ([b,c,d,a] ++ W)) :
    ∃ (M : Leap S k) (x : V), v ≠ x ∧ M.ExposedAt v ∧ M.ExposedAt x := by
  have hne : p ≠ q := by
    intro e
    have ep : p = v := hArms ⟨hA.path.right_mem, e.symm ▸ hH.path.right_mem⟩
    exact disjoint_left.mp hTP hT.right_mem (ep ▸ hp)
  have lift {U B X M Y : Graph V E} {t u : V}
      (hU : L.IsExteriorCrossArm P Q T U v t) (hB : L.IsExteriorCrossArm P Q T B v u)
      (hUB : V(U) ∩ V(B) ⊆ {v})
      (hX : IsGraphPathWithEnds P X t c) (hM : IsGraphPathWithEnds P M t u)
      (hY : IsGraphPathWithEnds P Y u a) (hXY : Disjoint V(X) V(Y))
      (hMX : V(M) ∩ V(X) ⊆ {t}) :
      ∃ (N : Leap S k) (x : V), v ≠ x ∧ N.ExposedAt v ∧ N.ExposedAt x := by
    have hXbar : V(X) ∩ S.Ω.bar ⊆ {c} := by
      rintro z ⟨hz, hb⟩
      rcases hP.2 ⟨hX.le.vertexSet_mono hz, hb⟩ with rfl | e
      · exact (disjoint_left.mp hXY hz hY.right_mem).elim
      · exact e
    have hYbar : V(Y) ∩ S.Ω.bar ⊆ {a} := by
      rintro z ⟨hz, hb⟩
      rcases hP.2 ⟨hY.le.vertexSet_mono hz, hb⟩ with e | rfl
      · exact e
      · exact (disjoint_left.mp hXY hX.right_mem hz).elim
    have hTU : V(T) ∩ V(U) = {v} := subset_antisymm
      (fun _ h => hU.meets_tail ⟨h.2,h.1⟩)
      (singleton_subset_iff.mpr ⟨hT.right_mem,hU.path.left_mem⟩)
    have hR := (hT.mono (L.bump 0).1.1.le).subgraphUnion hU.path hTU
    have hRX : V(subgraphUnion S.G T U) ∩ V(X) = {t} := subset_antisymm (by
      rintro z ⟨hz | hz, hzx⟩
      · exact (disjoint_left.mp hTP hz (hX.le.vertexSet_mono hzx)).elim
      · exact hU.contact ⟨hz, hX.le.vertexSet_mono hzx⟩)
      (singleton_subset_iff.mpr ⟨hR.right_mem, hX.left_mem⟩)
    let C := subgraphUnion S.G (subgraphUnion S.G T U) X
    have hC := hR.subgraphUnion (hX.mono hP.1.1.le) hRX
    have hCV : V(C) = (V(T) ∪ V(U)) ∪ V(X) := rfl
    have hcb : IsBump S C c (L.right 0) := by
      refine ⟨⟨hC.symm, fun e => disjoint_left.mp hTP hT.left_mem (e ▸ hP.1.1.right_mem),
        hP.1.2.2.2, (L.bump 0).1.2.2.2⟩, ?_⟩
      rintro z ⟨hz,hbar⟩
      rw [hCV] at hz
      rcases hz with (hz | hz) | hz
      · exact Or.inr (hTbar ⟨hz,hbar⟩)
      · rcases hU.clean ⟨hz,hbar⟩ with rfl | rfl
        · exact Or.inr (hTbar ⟨hT.right_mem,hbar⟩)
        · exact Or.inl (hXbar ⟨hX.left_mem,hbar⟩)
      · exact Or.inl (hXbar ⟨hz,hbar⟩)
    have hCQ : Disjoint V(C) V(Q) := hCV ▸
      (hTQ.union_left hU.other_cross).union_left (hPQ.mono_left hX.le.vertexSet_mono)
    have hCord (i : Fin (k + 1)) (hi : i ≠ 0) (hi₁ : i ≠ 1) : Disjoint V(C) V(L.path i) :=
      hCV ▸ (((L.disjoint hi.symm).mono_left hT.le.vertexSet_mono).union_left (hU.ordinary i hi hi₁)).union_left
        ((hPord i hi hi₁).mono_left hX.le.vertexSet_mono)
    have hQ' : IsBump S Q d b :=
      ⟨Society.IsOmegaPathWithEnds.symm S hQ.1, hQ.2.trans (pair_comm _ _).subset⟩
    obtain ⟨N,hN₀,hN₁,hNord,ha⟩ := L.replacing_exterior_pair hk hcb hQ' hCQ hCord hQord horder
    have t_mem : t ∈ V(C) := hCV.symm ▸ Or.inr hX.left_mem
    have v_mem : v ∈ V(C) := hCV.symm ▸ Or.inl (Or.inl hT.right_mem)
    have ht₀ : v ≠ t := by
      intro e
      exact disjoint_left.mp hTP hT.right_mem (e.symm ▸ hX.le.vertexSet_mono hX.left_mem)
    obtain ⟨E, hE, hEV⟩ := Society.exists_path_subset_union_of_paths (hM.mono hP.1.1.le) (hY.mono hP.1.1.le)
    have hEP : V(E) ⊆ V(P) := hEV.trans (union_subset hM.le.vertexSet_mono hY.le.vertexSet_mono)
    have hEC : V(E) ∩ V(C) ⊆ {t} := by
      rintro z ⟨hzE,hzC⟩
      rw [hCV] at hzC
      rcases hzC with (hzT | hzU) | hzX
      · exact (disjoint_left.mp hTP hzT (hEP hzE)).elim
      · exact hU.contact ⟨hzU, hEP hzE⟩
      · exact (hEV hzE).elim (fun hm => hMX ⟨hm,hzX⟩) (fun hy => (disjoint_left.mp hXY hzX hy).elim)
    have hEbar : V(E) ∩ S.Ω.bar ⊆ {t,a} := by
      rintro z ⟨hz, hb⟩
      rcases hP.2 ⟨hEP hz,hb⟩ with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (hEC ⟨hz,hCV.symm ▸ Or.inr hX.right_mem⟩)
    have t_exp : N.ExposedAt t := Leap.exposed_of_outer_replacement hN₀ hN₁ hNord ha t_mem hE
      hEC (hPQ.mono_left hEP) (fun i hi hi₁ => (hPord i hi hi₁).mono_left hEP) hEbar
    obtain ⟨F,hF,hFV⟩ := Society.exists_path_subset_union_of_paths hB.path (hY.mono hP.1.1.le)
    have hFC : V(F) ∩ V(C) ⊆ {v} := by
      rintro z ⟨hzF,hzC⟩
      rw [hCV] at hzC
      rcases hFV hzF with hzB | hzY
      · rcases hzC with (hzT | hzU) | hzX
        · exact hB.meets_tail ⟨hzB,hzT⟩
        · exact hUB ⟨hzU,hzB⟩
        · have e : z = u := hB.contact ⟨hzB,hX.le.vertexSet_mono hzX⟩
          exact (disjoint_left.mp hXY hzX (e.symm ▸ hY.left_mem)).elim
      · rcases hzC with (hzT | hzU) | hzX
        · exact (disjoint_left.mp hTP hzT (hY.le.vertexSet_mono hzY)).elim
        · have e : z = t := hU.contact ⟨hzU,hY.le.vertexSet_mono hzY⟩
          exact (disjoint_left.mp hXY (e.symm ▸ hX.left_mem) hzY).elim
        · exact (disjoint_left.mp hXY hzX hzY).elim
    have hFbar : V(F) ∩ S.Ω.bar ⊆ {v,a} := by
      rintro z ⟨hz,hb⟩
      rcases hFV hz with hzB | hzY
      · rcases hB.clean ⟨hzB,hb⟩ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (hYbar ⟨hY.left_mem,hb⟩)
      · exact Or.inr (hYbar ⟨hzY,hb⟩)
    have hFQ := (hB.other_cross.union_left (hPQ.mono_left hY.le.vertexSet_mono)).mono_left hFV
    have hFord (i : Fin (k + 1)) (hi : i ≠ 0) (hi₁ : i ≠ 1) :=
      ((hB.ordinary i hi hi₁).union_left ((hPord i hi hi₁).mono_left hY.le.vertexSet_mono)).mono_left hFV
    exact ⟨N,t,ht₀,Leap.exposed_of_outer_replacement hN₀ hN₁ hNord ha v_mem hF hFC hFQ hFord hFbar,t_exp⟩
  obtain ⟨X,Y,M,s,t,hst,hX,hY,hM,hd,hMX,hMY⟩ := path_sections_at_distinct_vertices hP.1.1 hp hq hne
  rcases hst with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact lift hH hA (inter_comm _ _ ▸ hArms) hY hM.symm hX hd.symm hMY
  · exact lift hA hH hArms hX hM hY hd hMX

/-- The middle of a clockwise list with fixed outer vertices is a
sublist of the open interval between them. -/
theorem sublist_intervalList_of_clockwise {Ω : CyclicPerm V} {p q : V} {J : List V}
    (hp : p ∈ Ω.bar) (hq : q ∈ Ω.bar) (hpq : p ≠ q)
    (hJ : Ω.IsClockwiseSeq (p :: (J ++ [q]))) :
    J.Sublist (Ω.intervalList hp hq) := by
  classical
  let I := Ω.intervalList hp hq
  have hI : Ω.IsClockwiseSeq (p :: (I ++ [q])) := by
    have hpq' := hJ.sublist ((List.Sublist.refl [p]).append (List.suffix_append J [q]).sublist)
    simpa only [List.append_nil, List.nil_append, List.singleton_append, List.cons_append, List.append_assoc, I] using
      clockwise_refine_interval Ω hp hq hpq'
  have order {K : List V} (hK : Ω.IsClockwiseSeq (p :: (K ++ [q])))
      {i j : Fin K.length} (h : i < j) : K.get i ∈ Ω.interval p (K.get j) := by
    have hj : j.val + 1 < (p :: (K ++ [q])).length := by simp
    have hi : 0 < i.val + 1 := by omega
    have hij : i.val + 1 < j.val + 1 := by omega
    have hx := Ω.mem_interval_of_lt hK (i₁ := 0) hi hij hj
    simpa only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_append_left i.isLt,
      List.getElem_append_left j.isLt, List.get_eq_getElem] using hx
  have find (i : Fin J.length) : ∃ j : Fin I.length, I.get j = J.get i := by
    have hi : 0 < i.val + 1 := by omega
    have hq' : J.length + 1 < (p :: (J ++ [q])).length := by simp
    have hit := Ω.mem_interval_of_lt hJ (i₁ := 0) hi (by omega : i.val + 1 < J.length + 1) hq'
    have hm : J.get i ∈ Ω.interval p q := by
      simpa only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_append_left i.isLt,
        List.getElem_append_right (Nat.le_refl J.length), Nat.sub_self,
        List.getElem_cons_zero, List.get_eq_getElem] using hit
    exact List.mem_iff_get.mp ((Ω.mem_intervalList_iff hp hq hpq _).mpr hm)
  choose f hf using find
  have hmono : StrictMono f := by
    intro i j hij
    have h := order hJ hij
    rcases lt_trichotomy (f i) (f j) with hh | hh | hh
    · exact hh
    · exact (h.1.2 (Or.inr ((hf i).symm.trans ((congrArg I.get hh).trans (hf j))))).elim
    · have hi := Ω.mem_interval_rotate_left (order hI hh)
      rw [hf i, hf j] at hi
      exact (disjoint_left.mp (Ω.disjoint_interval_swap _ _) h hi).elim
  exact List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
    ⟨OrderEmbedding.ofStrictMono f hmono, fun i => (hf i).symm⟩

private theorem Leap.closed_exterior_sublist_widened {k : ℕ} (L : Leap S k) (hk : 3 ≤ k) :
    ([L.right 1] ++ S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 ++ [L.left 1]).Sublist
      (S.Ω.intervalList (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1) := by
  obtain ⟨h₁,_⟩ := Leap.first_and_last_ordinary hk
  have h₂ : (1 : Fin (k+1)) < 2 := by
    change 1 % (k+1) < 2 % (k+1)
    rw [Nat.mod_eq_of_lt (show 1 < k+1 by omega), Nat.mod_eq_of_lt (show 2 < k+1 by omega)]
    decide
  have h := L.ordinary_nested_feet h₁.ne' h₂
  change S.Ω.IsClockwiseSeq ([L.left 1,L.left 2] ++ [L.right 2,L.right 1]) at h
  have h' : S.Ω.IsClockwiseSeq ([L.right 2] ++ [L.right 1,L.left 1] ++ [L.left 2]) :=
    h.append_comm
  have h'' := clockwise_refine_interval_between S.Ω (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 h'
  exact sublist_intervalList_of_clockwise (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1
    (L.bump 2).1.2.1.symm (by
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] using h'')

theorem Leap.exterior_attachment_to_boundary {k : ℕ} (L : Leap S k) (hk : 3 ≤ k)
    {v : V} (hv : v ∈ V(L.path 0)) (hv₀ : v ≠ L.left 0) (hcontact : L.OuterContactAt v) :
    ∃ H z, IsGraphPathWithEnds S.G H v z ∧
      V(H) ∩ V(L.path 0) ⊆ {v} ∧ V(H) ∩ S.Ω.bar ⊆ {v,z} ∧
      z ∉ V(L.path 0) ∧ (z ∈ ({L.left 1,L.right 1} : Set V) ∨
        z ∈ S.Ω.interval (L.right 1) (L.left 1)) ∧
      (∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(H) V(L.path i)) := by
  obtain ⟨h₁, _⟩ := Leap.first_and_last_ordinary hk
  obtain ⟨R, y, hR, hRi, hy₀, hy⟩ := hcontact.resolve_left hv₀
  obtain ⟨T, z, hT, hTs, hz⟩ := L.extremal_stub hy
  have hT₀ : Disjoint V(T) V(L.path 0) := by
    refine disjoint_left.mpr fun x hx hx₀ => ?_
    exact (hTs hx).elim (disjoint_left.mp (L.disjoint h₁.ne') · hx₀) (fun e => hy₀ (e ▸ hx₀))
  have hR₀ : V(R) ∩ V(L.path 0) ⊆ {v} := by
    rintro x ⟨hx, hx₀⟩
    exact (L.frame_path_contacts hRi ⟨hx, L.crossing_mem_frame hx₀⟩).elim id (fun e => (hy₀ (e ▸ hx₀)).elim)
  obtain ⟨H, hH, hHs⟩ := Society.exists_path_subset_union_of_paths hR hT.path
  refine ⟨H, z, hH, ?_, ?_, disjoint_left.mp hT₀ hT.path.right_mem, hz, ?_⟩
  · rintro x ⟨hx, hx₀⟩
    exact (hHs hx).elim (fun h => hR₀ ⟨h, hx₀⟩) (fun h => (disjoint_left.mp hT₀ h hx₀).elim)
  · rintro x ⟨hx, hxbar⟩
    rcases hHs hx with hx | hx
    · rcases L.frame_path_contacts hRi ⟨hx, Or.inl hxbar⟩ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (hT.clean ⟨hT.path.left_mem,hxbar⟩)
    · exact Or.inr (hT.clean ⟨hx,hxbar⟩)
  · intro i hi hi₁
    have h₁i : (1 : Fin (k+1)) < i := by
      have hval : (1 : Fin (k+1)).val = 1 := by
        change 1 % (k + 1) = 1
        exact Nat.mod_eq_of_lt (by omega)
      have h0 := Fin.val_ne_of_ne hi
      have h1 := Fin.val_ne_of_ne hi₁
      simp only [Fin.val_zero, hval] at h0 h1
      change (1 : Fin (k+1)).val < i.val
      rw [hval]
      omega
    have hyi : y ∉ V(L.path i) := by
      rcases hy with hy | hy
      · exact disjoint_left.mp (L.disjoint hi₁.symm) hy
      · intro h
        have ord := L.ordinary_nested_feet h₁.ne' h₁i
        have hm : y ∈ S.Ω.interval (L.left 1) (L.right 1) := by
          rcases (L.bump i).2 ⟨h, hy.1.1⟩ with rfl | rfl
          · exact S.Ω.mem_interval_of_lt ord (i₁ := 0) (i₂ := 1) (i₃ := 3)
              (by decide) (by decide) (by simp)
          · exact S.Ω.mem_interval_of_lt ord (i₁ := 0) (i₂ := 2) (i₃ := 3)
              (by decide) (by decide) (by simp)
        exact disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hy hm
    have hRi' := L.disjoint_from_frame_away_from_ends hRi
      (fun _ hx => Or.inr (mem_iUnion.mpr ⟨i, hx⟩)) (disjoint_left.mp (L.disjoint hi.symm) hv) hyi
    have hTi := (((L.disjoint hi₁.symm).union_left (disjoint_singleton_left.mpr hyi))).mono_left hTs
    exact (hRi'.union_left hTi).mono_left hHs

private theorem Leap.widen_exterior {k : ℕ} (L : Leap S (k + 1)) (hk : 3 ≤ k)
    {C : Graph V E} {z : V}
    (hC : IsBump S C z (L.right 0))
    (hz : z ∈ S.Ω.interval (L.right 2) (L.left 2))
    (hCord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(C) V(L.path i)) :
    ∃ M : Leap S k, M.path 0 = C ∧
      M.left 1 = L.left 2 ∧ M.right 1 = L.right 2 ∧
      ∀ i : Fin (k + 1), i ≠ 0 → M.path i = L.path i.succ := by
  obtain ⟨h₁,_⟩ := Leap.first_and_last_ordinary hk
  obtain ⟨h₁',_⟩ := Leap.first_and_last_ordinary (show 3 ≤ k + 1 by omega)
  have one : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have one' : (1 : Fin ((k+1)+1)).val = 1 := by
    change 1 % ((k + 1) + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have two' : (2 : Fin ((k+1)+1)).val = 2 := by
    change 2 % ((k + 1) + 1) = 2
    exact Nat.mod_eq_of_lt (by omega)
  let f := (1 : Fin (k + 1 + 1)).succAbove
  obtain ⟨N,hN⟩ := L.restrict f (Fin.strictMono_succAbove _) (Fin.succAbove_ne_zero_zero h₁'.ne')
  have fsucc (i : Fin (k + 1)) (hi : i ≠ 0) : f i = i.succ := by
    apply Fin.succAbove_of_le_castSucc
    change (1 : Fin (k + 1 + 1)).val ≤ i.val
    rw [one']
    exact Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
  have fsucc₁ : f 1 = 2 := (fsucc 1 h₁.ne').trans (Fin.ext (by simp only [Fin.val_succ,one,two']))
  have hleft : N.left 1 = L.left 2 := (hN 1).2.1.trans (congrArg L.left fsucc₁)
  have hright : N.right 1 = L.right 2 := (hN 1).2.2.trans (congrArg L.right fsucc₁)
  have hr₀ : N.right 0 = L.right 0 :=
    (hN 0).2.2.trans (congrArg L.right (Fin.succAbove_ne_zero_zero h₁'.ne'))
  let W := List.ofFn (fun i => N.feet (leapMiddlePosition i))
  have hword : S.Ω.IsClockwiseSeq ([N.left 0,N.left 1] ++ W ++ [N.right 1]) :=
    leap_feet_order hk N.feet ▸ N.clockwise
  have hOrd : S.Ω.IsClockwiseSeq (N.right 1 :: N.left 1 :: W) := by
    have he : S.Ω.IsClockwiseSeq ((N.left 1 :: W) ++ [N.right 1]) :=
      hword.sublist (List.Sublist.cons _ (List.Sublist.refl _))
    exact he.append_comm
  have hzN : z ∈ S.Ω.interval (N.right 1) (N.left 1) := by simpa only [hleft,hright] using hz
  have hcut : S.Ω.IsClockwiseSeq ([z,N.left 1] ++ W ++ [N.right 1]) :=
    (clockwise_insert_in_gap S.Ω hOrd hzN).append_comm (L₁ := [N.right 1])
  let t (i : Fin (2*(k+1))) : V := if i.val = 0 then z else N.feet i
  let P (i : Fin (k+1)) : Graph V E := if i = 0 then C else N.path i
  have t_old {i : Fin (2*(k+1))} (h : i.val ≠ 0) : t i = N.feet i := by
    simp only [t, ite_eq_right h]
  have t₀ : t (leapLeft 0) = z := by simp only [t, Leap.left_val, Fin.val_zero, ite_true]
  have tl (i : Fin (k+1)) (hi : i ≠ 0) : t (leapLeft i) = N.left i :=
    t_old (Fin.val_ne_of_ne hi)
  have tr (i : Fin (k+1)) : t (leapRight i) = N.right i := by
    apply t_old
    have h := i.isLt
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Leap.right_zero]
      omega
    · rw [Leap.right_val hi]
      omega
  have tm : List.ofFn (fun i => t (leapMiddlePosition i)) = W := by
    exact congrArg List.ofFn (funext fun i => t_old (by change i.val + 2 ≠ 0; omega))
  have hcN : IsBump S C z (N.right 0) := hr₀.symm ▸ hC
  have hD (i : Fin (k+1)) (hi : i ≠ 0) : Disjoint V(C) V(N.path i) := by
    rw [(hN i).1, fsucc i hi]
    exact hCord _ (Fin.succ_ne_zero _) (fun e => hi (Fin.succ_injective _ (e.trans
      (Fin.ext (by simp only [Fin.val_succ,Fin.val_zero,one'])))))
  let M : Leap S k :=
    { feet := t
      path := P
      clockwise := by rwa [leap_feet_order hk t,t₀,tl 1 h₁.ne',tm,tr 1]
      bump := by
        intro i
        by_cases hi : i = 0
        · subst i; simpa only [P, ite_true, t₀, tr] using hcN
        · simpa only [P, ite_eq_right hi, tl i hi, tr] using N.bump i
      disjoint := by
        intro i j hij
        by_cases hi : i = 0
        · subst i; simpa [P,hij.symm] using hD j hij.symm
        by_cases hj : j = 0
        · subst j; simpa [P,hi] using (hD i hi).symm
        simpa [P,hi,hj] using N.disjoint hij }
  exact ⟨M, by simp [M,P], (tl 1 h₁.ne').trans hleft, (tr 1).trans hright,
    fun i hi => (ite_eq_right hi).trans ((hN i).1.trans (congrArg L.path (fsucc i hi)))⟩

/-- The side of the crossing bump towards the inside foot cannot
meet a coterminal exterior cross after the chosen vertex is deleted. -/
theorem Leap.inside_tail_disjoint_of_outer_cross_of_access {k : ℕ} (L : Leap S k)
    (hk : 3 ≤ k) {v : V} (hjump : L.NoJumpAfterDeleting v)
    {P Q T : Graph V E} {b c : V}
    (hT : IsGraphPathWithEnds (L.path 0) T (L.right 0) v)
    (hc : c ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hb : b ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hPa : L.HasOuterAccess P v c) (hQa : L.HasOuterAccess Q v b) :
    Disjoint V(T) V(P) ∧ Disjoint V(T) V(Q) := by
  obtain ⟨h₁, _⟩ := Leap.first_and_last_ordinary hk
  have avoid {B : Graph V E} {x : V} (hBa : L.HasOuterAccess B v x)
      (hx : x ∈ S.Ω.interval (L.right 1) (L.left 1)) :
      Disjoint V(T) V(B) := by
    refine disjoint_left.mpr fun w hwT hwB => ?_
    have hw₁ := disjoint_left.mp (L.disjoint h₁.ne) (hT.le.vertexSet_mono hwT)
    obtain ⟨R, hvR, hR, hR₁⟩ := hBa w hwB hw₁
    obtain ⟨N, hN, hvN, hN₁⟩ :=
      L.path_from_crossing_foot_avoiding_deleted_vertex hT hwT hR hvR h₁.ne' hR₁
    exact hjump 1 h₁.ne' N x _ hN.symm hvN hN₁ hx (L.crossing_feet_on_sides h₁.ne').2
  exact ⟨avoid hPa hc,avoid hQa hb⟩

theorem Leap.inside_tail_disjoint_of_outer_coterminal_cross {k : ℕ} (L : Leap S k)
    (hk : 3 ≤ k) {v : V} (hjump : L.NoJumpAfterDeleting v)
    {P Q T : Graph V E} {a b c d : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d)
    (hT : IsGraphPathWithEnds (L.path 0) T (L.right 0) v)
    (hPco : IsCoterminalOn (L.path 1) P (L.left 1) (L.right 1) a c)
    (hQco : IsCoterminalOn (L.path 1) Q (L.left 1) (L.right 1) b d)
    (hvPQ : v ∉ V(P) ∪ V(Q))
    (hord : List.Sublist [a,b,c,d] ([L.right 1] ++
      S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 ++ [L.left 1])) :
    Disjoint V(T) V(P) ∧ Disjoint V(T) V(Q) := by
  obtain ⟨hb, hc⟩ := middle_feet_of_closed_interval_sublist S.Ω
    (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 (L.bump 1).1.2.1.symm hord
  exact L.inside_tail_disjoint_of_outer_cross_of_access hk hjump hT hc hb
    (L.outer_access_of_coterminal hP.1.1.symm (fun h => hvPQ (Or.inl h)) hc (coterminal_swap hPco))
    (L.outer_access_of_coterminal hQ.1.1 (fun h => hvPQ (Or.inr h)) hb hQco)

private theorem Leap.exterior_attachment_meets_outer_cross {k : ℕ} (L : Leap S (k + 1)) (hk : 3 ≤ k)
    (hno : ¬ HasSocietyObstruction S)
    {P Q H T : Graph V E} {a b c d v z : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hord : List.Sublist [a,b,c,d] ([L.right 1] ++
      S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 ++ [L.left 1]))
    (hPord : ∀ i : Fin (k + 1 + 1), i ≠ 0 → i ≠ 1 → Disjoint V(P) V(L.path i))
    (hQord : ∀ i : Fin (k + 1 + 1), i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(L.path i))
    (hT : IsGraphPathWithEnds (L.path 0) T (L.right 0) v)
    (hTbar : V(T) ∩ S.Ω.bar ⊆ {L.right 0})
    (hTP : Disjoint V(T) V(P)) (hTQ : Disjoint V(T) V(Q))
    (hH : IsGraphPathWithEnds S.G H v z)
    (hHbar : V(H) ∩ S.Ω.bar ⊆ {v,z})
    (hHord : ∀ i : Fin (k + 1 + 1), i ≠ 0 → i ≠ 1 → Disjoint V(H) V(L.path i))
    (hz₀ : z ∉ V(L.path 0))
    (hz : z ∈ ({L.left 1,L.right 1} : Set V) ∨ z ∈ S.Ω.interval (L.right 1) (L.left 1)) :
    (V(H) ∩ (V(P) ∪ V(Q))).Nonempty := by
  by_contra hne
  have hHavo := not_nonempty_iff_eq_empty.mp hne
  have hHD : Disjoint V(H) (V(P) ∪ V(Q)) := disjoint_iff_inter_eq_empty.mpr hHavo
  have hwide := L.closed_exterior_sublist_widened (by omega)
  have hIM : z ∈ [L.right 1] ++ S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 ++
      [L.left 1] := by
    rcases hz with (rfl | rfl) | hi
    · simp
    · simp
    · exact List.mem_append_left _ (List.mem_append_right _
        ((S.Ω.mem_intervalList_iff _ _ (L.bump 1).1.2.1.symm _).mpr hi))
  have hz' := (S.Ω.mem_intervalList_iff _ _ (L.bump 2).1.2.1.symm _).mp (hwide.subset hIM)
  obtain ⟨C,hC,hCV⟩ := Society.exists_path_subset_union_of_paths
    hH.symm (hT.symm.mono (L.bump 0).1.1.le)
  have hCb : IsBump S C z (L.right 0) := by
    refine ⟨⟨hC, fun e => hz₀ (e.symm ▸ (L.bump 0).1.1.right_mem), hz'.1.1,
      (L.bump 0).1.2.2.2⟩, ?_⟩
    rintro x ⟨hx,hb⟩
    rcases hCV hx with hx | hx
    · rcases hHbar ⟨hx,hb⟩ with rfl | rfl
      · exact Or.inr (hTbar ⟨hT.right_mem,hb⟩)
      · exact Or.inl rfl
    · exact Or.inr (hTbar ⟨hx,hb⟩)
  have hCord (i : Fin (k + 1 + 1)) (hi : i ≠ 0) (hi₁ : i ≠ 1) : Disjoint V(C) V(L.path i) :=
    ((hHord i hi hi₁).union_left ((L.disjoint hi.symm).mono_left hT.le.vertexSet_mono)).mono_left hCV
  obtain ⟨M,hm₀,hml,hmr,hmo⟩ := L.widen_exterior hk hCb hz' hCord
  have hMV : V(M.path 0) ⊆ V(H) ∪ V(T) := hm₀ ▸ hCV
  have keep {R : Graph V E} (hR : ∀ i : Fin (k + 1 + 1), i ≠ 0 → i ≠ 1 → Disjoint V(R) V(L.path i))
      (i : Fin (k + 1)) (hi : i ≠ 0) : Disjoint V(R) V(M.path i) := by
    rw [hmo i hi]
    have e₁ : (0 : Fin (k + 1)).succ = 1 := by
      apply Fin.ext
      change 1 = 1 % (k+1+1)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    exact hR i.succ (Fin.succ_ne_zero _) (fun e => hi (Fin.succ_injective _ (e.trans e₁.symm)))
  have hMP := (hHD.mono_right subset_union_left).symm.union_right hTP.symm
  have hMQ := (hHD.mono_right subset_union_right).symm.union_right hTQ.symm
  apply hno (M.obstruction_of_disjoint_exterior_cross hk hP hQ hPQ
    (hMP.mono_right hMV) (hMQ.mono_right hMV) (fun i hi _ => keep hPord i hi)
    (fun i hi _ => keep hQord i hi) ?_)
  have hbound := ((List.Sublist.refl [L.right 2]).append (hord.trans hwide)).append
    (List.Sublist.refl [L.left 2])
  have hret := ((List.suffix_append [L.right 2] [a,b,c,d]).sublist.trans
    (List.prefix_append _ [L.left 2]).sublist).trans hbound
  have same_interval {x y x' y' : V} (hx : x ∈ S.Ω.bar) (hy : y ∈ S.Ω.bar)
      (hx' : x' ∈ S.Ω.bar) (hy' : y' ∈ S.Ω.bar) (ex : x = x') (ey : y = y') :
      S.Ω.intervalList hx hy = S.Ω.intervalList hx' hy' := by
    subst x' y'
    rfl
  have he := same_interval (M.bump 1).1.2.2.2 (M.bump 1).1.2.2.1
    (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1 hmr hml
  have he' := congrArg₂ List.append (congrArg₂ List.append (congrArg (fun x => [x]) hmr) he)
    (congrArg (fun x => [x]) hml)
  exact Eq.mp (congrArg (fun I => [a,b,c,d].Sublist I) he'.symm) hret

private theorem Leap.first_exterior_cross_arm {k : ℕ} (L : Leap S k)
    {P Q T R : Graph V E} {v z : V}
    (hR : IsGraphPathWithEnds S.G R v z)
    (hRbar : V(R) ∩ S.Ω.bar ⊆ {v,z})
    (hRT : V(R) ∩ V(T) ⊆ {v})
    (hRord : ∀ i : Fin (k + 1), i ≠ 0 → i ≠ 1 → Disjoint V(R) V(L.path i))
    (hPQ : Disjoint V(P) V(Q))
    (hne : (V(R) ∩ (V(P) ∪ V(Q))).Nonempty) :
    ∃ A x, A ≤ R ∧ ((x ∈ V(P) ∧ L.IsExteriorCrossArm P Q T A v x) ∨
      (x ∈ V(Q) ∧ L.IsExteriorCrossArm Q P T A v x)) := by
  obtain ⟨x, ⟨_, hx⟩, A, hAR, hA, hi, hz⟩ := hR.exists_first_hit hne
  have hb : V(A) ∩ S.Ω.bar ⊆ {v,x} := by
    rintro y ⟨hy,hyb⟩
    rcases hRbar ⟨hAR.vertexSet_mono hy,hyb⟩ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (hz hy).symm
  have ht := (inter_subset_inter_left _ hAR.vertexSet_mono).trans hRT
  have ho (i : Fin (k + 1)) (h₀ : i ≠ 0) (h₁ : i ≠ 1) := (hRord i h₀ h₁).mono_left hAR.vertexSet_mono
  refine ⟨A, x, hAR, ?_⟩
  rcases hx with hx | hx
  · exact Or.inl ⟨hx, hA.mono hR.le, (inter_subset_inter_right _ subset_union_left).trans hi.subset,
      ht, hb, disjoint_left.mpr fun y hy hyQ =>
        disjoint_left.mp hPQ hx ((show y ∈ ({x} : Set V) from hi ▸ ⟨hy,Or.inr hyQ⟩) ▸ hyQ), ho⟩
  · exact Or.inr ⟨hx, hA.mono hR.le, (inter_subset_inter_right _ subset_union_right).trans hi.subset,
      ht, hb, disjoint_left.mpr fun y hy hyP =>
        disjoint_left.mp hPQ.symm hx ((show y ∈ ({x} : Set V) from hi ▸ ⟨hy,Or.inl hyP⟩) ▸ hyP), ho⟩

private theorem Leap.turtle_of_distinct_exterior_arms {k : ℕ} (L : Leap S k) (hk : 3 ≤ k)
    {P Q T A B : Graph V E} {a b c d v x y : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hT : IsGraphPathWithEnds (L.path 0) T (L.right 0) v)
    (hTbar : V(T) ∩ S.Ω.bar ⊆ {L.right 0})
    (hTP : Disjoint V(T) V(P)) (hTQ : Disjoint V(T) V(Q))
    (hA : L.IsExteriorCrossArm P Q T A v x) (hB : L.IsExteriorCrossArm Q P T B v y)
    (hx : x ∈ V(P)) (hy : y ∈ V(Q))
    (hPord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(L.path i))
    (hclk : S.Ω.IsClockwiseSeq [a,b,c,d,L.left (Fin.last k),L.right (Fin.last k)]) :
    HasSocietyObstruction S := by
  obtain ⟨h₁,h₁k⟩ := Leap.first_and_last_ordinary hk
  have hlast₀ := (h₁.trans h₁k).ne'
  let N := L.path (Fin.last k)
  have hTN : Disjoint V(T) V(N) := (L.disjoint hlast₀.symm).mono_left
    hT.le.vertexSet_mono
  have tail_clean {t : V} : V(T) ∩ (V(P) ∪ V(Q) ∪ V(N) ∪ S.Ω.bar) ⊆ {L.right 0,t} := by
    rintro w ⟨hw, (((h | h) | h) | h)⟩
    · exact (disjoint_left.mp hTP hw h).elim
    · exact (disjoint_left.mp hTQ hw h).elim
    · exact (disjoint_left.mp hTN hw h).elim
    · exact Or.inl (hTbar ⟨hw,h⟩)
  have arm_clean {X Y R : Graph V E} {t : V} (hR : L.IsExteriorCrossArm X Y T R v t) :
      V(R) ∩ (V(X) ∪ V(Y) ∪ V(N) ∪ S.Ω.bar) ⊆ {L.right 0,t} := by
    rintro w ⟨hw, (((h | h) | h) | h)⟩
    · exact Or.inr (hR.contact ⟨hw,h⟩)
    · exact (disjoint_left.mp hR.other_cross hw h).elim
    · exact (disjoint_left.mp (hR.ordinary (Fin.last k) hlast₀ h₁k.ne') hw h).elim
    · rcases hR.clean ⟨hw,h⟩ with rfl | rfl
      · exact Or.inl (hTbar ⟨hT.right_mem,h⟩)
      · exact Or.inr rfl
  have hT' := hT.mono (L.bump 0).1.1.le
  obtain ⟨U,hU,hUi⟩ := path_after_join hT' hA.path tail_clean (arm_clean hA)
  have hTc : V(T) ∩ (V(Q) ∪ V(P) ∪ V(N) ∪ S.Ω.bar) ⊆ {L.right 0,y} := by
    rw [union_comm V(Q) V(P)]
    exact tail_clean
  obtain ⟨W,hW,hWi⟩ := path_after_join hT' hB.path hTc (arm_clean hB)
  rw [union_comm V(Q) V(P)] at hWi
  exact turtle_of_paths_to_distinct_legs hclk hP hQ (L.bump (Fin.last k)) hPQ
    (hPord (Fin.last k) hlast₀ h₁k.ne') (hQord (Fin.last k) hlast₀ h₁k.ne')
    (L.crossing_feet_on_sides hlast₀).2 hx hy hU hW hUi hWi

/-- A coterminal exterior cross cannot survive at an outer contact
when leaps of the same length have at most one exposed vertex. The two
first contacts either yield a turtle or produce two exposed vertices. -/
theorem Leap.no_outer_cross_after_deleting_outer_contact_of_access {k : ℕ}
    (L : Leap S (k + 1)) (hk : 3 ≤ k)
    (hno : ¬ HasSocietyObstruction S)
    (hone : ∀ M : Leap S (k + 1), ∀ x y, M.ExposedAt x → M.ExposedAt y → x = y)
    {v : V} (hv : v ∈ V(L.path 0)) (hv₀ : v ≠ L.left 0)
    (hcontact : L.OuterContactAt v) (hjump : L.NoJumpAfterDeleting v)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hPord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(L.path i))
    (hPa : L.HasOuterAccess P v c) (hQa : L.HasOuterAccess Q v b)
    (hord : List.Sublist [a,b,c,d] ([L.right 1] ++
      S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 ++ [L.left 1])) : False := by
  have hk' : 3 ≤ k + 1 := by omega
  obtain ⟨h₁,h₁k⟩ := Leap.first_and_last_ordinary hk'
  obtain ⟨H,z,hH,hH₀,hHbar,hz₀,hz,hHord⟩ := L.exterior_attachment_to_boundary hk' hv hv₀ hcontact
  obtain ⟨A,T,_,_,hA,hT,hcover,hAT,_⟩ := (L.bump 0).1.1.exists_split_at hv
  have hTbar : V(T) ∩ S.Ω.bar ⊆ {L.right 0} := by
    rintro w ⟨hw,hwbar⟩
    rcases (L.bump 0).2 ⟨hT.le.vertexSet_mono hw,hwbar⟩ with rfl | e
    · exact (hv₀ (show L.left 0 ∈ ({v} : Set V) from hAT ▸ ⟨hA.left_mem,hw⟩).symm).elim
    · exact e
  have hAbar : V(A) ∩ S.Ω.bar ⊆ {v,L.left 0} := by
    rintro w ⟨hw,hwbar⟩
    rcases (L.bump 0).2 ⟨hA.le.vertexSet_mono hw,hwbar⟩ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (show L.right 0 ∈ ({v} : Set V) from hAT ▸ ⟨hw,hT.right_mem⟩)
  obtain ⟨hb, hc⟩ := middle_feet_of_closed_interval_sublist S.Ω
    (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 (L.bump 1).1.2.1.symm hord
  obtain ⟨hTP,hTQ⟩ := L.inside_tail_disjoint_of_outer_cross_of_access hk' hjump
    hT.symm hc hb hPa hQa
  have hAhit : (V(A) ∩ (V(P) ∪ V(Q))).Nonempty := by
    by_contra hne
    have hd : Disjoint V(A) (V(P) ∪ V(Q)) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)
    have hc : V(L.path 0) = V(A) ∪ V(T) := by rw [← vertexSet_subgraphUnion (L.path 0) A T, hcover]
    exact hno (L.obstruction_of_disjoint_exterior_cross hk' hP hQ hPQ
      (hc.symm ▸ ((hd.mono_right subset_union_left).symm.union_right hTP.symm))
      (hc.symm ▸ ((hd.mono_right subset_union_right).symm.union_right hTQ.symm)) hPord hQord hord)
  have hHhit := L.exterior_attachment_meets_outer_cross hk hno hP hQ hPQ hord hPord hQord
    hT.symm hTbar hTP hTQ hH hHbar hHord hz₀ hz
  obtain ⟨U,p,hUA,hU⟩ := L.first_exterior_cross_arm (hA.symm.mono (L.bump 0).1.1.le) hAbar
    hAT.subset (fun i hi _ => (L.disjoint hi.symm).mono_left hA.le.vertexSet_mono) hPQ hAhit
  obtain ⟨W,q,hWH,hW⟩ := L.first_exterior_cross_arm hH hHbar
    (fun _ h => hH₀ ⟨h.1,hT.le.vertexSet_mono h.2⟩) hHord hPQ hHhit
  have hUW : V(U) ∩ V(W) ⊆ {v} := fun _ h =>
    hH₀ ⟨hWH.vertexSet_mono h.2,hA.le.vertexSet_mono (hUA.vertexSet_mono h.1)⟩
  have horder {Z : List V} (h : S.Ω.IsClockwiseSeq (L.right 1 :: L.left 1 :: Z)) :
      S.Ω.IsClockwiseSeq ([a,b,c,d] ++ Z) :=
    (clockwise_refine_interval S.Ω (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 h).sublist
      (hord.append (List.Sublist.refl Z))
  have hneck : S.Ω.IsClockwiseSeq (L.right 1 :: L.left 1 :: [L.left (Fin.last (k+1)),L.right (Fin.last (k+1))]) := by
    have h := L.ordinary_nested_feet h₁.ne' h₁k
    change S.Ω.IsClockwiseSeq ([L.left 1,L.left (Fin.last (k+1)),L.right (Fin.last (k+1))] ++ [L.right 1]) at h
    exact h.append_comm
  have contradict : (∃ (M : Leap S (k + 1)) (x : V), v ≠ x ∧ M.ExposedAt v ∧ M.ExposedAt x) → False := by
    rintro ⟨M,x,hx,hMv,hMx⟩
    exact hx (hone M v x hMv hMx)
  rcases hU with ⟨hp,hUp⟩ | ⟨hp,hUp⟩ <;> rcases hW with ⟨hq,hWq⟩ | ⟨hq,hWq⟩
  · exact contradict (L.two_exposures_after_same_exterior_cross_arm hk' hP hQ hPQ hT.symm hTbar
      hTP hTQ hUp hWq hUW hp hq hPord hQord (fun h => Or.inl (horder h)))
  · exact hno (L.turtle_of_distinct_exterior_arms hk' hP hQ hPQ hT.symm hTbar hTP hTQ hUp hWq hp hq
      hPord hQord (horder hneck))
  · exact hno (L.turtle_of_distinct_exterior_arms hk' hP hQ hPQ hT.symm hTbar hTP hTQ hWq hUp hq hp
      hPord hQord (horder hneck))
  · have hQ' : IsBump S Q d b :=
      ⟨Society.IsOmegaPathWithEnds.symm S hQ.1, hQ.2.trans (pair_comm _ _).subset⟩
    exact contradict (L.two_exposures_after_same_exterior_cross_arm hk' hQ' hP hPQ.symm hT.symm hTbar
      hTQ hTP hUp hWq hUW hp hq hQord hPord (fun h => Or.inr (horder h)))

theorem Leap.no_outer_coterminal_cross_after_deleting_outer_contact_of_unique {k : ℕ}
    (L : Leap S (k + 1)) (hk : 3 ≤ k)
    (hno : ¬ HasSocietyObstruction S)
    (hone : ∀ M : Leap S (k + 1), ∀ x y, M.ExposedAt x → M.ExposedAt y → x = y)
    {v : V} (hv : v ∈ V(L.path 0)) (hv₀ : v ≠ L.left 0)
    (hcontact : L.OuterContactAt v) (hjump : L.NoJumpAfterDeleting v)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hvPQ : v ∉ V(P) ∪ V(Q))
    (hPord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(L.path i))
    (hPco : IsCoterminalOn (L.path 1) P (L.left 1) (L.right 1) a c)
    (hQco : IsCoterminalOn (L.path 1) Q (L.left 1) (L.right 1) b d)
    (hord : List.Sublist [a,b,c,d] ([L.right 1] ++
      S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 ++ [L.left 1])) : False := by
  obtain ⟨hb,hc⟩ := middle_feet_of_closed_interval_sublist S.Ω
    (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 (L.bump 1).1.2.1.symm hord
  exact L.no_outer_cross_after_deleting_outer_contact_of_access hk hno hone hv hv₀ hcontact hjump
    hP hQ hPQ hPord hQord
    (L.outer_access_of_coterminal hP.1.1.symm (fun h => hvPQ (Or.inl h)) hc (coterminal_swap hPco))
    (L.outer_access_of_coterminal hQ.1.1 (fun h => hvPQ (Or.inr h)) hb hQco) hord

theorem Leap.no_outer_coterminal_cross_after_deleting_outer_contact (L : Leap S 5)
    (hno : ¬ HasSocietyObstruction S)
    (hone : ∀ M : Leap S 4, ∀ x y, M.ExposedAt x → M.ExposedAt y → x = y)
    {v : V} (hv : v ∈ V(L.path 0)) (hv₀ : v ≠ L.left 0)
    (hcontact : L.OuterContactAt v) (hjump : L.NoJumpAfterDeleting v)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hvPQ : v ∉ V(P) ∪ V(Q))
    (hPord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(L.path i))
    (hPco : IsCoterminalOn (L.path 1) P (L.left 1) (L.right 1) a c)
    (hQco : IsCoterminalOn (L.path 1) Q (L.left 1) (L.right 1) b d)
    (hord : List.Sublist [a,b,c,d] ([L.right 1] ++
      S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 ++ [L.left 1])) : False := by
  have hu (N : Leap S 5) (p q : V) (hp : N.ExposedAt p) (hq : N.ExposedAt q) : p = q := by
    obtain ⟨M,_,_,_,hp',hq'⟩ := N.restrict_exposures_to_four hp hq
    exact hone M p q hp' hq'
  exact L.no_outer_coterminal_cross_after_deleting_outer_contact_of_unique (by decide) hno hu
    hv hv₀ hcontact hjump hP hQ hPQ hvPQ hPord hQord hPco hQco hord

/-- After the chosen deletion, every exterior cross meets the
outside ordinary bump in at least three vertices. -/
theorem Leap.three_outer_bump_contacts_after_outer_contact_deletion (L : Leap S 5)
    (hno : ¬ HasSocietyObstruction S)
    (hone : ∀ M : Leap S 4, ∀ x y, M.ExposedAt x → M.ExposedAt y → x = y)
    {v : V} (hv : v ∈ V(L.path 0)) (hchoice : L.ExposedAt v ∨ L.OuterContactAt v)
    (hjump : L.NoJumpAfterDeleting v)
    (hb : IsBump (S.deleteBarVertex v) (L.path 1) (L.left 1) (L.right 1))
    {T : Society V E} (hT : T.G ≤ (S.deleteBarVertex v).G)
    (hTbar : S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar)
    (hTo : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(T.G) V(L.path i))
    (hRim : T.Ω.IsOrbitList ((pathWalkTS hb.1.1.symm).support ++
      (S.deleteBarVertex v).Ω.intervalList hb.1.2.2.2 hb.1.2.2.1))
    {P Q : Graph V E} (hcross : T.IsCross P Q) :
    3 ≤ ((V(P) ∪ V(Q)) ∩ V(L.path 1)).ncard := by
  rcases hchoice with he | hcontact
  · exact L.three_outer_bump_contacts_after_chosen_deletion (by decide) hno
      (Or.inr he) hjump hb hT hTbar hTo hRim hcross
  rcases eq_or_ne v (L.left 0) with rfl | hv₀
  · exact L.three_outer_bump_contacts_after_chosen_deletion (by decide) hno
      (Or.inl rfl) hjump hb hT hTbar hTo hRim hcross
  exact L.three_outer_bump_contacts_of_no_small_rim_cross hb hT hTbar hTo hRim hcross
    (L.no_outer_rim_cross_of_no_coterminal_cross (by decide)
      (L.no_outer_coterminal_cross_after_deleting_outer_contact hno hone hv hv₀ hcontact hjump) hb)

theorem Leap.restrict_outer_preserves_chosen_deletion (L : Leap S 5)
    {v : V} (hv : v ∈ V(L.path 0)) (hchoice : L.ExposedAt v ∨ L.OuterContactAt v)
    (hjump : L.NoJumpAfterDeleting v) :
    ∃ M : Leap S 4, M.path 0 = L.path 0 ∧ M.left 0 = L.left 0 ∧ M.right 0 = L.right 0 ∧
      (∀ i : Fin 5, i ≠ 0 → M.path i = L.path i.succ ∧
        M.left i = L.left i.succ ∧ M.right i = L.right i.succ) ∧
      M.NoJumpAfterDeleting v ∧ (M.ExposedAt v ∨ M.OuterContactAt v) := by
  let f := (1 : Fin 6).succAbove
  obtain ⟨M,hM⟩ := L.restrict f (Fin.strictMono_succAbove _) (by decide)
  have hM₀ : M.path 0 = L.path 0 := (hM 0).1
  have hMl₀ : M.left 0 = L.left 0 := (hM 0).2.1
  have hMr₀ : M.right 0 = L.right 0 := (hM 0).2.2
  have hadd (i : Fin 5) (hi : i ≠ 0) : f i = i.succ := by
    fin_cases i <;> first | rfl | exact (hi rfl).elim
  have hord (i : Fin 5) (hi : i ≠ 0) :
      M.path i = L.path i.succ ∧ M.left i = L.left i.succ ∧ M.right i = L.right i.succ := by
    simpa only [hadd i hi] using hM i
  refine ⟨M,hM₀,hMl₀,hMr₀,hord,?_,?_⟩
  · intro i hi Q a b hQ hvQ hQi ha hb
    obtain ⟨hp,hl,hr⟩ := hord i hi
    exact hjump _ (Fin.succ_ne_zero _) Q a b hQ hvQ (hp ▸ hQi)
      (hl ▸ hr ▸ ha) (hl ▸ hr ▸ hb)
  have hframe : M.frame ⊆ L.frame := by
    rintro x (hx | hx)
    · exact Or.inl hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨f i,(hM i).1 ▸ hi⟩)
  obtain ⟨hM₁,hMl₁,hMr₁⟩ := hord 1 (by decide)
  change M.left 1 = L.left 2 at hMl₁
  change M.right 1 = L.right 2 at hMr₁
  have hOldOutside : ∀ {x : V}, x ∈ ({L.left 1,L.right 1} : Set V) ∨
      x ∈ S.Ω.interval (L.right 1) (L.left 1) → x ∈ S.Ω.interval (M.right 1) (M.left 1) := by
    intro x hx
    have hz : x ∈ [L.right 1] ++ S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 ++
        [L.left 1] := by
      rcases hx with (rfl | rfl) | h
      · simp
      · simp
      · exact List.mem_append_left _ (List.mem_append_right _
          ((S.Ω.mem_intervalList_iff _ _ (L.bump 1).1.2.1.symm _).mpr h))
    rw [hMl₁,hMr₁]
    exact (S.Ω.mem_intervalList_iff _ _ (L.bump 2).1.2.1.symm _).mp
      ((L.closed_exterior_sublist_widened (by decide)).subset hz)
  have cleanContact {R : Graph V E} {z : V} (hR : IsGraphPathWithEnds S.G R v z)
      (hRi : Disjoint (V(R) \ {v,z}) L.frame) (hz : z ∉ V(L.path 0)) :
      z ∈ V(M.path 1) ∪ S.Ω.interval (M.right 1) (M.left 1) → M.OuterContactAt v :=
    fun hzR => Or.inr ⟨R,z,hR,hRi.mono_right hframe, hM₀.symm ▸ hz, hzR⟩
  rcases hchoice with hexp | hc
  · obtain ⟨R,z,_,hR,hRi,hz⟩ := hexp
    have hz₀ := ((L.middle_contact_not_on_crossing (by decide) hz).2)
    have hlo : S.Ω.IsClockwiseSeq [L.left 1,L.left 2,L.left 5,L.right 5,L.right 2,L.right 1] :=
      clockwise_map_of_increasing L.clockwise (I := [1,2,5,7,10,11]) (by decide)
    have hl : L.left 2 ∈ S.Ω.interval (L.left 1) (L.left 5) :=
      S.Ω.mem_interval_of_lt hlo (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
    have hr : L.right 2 ∈ S.Ω.interval (L.right 5) (L.right 1) :=
      S.Ω.mem_interval_of_lt hlo (i₁ := 3) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)
    have ml := (hord (Fin.last 4) (by decide)).2.1
    have mr := (hord (Fin.last 4) (by decide)).2.2
    change M.left (Fin.last 4) = L.left 5 at ml
    change M.right (Fin.last 4) = L.right 5 at mr
    have keep (hz' : M.MiddleContact 1 (Fin.last 4) z) : M.ExposedAt v :=
      ⟨R,z,hM₀.symm ▸ hv,hR,hRi.mono_right hframe,hz'⟩
    rcases hz with hz | ⟨i,hi,hik,hiV⟩
    · rcases hz with hz | hz
      · change z ∈ S.Ω.interval (L.left 1) (L.left 5) at hz
        rw [S.Ω.interval_eq_union_of_mem hl] at hz
        rcases hz with (h | h) | h
        · exact Or.inr (cleanContact hR hRi hz₀ (Or.inr
            (S.Ω.interval_subset_interval_right (hOldOutside (Or.inl (Or.inl rfl))) (hMl₁.symm ▸ h))))
        · exact Or.inr (cleanContact hR hRi hz₀ (Or.inl (hM₁.symm ▸ (h.symm ▸ (L.bump 2).1.1.left_mem))))
        · exact Or.inl (keep (Or.inl (Or.inl (by simpa only [hMl₁,ml] using h))))
      · change z ∈ S.Ω.interval (L.right 5) (L.right 1) at hz
        rw [S.Ω.interval_eq_union_of_mem hr] at hz
        rcases hz with (h | h) | h
        · exact Or.inl (keep (Or.inl (Or.inr (by simpa only [hMr₁,mr] using h))))
        · exact Or.inr (cleanContact hR hRi hz₀ (Or.inl (hM₁.symm ▸ (h.symm ▸ (L.bump 2).1.1.right_mem))))
        · exact Or.inr (cleanContact hR hRi hz₀ (Or.inr
            (S.Ω.interval_subset_interval_left (hOldOutside (Or.inl (Or.inr rfl))) (hMr₁.symm ▸ h))))
    · fin_cases i
      · exact (by decide : ¬ (1 : Fin 6) < 0) hi |>.elim
      · exact (lt_irrefl _ hi).elim
      · exact Or.inr (cleanContact hR hRi hz₀ (Or.inl (hM₁.symm ▸ hiV)))
      · exact Or.inl (keep (Or.inr ⟨2,by decide,by decide,(hord 2 (by decide)).1.symm ▸ hiV⟩))
      · exact Or.inl (keep (Or.inr ⟨3,by decide,by decide,(hord 3 (by decide)).1.symm ▸ hiV⟩))
      · exact (lt_irrefl _ hik).elim
  rcases hc with he | hc
  · exact Or.inr (Or.inl (he.trans hMl₀.symm))
  by_cases hv₀ : v = L.left 0
  · exact Or.inr (Or.inl (hv₀.trans hMl₀.symm))
  obtain ⟨H,z,hH,hH₀,hHbar,hz₀,hz,hHord⟩ := L.exterior_attachment_to_boundary (by decide) hv hv₀ (Or.inr hc)
  refine Or.inr (Or.inr ⟨H,z,hH,disjoint_left.mpr ?_,hM₀.symm ▸ hz₀,Or.inr (hOldOutside hz)⟩)
  rintro x ⟨hx,hxx⟩ (hb | hb)
  · exact hxx (hHbar ⟨hx,hb⟩)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hb
  by_cases h0 : i = 0
  · subst i
    exact hxx (Or.inl (hH₀ ⟨hx,hM₀ ▸ hi⟩))
  · exact disjoint_left.mp (hHord i.succ (Fin.succ_ne_zero _) (by
      intro e
      exact h0 (Fin.succ_injective _ e))) hx ((hord i h0).1 ▸ hi)

theorem Leap.tunnel_reduced_bumps_and_support_after_deletion {k : ℕ} (L : Leap S k)
    {i : Fin (k+1)} (hi : i ≠ 0) {v : V} (hv : v ∈ V(L.path 0))
    {X Y Z Q₀ Q₁ Q₂ : Graph V E} {p q a b x y : V}
    (hp : IsGraphPathWithEnds (L.path i) X (L.left i) p)
    (hm : IsGraphPathWithEnds (L.path i) Y p q)
    (hq : IsGraphPathWithEnds (L.path i) Z q (L.right i))
    (hXY : V(X) ∩ V(Y) = {p}) (hYZ : V(Y) ∩ V(Z) = {q}) (hXZ : Disjoint V(X) V(Z))
    (hQ₀ : IsGraphPathWithEnds (S.deleteBarVertex v).G Q₀ p q)
    (hQ₁ : IsGraphPathWithEnds (S.deleteBarVertex v).G Q₁ a x)
    (hQ₂ : IsGraphPathWithEnds (S.deleteBarVertex v).G Q₂ y b)
    (hQ₀f : Disjoint (V(Q₀) \ {p,q}) L.ordinaryFrame)
    (hQ₁f : V(Q₁) ∩ V(L.path i) ⊆ {x})
    (hQ₂f : V(Q₂) ∩ V(L.path i) ⊆ {y})
    (hQ₁d : Disjoint V(Q₁) V(Q₀)) (hQ₂d : Disjoint V(Q₂) V(Q₀))
    (hx : x ∈ V(Y) \ {p,q}) (hy : y ∈ V(Y) \ {p,q})
    (hQ₁bar : V(Q₁) ∩ S.Ω.bar ⊆ {a}) (hQ₂bar : V(Q₂) ∩ S.Ω.bar ⊆ {b})
    (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar) (hab : a ≠ b) :
    ∃ J K, IsBump S J (L.right i) (L.left i) ∧
      IsBump S K a b ∧ Disjoint V(J) V(K) ∧ v ∉ V(J) ∧ v ∉ V(K) ∧
      (∀ j, j ≠ 0 → j ≠ i → Disjoint V(J) V(L.path j)) ∧
      V(K) ⊆ V(Q₁) ∪ V(Y) ∪ V(Q₂) := by
  have hle := deleteVertices_le S.G ({v} : Set V)
  obtain ⟨J,K,hJ,hK,hJK,hJV,hKV⟩ :=
    L.tunnel_paths hi (L.bump i).1.1.le
      hp hm hq hXY hYZ hXZ (hQ₀.mono hle) (hQ₁.mono hle) (hQ₂.mono hle)
      hQ₀f hQ₁f hQ₂f hQ₁d hQ₂d hx hy
  have hv₁ : v ∉ V(L.path i) := disjoint_left.mp (L.disjoint hi.symm) hv
  have hvJ : v ∉ V(J) := by
    rw [hJV]
    rintro ((h | h) | h)
    · exact hv₁ (hp.le.vertexSet_mono h)
    · exact (hQ₀.le.vertexSet_mono h).2 rfl
    · exact hv₁ (hq.le.vertexSet_mono h)
  have hvK : v ∉ V(K) := by
    intro h
    rcases hKV h with (h | h) | h
    · exact (hQ₁.le.vertexSet_mono h).2 rfl
    · exact hv₁ (hm.le.vertexSet_mono h.1)
    · exact (hQ₂.le.vertexSet_mono h).2 rfl
  have hJb : IsBump S J (L.right i) (L.left i) := by
    refine ⟨⟨hJ.symm,(L.bump i).1.2.1.symm,(L.bump i).1.2.2.2,(L.bump i).1.2.2.1⟩, ?_⟩
    rintro w ⟨hw,hwB⟩
    apply (show ({L.left i,L.right i} : Set V) ⊆ {L.right i,L.left i} by rw [pair_comm])
    refine (L.bump i).2 ⟨?_,hwB⟩
    rw [hJV] at hw
    rcases hw with (hw | hw) | hw
    · exact hp.le.vertexSet_mono hw
    · have he : w ∈ ({p,q} : Set V) := by
        by_contra hn
        exact disjoint_left.mp hQ₀f ⟨hw,hn⟩ (Or.inl hwB)
      exact he.elim (fun e => e.symm ▸ hp.le.vertexSet_mono hp.right_mem)
        (fun e => e.symm ▸ hq.le.vertexSet_mono hq.left_mem)
    · exact hq.le.vertexSet_mono hw
  have hKb : IsBump S K a b := by
    refine ⟨⟨hK, hab, ha, hb⟩, ?_⟩
    rintro w ⟨hw,hwB⟩
    rcases hKV hw with (hw | hw) | hw
    · exact Or.inl (hQ₁bar ⟨hw,hwB⟩)
    · rcases (L.bump i).2 ⟨hm.le.vertexSet_mono hw.1,hwB⟩ with rfl | rfl
      · exact (hw.2 (Or.inl (show L.left i ∈ ({p} : Set V) from hXY ▸ ⟨hp.left_mem,hw.1⟩))).elim
      · exact (hw.2 (Or.inr (show L.right i ∈ ({q} : Set V) from hYZ ▸ ⟨hw.1,hq.right_mem⟩))).elim
    · exact Or.inr (hQ₂bar ⟨hw,hwB⟩)
  have hJord (j : Fin (k+1)) (hj : j ≠ 0) (hji : j ≠ i) : Disjoint V(J) V(L.path j) := by
    have hQ₀ord : Disjoint V(Q₀) V(L.path j) := by
      refine disjoint_left.mpr fun w hw hwi => ?_
      have he : w ∈ ({p,q} : Set V) := by
        by_contra hn
        exact disjoint_left.mp hQ₀f ⟨hw,hn⟩ (Or.inr (mem_iUnion.mpr ⟨⟨j,hj⟩,hwi⟩))
      exact disjoint_left.mp (L.disjoint hji.symm)
        (he.elim (fun e => e.symm ▸ hp.le.vertexSet_mono hp.right_mem)
          (fun e => e.symm ▸ hq.le.vertexSet_mono hq.left_mem)) hwi
    rw [hJV]
    exact (((L.disjoint hji.symm).mono_left hp.le.vertexSet_mono).union_left hQ₀ord).union_left
      ((L.disjoint hji.symm).mono_left hq.le.vertexSet_mono)
  exact ⟨J,K,hJb,hKb,hJK,hvJ,hvK,hJord,hKV.trans
    (union_subset_union (union_subset_union subset_rfl sdiff_subset) subset_rfl)⟩

/-- A tunnel under the outside ordinary bump gives a coterminal
exterior cross of the length-four leap with that bump omitted. -/
theorem Leap.no_outer_tunnel_after_chosen_deletion (L : Leap S 5)
    (hno : ¬ HasSocietyObstruction S)
    (hone : ∀ M : Leap S 4, ∀ x y, M.ExposedAt x → M.ExposedAt y → x = y)
    {v : V} (hv : v ∈ V(L.path 0)) (hchoice : L.ExposedAt v ∨ L.OuterContactAt v)
    (hjump : L.NoJumpAfterDeleting v)
    {X Y Z Q₀ Q₁ Q₂ : Graph V E} {p q a b x y : V}
    (hp : IsGraphPathWithEnds (L.path 1) X (L.left 1) p)
    (hm : IsGraphPathWithEnds (L.path 1) Y p q)
    (hq : IsGraphPathWithEnds (L.path 1) Z q (L.right 1))
    (hXY : V(X) ∩ V(Y) = {p}) (hYZ : V(Y) ∩ V(Z) = {q}) (hXZ : Disjoint V(X) V(Z))
    (hQ₀ : IsGraphPathWithEnds (S.deleteBarVertex v).G Q₀ p q)
    (hQ₁ : IsGraphPathWithEnds (S.deleteBarVertex v).G Q₁ a x)
    (hQ₂ : IsGraphPathWithEnds (S.deleteBarVertex v).G Q₂ y b)
    (hQ₀f : Disjoint (V(Q₀) \ {p,q}) L.ordinaryFrame)
    (hQ₁f : V(Q₁) ∩ V(L.path 1) ⊆ {x})
    (hQ₂f : V(Q₂) ∩ V(L.path 1) ⊆ {y})
    (hQ₁d : Disjoint V(Q₁) V(Q₀)) (hQ₂d : Disjoint V(Q₂) V(Q₀))
    (hx : x ∈ V(Y) \ {p,q}) (hy : y ∈ V(Y) \ {p,q})
    (hQ₁bar : V(Q₁) ∩ S.Ω.bar ⊆ {a}) (hQ₂bar : V(Q₂) ∩ S.Ω.bar ⊆ {b})
    (hQ₁ord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q₁) V(L.path i))
    (hQ₂ord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q₂) V(L.path i))
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hb : b ∈ S.Ω.interval (L.left 1) (L.left 2) ∪ S.Ω.interval (L.right 2) (L.right 1)) :
    False := by
  have hbI : b ∈ S.Ω.interval (L.left 1) (L.right 1) := by
    have ho := L.ordinary_nested_feet (show (1 : Fin 6) ≠ 0 by decide) (show (1 : Fin 6) < 2 by decide)
    have hl : L.left 2 ∈ S.Ω.interval (L.left 1) (L.right 1) :=
      S.Ω.mem_interval_of_lt ho (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
    have hr : L.right 2 ∈ S.Ω.interval (L.left 1) (L.right 1) :=
      S.Ω.mem_interval_of_lt ho (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
    exact hb.elim (fun hb' => S.Ω.interval_subset_interval_left hl hb')
      (fun hb' => S.Ω.interval_subset_interval_right hr hb')
  have hab : a ≠ b := fun e =>
    disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) ha (e.symm ▸ hbI)
  obtain ⟨J,K,hJb,hKb,hJK,hvJ,hvK,hJord,hKV⟩ :=
    L.tunnel_reduced_bumps_and_support_after_deletion (by decide : (1 : Fin 6) ≠ 0) hv
      hp hm hq hXY hYZ hXZ hQ₀ hQ₁ hQ₂ hQ₀f hQ₁f hQ₂f hQ₁d hQ₂d hx hy
      hQ₁bar hQ₂bar ha.1.1 hbI.1.1 hab
  have hKord (j : Fin 6) (hj : j ≠ 0) (hji : j ≠ 1) : Disjoint V(K) V(L.path j) :=
    (((hQ₁ord j hj hji).union_left ((L.disjoint hji.symm).mono_left hm.le.vertexSet_mono)).union_left
      (hQ₂ord j hj hji)).mono_left hKV
  obtain ⟨M,hM₀,_,_,hM,hMN,hMC⟩ := L.restrict_outer_preserves_chosen_deletion hv hchoice hjump
  have hMl : M.left 1 = L.left 2 := (hM 1 (by decide)).2.1
  have hMr : M.right 1 = L.right 2 := (hM 1 (by decide)).2.2
  have hJM (i : Fin 5) (hi : i ≠ 0) : Disjoint V(J) V(M.path i) := by
    rw [(hM i hi).1]
    exact hJord i.succ (Fin.succ_ne_zero _) (fun e => hi (Fin.succ_injective _ e))
  have hKM (i : Fin 5) (hi : i ≠ 0) : Disjoint V(K) V(M.path i) := by
    rw [(hM i hi).1]
    exact hKord i.succ (Fin.succ_ne_zero _) (fun e => hi (Fin.succ_injective _ e))
  have finish {A B : Graph V E} {a b c d : V}
      (hA : IsBump S A a c) (hB : IsBump S B b d) (hAB : Disjoint V(A) V(B))
      (hvA : v ∉ V(A)) (hvB : v ∉ V(B))
      (hAo : ∀ i, i ≠ 0 → Disjoint V(A) V(M.path i))
      (hBo : ∀ i, i ≠ 0 → Disjoint V(B) V(M.path i))
      (ho : S.Ω.IsClockwiseSeq (M.right 1 :: ([a,b,c,d] ++ [M.left 1]))) : False := by
    have hs := sublist_intervalList_of_clockwise (M.bump 1).1.2.2.2 (M.bump 1).1.2.2.1
      (M.bump 1).1.2.1.symm ho
    have hsub := hs.trans ((List.suffix_append [M.right 1] _).sublist.trans
      (List.prefix_append _ [M.left 1]).sublist)
    have hvAB : v ∉ V(A) ∪ V(B) := fun h => h.elim hvA hvB
    have hAco : IsCoterminalOn (M.path 1) A (M.left 1) (M.right 1) a c := Or.inl (hAo 1 (by decide))
    have hBco : IsCoterminalOn (M.path 1) B (M.left 1) (M.right 1) b d := Or.inl (hBo 1 (by decide))
    have hAo' := fun i hi (_ : i ≠ 1) => hAo i hi
    have hBo' := fun i hi (_ : i ≠ 1) => hBo i hi
    rcases eq_or_ne v (M.left 0) with rfl | hv₀
    · exact M.no_outer_coterminal_cross_after_deleting_outside_foot (by decide) hno hMN
        hA hB hAB hvAB hAo' hBo' hAco hBco hsub
    rcases hMC with he | hc
    · obtain ⟨hb',hc'⟩ := middle_feet_of_closed_interval_sublist S.Ω
        (M.bump 1).1.2.2.2 (M.bump 1).1.2.2.1 (M.bump 1).1.2.1.symm hsub
      exact M.no_outer_coterminal_cross_after_deleting_exposure (by decide) hno he hv₀ hMN
        hA hB hAB hvAB hAo' hBo' hAco hBco hb' hc' (fun h =>
          (clockwise_refine_interval S.Ω (M.bump 1).1.2.2.2 (M.bump 1).1.2.2.1 h).sublist
            (hsub.append (List.Sublist.refl _)))
    · exact M.no_outer_coterminal_cross_after_deleting_outer_contact_of_unique (by decide) hno hone
        (hM₀.symm ▸ hv) hv₀ hc hMN hA hB hAB hvAB hAo' hBo' hAco hBco hsub
  have hbase : S.Ω.IsClockwiseSeq ([L.right 2] ++ [L.right 1,L.left 1] ++ [L.left 2]) := by
    have h := L.ordinary_nested_feet (show (1 : Fin 6) ≠ 0 by decide) (show (1 : Fin 6) < 2 by decide)
    change S.Ω.IsClockwiseSeq ([L.left 1,L.left 2] ++ [L.right 2,L.right 1]) at h
    exact h.append_comm
  have haord : S.Ω.IsClockwiseSeq [L.right 2,L.right 1,a,L.left 1,L.left 2] :=
    clockwise_insert_between S.Ω (L := [L.right 2]) (M := [L.left 2]) hbase ha
  rcases hb with hbL | hbR
  · have h : S.Ω.IsClockwiseSeq [L.right 2,L.right 1,a,L.left 1,b,L.left 2] :=
      clockwise_insert_between S.Ω (L := [L.right 2,L.right 1,a]) (M := []) haord hbL
    change S.Ω.IsClockwiseSeq (L.right 2 :: ([L.right 1,a,L.left 1,b] ++ [L.left 2])) at h
    exact finish hJb hKb hJK hvJ hvK hJM hKM (by simpa only [hMl,hMr] using h)
  · have h : S.Ω.IsClockwiseSeq [L.right 2,b,L.right 1,a,L.left 1,L.left 2] :=
      clockwise_insert_between S.Ω (L := []) (M := [a,L.left 1,L.left 2]) haord hbR
    change S.Ω.IsClockwiseSeq (L.right 2 :: ([b,L.right 1,a,L.left 1] ++ [L.left 2])) at h
    have hKrev : IsBump S K b a := ⟨Society.IsOmegaPathWithEnds.symm S hKb.1,hKb.2.trans (pair_comm _ _).subset⟩
    exact finish hKrev hJb hJK.symm hvK hvJ hKM hJM (by simpa only [hMl,hMr] using h)

/-- A tunnel under a middle ordinary bump gives a strict middle cross
after omitting that bump. Neither path of this cross can meet the
crossing bump when the chosen deletion leaves no jumps. -/
theorem Leap.no_middle_tunnel_after_crossing_deletion (L : Leap S 5)
    (hno : ¬ HasSocietyObstruction S)
    {v : V} (hv : v ∈ V(L.path 0)) (hjump : L.NoJumpAfterDeleting v)
    {i : Fin 6} (hi : 1 < i) (hi₅ : i < Fin.last 5)
    {r s : Fin 6} (hr : r.val + 1 = i.val) (hs : s.val = i.val + 1)
    {X Y Z Q₀ Q₁ Q₂ : Graph V E} {p q a b x y : V}
    (hp : IsGraphPathWithEnds (L.path i) X (L.left i) p)
    (hm : IsGraphPathWithEnds (L.path i) Y p q)
    (hq : IsGraphPathWithEnds (L.path i) Z q (L.right i))
    (hXY : V(X) ∩ V(Y) = {p}) (hYZ : V(Y) ∩ V(Z) = {q}) (hXZ : Disjoint V(X) V(Z))
    (hQ₀ : IsGraphPathWithEnds (S.deleteBarVertex v).G Q₀ p q)
    (hQ₁ : IsGraphPathWithEnds (S.deleteBarVertex v).G Q₁ a x)
    (hQ₂ : IsGraphPathWithEnds (S.deleteBarVertex v).G Q₂ y b)
    (hQ₀f : Disjoint (V(Q₀) \ {p,q}) L.ordinaryFrame)
    (hQ₁f : V(Q₁) ∩ V(L.path i) ⊆ {x})
    (hQ₂f : V(Q₂) ∩ V(L.path i) ⊆ {y})
    (hQ₁d : Disjoint V(Q₁) V(Q₀)) (hQ₂d : Disjoint V(Q₂) V(Q₀))
    (hx : x ∈ V(Y) \ {p,q}) (hy : y ∈ V(Y) \ {p,q})
    (hQ₁bar : V(Q₁) ∩ S.Ω.bar ⊆ {a}) (hQ₂bar : V(Q₂) ∩ S.Ω.bar ⊆ {b})
    (hQ₁ord : ∀ j, j ≠ 0 → j ≠ i → Disjoint V(Q₁) V(L.path j))
    (hQ₂ord : ∀ j, j ≠ 0 → j ≠ i → Disjoint V(Q₂) V(L.path j))
    (hab : a ≠ b)
    (ha : a ∈ S.Ω.interval (L.left r) (L.left i) ∪ S.Ω.interval (L.right i) (L.right r))
    (hb : b ∈ S.Ω.interval (L.left i) (L.left s) ∪ S.Ω.interval (L.right s) (L.right i)) :
    False := by
  have hi₀ : i ≠ 0 := (lt_trans (by decide : (0 : Fin 6) < 1) hi).ne'
  have ha' : a ∈ S.Ω.bar := ha.elim (fun h => h.1.1) (fun h => h.1.1)
  have hb' : b ∈ S.Ω.bar := hb.elim (fun h => h.1.1) (fun h => h.1.1)
  obtain ⟨J,K,hJb,hKb,hJK,hvJ,hvK,hJord,hKV⟩ :=
    L.tunnel_reduced_bumps_and_support_after_deletion hi₀ hv hp hm hq hXY hYZ hXZ
      hQ₀ hQ₁ hQ₂ hQ₀f hQ₁f hQ₂f hQ₁d hQ₂d hx hy hQ₁bar hQ₂bar ha' hb' hab
  have hKord (j : Fin 6) (hj : j ≠ 0) (hji : j ≠ i) : Disjoint V(K) V(L.path j) :=
    (((hQ₁ord j hj hji).union_left ((L.disjoint hji.symm).mono_left hm.le.vertexSet_mono)).union_left
      (hQ₂ord j hj hji)).mono_left hKV
  let f := i.succAbove
  have hf₀ : f 0 = 0 := Fin.succAbove_ne_zero_zero hi₀
  obtain ⟨M,hM⟩ := L.restrict f (Fin.strictMono_succAbove _) hf₀
  let j : Fin 3 := ⟨i.val - 2, by have : i.val < 5 := hi₅; omega⟩
  have hfr : f (middleRimLeft j) = r := by
    have hlt : (middleRimLeft j).castSucc < i := by
      change (i.val - 2) + 1 < i.val
      have : (1 : ℕ) < i.val := hi
      omega
    rw [show f = i.succAbove from rfl, Fin.succAbove_of_castSucc_lt _ _ hlt]
    apply Fin.ext
    change (i.val - 2) + 1 = r.val
    have : (1 : ℕ) < i.val := hi
    omega
  have hfs : f (middleRimRight j) = s := by
    have hle : i ≤ (middleRimRight j).castSucc := by
      change i.val ≤ (i.val - 2) + 2
      omega
    rw [show f = i.succAbove from rfl, Fin.succAbove_of_le_castSucc _ _ hle]
    apply Fin.ext
    change (i.val - 2) + 2 + 1 = s.val
    have : (1 : ℕ) < i.val := hi
    omega
  have hN : M.NoJumpAfterDeleting v := by
    intro e he T α β hT hvT hd hα hβ
    obtain ⟨hMpath,hMleft,hMright⟩ := hM e
    exact hjump _ ((Fin.strictMono_succAbove i).injective.ne he |>.trans_eq hf₀)
      T α β hT hvT (hMpath ▸ hd) (hMleft ▸ hMright ▸ hα) (hMleft ▸ hMright ▸ hβ)
  have hvM : v ∈ V(M.path 0) := ((hM 0).1.trans (congrArg L.path hf₀)).symm ▸ hv
  have hOrd {R : Graph V E} (hR : ∀ l, l ≠ 0 → l ≠ i → Disjoint V(R) V(L.path l)) :
      ∀ e, e ≠ 0 → Disjoint V(R) V(M.path e) := by
    intro e he
    rw [(hM e).1]
    exact hR _ ((Fin.strictMono_succAbove i).injective.ne he |>.trans_eq hf₀)
      (Fin.succAbove_ne i e)
  have hJord' := hOrd hJord
  have hKord' := hOrd hKord
  have hul := (hM (middleRimLeft j)).2.1.trans (congrArg L.left hfr)
  have hur := (hM (middleRimRight j)).2.1.trans (congrArg L.left hfs)
  have hll := (hM (middleRimRight j)).2.2.trans (congrArg L.right hfs)
  have hlr := (hM (middleRimLeft j)).2.2.trans (congrArg L.right hfr)
  have hUne : L.left r ≠ L.left s := by
    intro e
    have hne : r ≠ s := fun h => by have := congrArg Fin.val h; omega
    exact disjoint_left.mp (L.disjoint hne) (L.bump r).1.1.left_mem
      (by change L.left r ∈ V(L.path s); rw [e]; exact (L.bump s).1.1.left_mem)
  have hWne : L.right s ≠ L.right r := by
    intro e
    have hne : s ≠ r := fun h => by have := congrArg Fin.val h; omega
    exact disjoint_left.mp (L.disjoint hne) (L.bump s).1.1.right_mem
      (by change L.right s ∈ V(L.path r); rw [e]; exact (L.bump r).1.1.right_mem)
  have hU {K : List V} (h : S.Ω.IsClockwiseSeq (L.left r :: (K ++ [L.left s]))) :
      K.Sublist (strictMiddleUpper M j) := by
    have hn : M.left (middleRimLeft j) ≠ M.left (middleRimRight j) := by rw [hul,hur]; exact hUne
    exact sublist_intervalList_of_clockwise _ _ hn (by simpa only [hul,hur] using h)
  have hW {K : List V} (h : S.Ω.IsClockwiseSeq (L.right s :: (K ++ [L.right r]))) :
      K.Sublist (strictMiddleLower M j) := by
    have hn : M.right (middleRimRight j) ≠ M.right (middleRimLeft j) := by rw [hll,hlr]; exact hWne
    exact sublist_intervalList_of_clockwise _ _ hn (by simpa only [hll,hlr] using h)
  have hupper : S.Ω.IsClockwiseSeq [L.left r,L.left i,L.left s] :=
    clockwise_map_of_increasing L.clockwise (I := [leapLeft r,leapLeft i,leapLeft s])
      (List.isChain_iff_pairwise.mp (by
        simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,Fin.lt_def,Leap.left_val]
        omega))
  have hlower : S.Ω.IsClockwiseSeq [L.right s,L.right i,L.right r] :=
    clockwise_map_of_increasing L.clockwise (I := [leapRight s,leapRight i,leapRight r])
      (List.isChain_iff_pairwise.mp (by
        have hiN : (1 : ℕ) < i.val := hi
        have hr₀ : r ≠ 0 := fun e => by have he : r.val = 0 := congrArg Fin.val e; omega
        have hs₀ : s ≠ 0 := fun e => by have he : s.val = 0 := congrArg Fin.val e; omega
        have hr' := r.isLt
        have hs' := s.isLt
        have hi' := i.isLt
        simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,Fin.lt_def,
          Leap.right_val hi₀,Leap.right_val hr₀,Leap.right_val hs₀]
        omega))
  have horder : [L.right i,a,L.left i,b].Sublist (strictMiddleLower M j ++ strictMiddleUpper M j) ∨
      [b,L.right i,a,L.left i].Sublist (strictMiddleLower M j ++ strictMiddleUpper M j) := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have hu := clockwise_insert_between S.Ω (L := []) (M := [L.left s]) hupper ha
      have hu' := clockwise_insert_between S.Ω (L := [L.left r,a]) (M := []) hu hb
      exact Or.inl ((hW (K := [L.right i]) hlower).append (hU (K := [a,L.left i,b]) hu'))
    · have hu := clockwise_insert_between S.Ω (L := []) (M := [L.left s]) hupper ha
      have hw := clockwise_insert_between S.Ω (L := []) (M := [L.right r]) hlower hb
      exact Or.inr ((hW (K := [b,L.right i]) hw).append (hU (K := [a,L.left i]) hu))
    · have hw := clockwise_insert_between S.Ω (L := [L.right s]) (M := []) hlower ha
      have hu := clockwise_insert_between S.Ω (L := [L.left r]) (M := []) hupper hb
      exact Or.inl ((hW (K := [L.right i,a]) hw).append (hU (K := [L.left i,b]) hu))
    · have hw := clockwise_insert_between S.Ω (L := [L.right s]) (M := []) hlower ha
      have hw' := clockwise_insert_between S.Ω (L := []) (M := [a,L.right r]) hw hb
      exact Or.inr ((hW (K := [b,L.right i,a]) hw').append (hU (K := [L.left i]) hupper))
  have hsides (z : V) (hz : z = L.right i ∨ z = a) :
      z ∈ S.Ω.interval (M.left 1) (M.right 1) ∧
        z ∈ S.Ω.interval (M.right (Fin.last 4)) (M.left (Fin.last 4)) := by
    apply strictMiddleArc_foot_sides M j
    rcases horder with ho | ho
    · have hz' : z ∈ [L.right i,a,L.left i,b] := hz.elim (fun h => h.symm ▸ (by simp)) (fun h => h.symm ▸ (by simp))
      rcases List.mem_append.mp (ho.subset hz') with h | h
      · exact Or.inr h
      · exact Or.inl h
    · have hz' : z ∈ [b,L.right i,a,L.left i] := hz.elim (fun h => h.symm ▸ (by simp)) (fun h => h.symm ▸ (by simp))
      rcases List.mem_append.mp (ho.subset hz') with h | h
      · exact Or.inr h
      · exact Or.inl h
  have avoid {D : Graph V E} {u w : V} (hd : IsBump S D u w) (hu : u = L.right i ∨ u = a)
      (hvD : v ∉ V(D)) (hD : ∀ e, e ≠ 0 → Disjoint V(D) V(M.path e)) :
      ∀ e, Disjoint V(D) V(M.path e) := by
    intro e
    by_cases he : e = 0
    · subst e
      apply M.crossing_disjoint_of_middle_access_after_deletion (by decide) hvM hN hvD
      intro z hz _
      obtain ⟨R, hRle, _, hR⟩ := hd.1.1.exists_subpath hz hd.1.1.left_mem
      obtain ⟨h₁,h₄⟩ := hsides u hu
      exact ⟨⟨u,R,h₁,hRle,hR,(hD 1 (by decide)).mono_left hRle.vertexSet_mono⟩,
        ⟨u,R,h₄,hRle,hR,(hD (Fin.last 4) (by decide)).mono_left hRle.vertexSet_mono⟩⟩
    · exact hD e he
  have hJd := avoid hJb (Or.inl rfl) hvJ hJord'
  have hKd := avoid hKb (Or.inr rfl) hvK hKord'
  apply hno
  rcases horder with ho | ho
  · exact M.obstruction_of_strict_middle_cross_of_bumps j hJb hKb hJK hJd hKd ho
  · have hKrev : IsBump S K b a := ⟨Society.IsOmegaPathWithEnds.symm S hKb.1,hKb.2.trans (pair_comm _ _).subset⟩
    exact M.obstruction_of_strict_middle_cross_of_bumps j hKrev hJb hJK.symm hKd hJd ho

/-- An alternating pair whose feet lie on one closed side of a bump
has an accessible foot strictly on that side on each arm. -/
theorem coterminal_cross_access_in_closed_side
    {B P Q : Graph V E} {l r a b c d : V}
    (hB : IsBump S B l r) (hP : IsBump S P a c) (hQ : IsBump S Q b d)
    (hcoP : IsCoterminalOn B P l r a c) (hcoQ : IsCoterminalOn B Q l r b d)
    (horder : S.Ω.IsClockwiseSeq [a,b,c,d])
    (hside : ({a,b,c,d} : Set V) ⊆ closedSocietyInterval S.Ω l r) :
    ∀ T ∈ ({P,Q} : Set (Graph V E)), ∀ x ∈ V(T), x ∉ V(B) →
      ∃ z R, z ∈ S.Ω.interval l r ∧ R ≤ T ∧ IsGraphPathWithEnds S.G R x z ∧ Disjoint V(R) V(B) := by
  have strict {p q u w : V} (h : S.Ω.IsClockwiseSeq [p,q,u,w]) (hp : p ≠ u)
      (hc : ({p,q,u,w} : Set V) ⊆ closedSocietyInterval S.Ω l r) :
      p ∈ S.Ω.interval l r ∨ u ∈ S.Ω.interval l r := by
    by_contra hn
    have hp' := (hc (by simp : p ∈ ({p,q,u,w} : Set V))).resolve_right (fun hp' => hn (Or.inl hp'))
    have hu' := (hc (by simp : u ∈ ({p,q,u,w} : Set V))).resolve_right (fun hu' => hn (Or.inr hu'))
    have exclude {x : V} (hx : x ∈ S.Ω.interval r l)
        (hx' : x ∈ closedSocietyInterval S.Ω l r) : False := by
      rcases hx' with (rfl | rfl) | hx'
      · exact hx.1.2 (Or.inr rfl)
      · exact hx.1.2 (Or.inl rfl)
      · exact disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hx hx'
    rcases hp' with rfl | rfl <;> rcases hu' with rfl | rfl
    · exact hp rfl
    · have h' : S.Ω.IsClockwiseSeq [p,u,w] := h.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
      have h'': S.Ω.IsClockwiseSeq [u,w,p] := h'.append_comm (L₁ := [p])
      exact exclude (x := w) (S.Ω.mem_interval_of_lt h'' (i₁ := 0) (i₂ := 1) (i₃ := 2)
        (by decide) (by decide) (by simp)) (hc (by simp))
    · exact exclude (x := q) (S.Ω.mem_interval_of_lt h (i₁ := 0) (i₂ := 1) (i₃ := 2)
        (by decide) (by decide) (by simp)) (hc (by simp))
    · exact hp rfl
  have to_foot {D : Graph V E} {p q x : V} (hD : IsGraphPathWithEnds S.G D p q)
      (hco : IsCoterminalOn B D l r p q) (hp : p ∈ S.Ω.interval l r)
      (hx : x ∈ V(D)) (hxB : x ∉ V(B)) :
      ∃ z R, z ∈ S.Ω.interval l r ∧ R ≤ D ∧ IsGraphPathWithEnds S.G R x z ∧ Disjoint V(R) V(B) := by
    have hpB : p ∉ V(B) := fun h => hp.1.2 (hB.2 ⟨h,hp.1.1⟩)
    obtain ⟨R,hRD,hR,hRB⟩ := coterminal_subpath_avoiding_border hD hco hpB hx hxB
    exact ⟨p,R,hp,hRD,hR,hRB⟩
  rintro T (rfl | rfl) x hx hxB
  · rcases strict horder hP.1.2.1 hside with h | h
    · exact to_foot hP.1.1 hcoP h hx hxB
    · exact to_foot hP.1.1.symm (coterminal_swap hcoP) h hx hxB
  · have hOrd' : S.Ω.IsClockwiseSeq [b,c,d,a] := horder.append_comm (L₁ := [a])
    have hside' : ({b,c,d,a} : Set V) ⊆ closedSocietyInterval S.Ω l r := by
      intro z hz
      apply hside
      rcases hz with rfl | rfl | rfl | rfl <;> simp
    rcases strict hOrd' hQ.1.2.1 hside' with h | h
    · exact to_foot hQ.1.1 hcoQ h hx hxB
    · exact to_foot hQ.1.1.symm (coterminal_swap hcoQ) h hx hxB

end Paper2.ExtKNTW18Leaps
