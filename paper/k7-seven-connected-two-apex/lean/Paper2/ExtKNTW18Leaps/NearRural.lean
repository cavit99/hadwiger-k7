module

public import Paper2.ExtKNTW18Leaps.FrameLinkage
import GraphMinor.GM09.Section3c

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

private theorem Leap.frame_contact_has_side_stub {k : ℕ} (L : Leap S k)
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
      (x ∈ A ∨ L.StubSide i (L.right i) (L.left i) x) →
      (y ∈ B ∨ L.StubSide i (L.left i) (L.right i) y) →
      x ∉ V(L.path 0) ∧ y ∉ V(L.path 0))
    (hA : A ⊆ V(L.path 0)) (hB : B ⊆ V(L.path 0))
    {Q : Graph V E} {a b : V}
    (hQ : IsGraphPathWithEnds S.G Q a b) (hv : v ∉ V(Q)) (hQi : Disjoint V(Q) V(L.path i))
    (ha : a ∈ S.Ω.interval (L.right i) (L.left i)) (hb : b ∈ S.Ω.interval (L.left i) (L.right i))
    (ha_side : a ∈ V(L.path 0) → a ∈ A) (hb_side : b ∈ V(L.path 0) → b ∈ B) : False := by
  let X := A ∪ {p | L.StubSide i (L.right i) (L.left i) p}
  let Y := B ∪ {p | L.StubSide i (L.left i) (L.right i) p}
  have boundary_stub {p r s : V} (hp : p ∈ V(Q)) (h : p ∈ S.Ω.interval r s)
      (h₀ : p ∉ V(L.path 0)) : L.StubSide i r s p := by
    obtain ⟨T, hT, hV⟩ := L.jump_stub_at_boundary h.1.1
    refine ⟨T, p, hT, hV ▸ disjoint_singleton_left.mpr h₀, ?_, h⟩
    exact hV ▸ disjoint_singleton_left.mpr (Set.disjoint_left.mp hQi hp)
  have haX : a ∈ X := by
    by_cases h : a ∈ V(L.path 0)
    · exact Or.inl (ha_side h)
    · exact Or.inr (boundary_stub hQ.left_mem ha h)
  have hbY : b ∈ Y := by
    by_cases h : b ∈ V(L.path 0)
    · exact Or.inl (hb_side h)
    · exact Or.inr (boundary_stub hQ.right_mem hb h)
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
        (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)))
    · exact finish ((L.frame_contact_has_side_stub hi hwF hw₀ (Set.disjoint_left.mp hQi hwQ)).elim
        (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h)))
  obtain ⟨hx₀, hy₀⟩ := hsep R x y hR.1 hRi (fun h => hv (hRQ.vertexSet_mono h)) hx hy
  obtain ⟨U, u, hU, hU₀, hUi, hu⟩ := hx.resolve_left (fun h => hx₀ (hA h))
  obtain ⟨W, w, hW, hW₀, hWi, hw⟩ := hy.resolve_left (fun h => hy₀ (hB h))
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

end Paper2.ExtKNTW18Leaps
