module

public import Paper2.HighTangle.DrawnAnnularCross
public import Paper2.HighTangle.WheelForkTemplate

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- A clean planted copy of the wheel and fork yields a seven-clique minor
when the two outside paths cross at its original four feet. -/
theorem k7_minor_of_clean_wheelFork
    (S : TemplateSubdivision wheelForkTemplate G) (I : Set V) (apex : Fin 2 ↪ V)
    (hout : ∀ a, apex a ∉ S.support)
    (hroot : ∀ i a, G.Adj (apex a) (S.vertex (wheelForkLeaf i a)))
    (hsite : S.support ⊆ I ∪ range (S.vertex ∘ wheelForkFoot))
    (P : G.Walk (S.vertex (wheelForkFoot 0)) (S.vertex (wheelForkFoot 2)))
    (Q : G.Walk (S.vertex (wheelForkFoot 1)) (S.vertex (wheelForkFoot 3)))
    (hP : P.IsPath) (hQ : Q.IsPath)
    (hPo : Disjoint {v | v ∈ P.support} (I ∪ range apex))
    (hQo : Disjoint {v | v ∈ Q.support} (I ∪ range apex))
    (hPQ : Disjoint {v | v ∈ P.support} {v | v ∈ Q.support}) :
    HasK7Minor G := by
  classical
  obtain ⟨B, hconn, hdis, hB, hleaf, hfoot, hbody⟩ := S.wheelFork_bags
  let foot (i : Fin 4) := S.vertex (wheelForkFoot i)
  have forbids₁ : ∀ z ∈ P.support, z ≠ foot 0 → z ≠ foot 2 → z ∉ S.support := by
    intro z hz h₀ h₂ hs
    rcases hsite hs with hi | ⟨i, rfl⟩
    · exact Set.disjoint_left.1 hPo hz (Or.inl hi)
    · fin_cases i
      · exact h₀ rfl
      · exact Set.disjoint_left.1 hPQ hz Q.start_mem_support
      · exact h₂ rfl
      · exact Set.disjoint_left.1 hPQ hz Q.end_mem_support
  have forbids₂ : ∀ z ∈ Q.support, z ≠ foot 1 → z ≠ foot 3 → z ∉ S.support := by
    intro z hz h₁ h₃ hs
    rcases hsite hs with hi | ⟨i, rfl⟩
    · exact Set.disjoint_left.1 hQo hz (Or.inl hi)
    · fin_cases i
      · exact Set.disjoint_left.1 hPQ P.start_mem_support hz
      · exact h₁ rfl
      · exact Set.disjoint_left.1 hPQ P.end_mem_support hz
      · exact h₃ rfl
  let leaf (a : Fin 2) : V := S.vertex (wheelForkLeaf 5 a)
  obtain ⟨branch⟩ := (hconn 5).preconnected
    (⟨leaf 0, hleaf 5 0⟩ : B 5) ⟨leaf 1, hleaf 5 1⟩
  let branch₀ := branch.map (⟨Subtype.val, fun h => h⟩ : G.induce (B 5) →g G)
  let full := ((hroot 5 0).toWalk.append branch₀).concat (hroot 5 1).symm
  let fork := full.toPath
  have fork_private : ∀ z ∈ (fork : G.Walk (apex 0) (apex 1)).support,
      z ≠ apex 0 → z ≠ apex 1 → z ∈ B 5 := by
    intro z hz h₀ h₁
    have hf := full.support_toPath_subset_support hz
    change z ∈ (((hroot 5 0).toWalk.append branch₀).concat (hroot 5 1).symm).support at hf
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hf
    have hf := hf.resolve_right h₁
    rw [Walk.mem_support_append_iff] at hf
    rcases hf with hf | hf
    · change z ∈ [apex 0, leaf 0] at hf
      exact (List.mem_cons.1 hf).elim (fun hz => (h₀ hz).elim)
        (fun hz => (List.mem_singleton.1 hz).symm ▸ hleaf 5 0)
    · rw [show branch₀.support = branch.support.map Subtype.val from Walk.support_map ..] at hf
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hf
      exact w.2
  let bodyIndex {i : Fin 7} (hi : i.val < 5) : Fin 6 := ⟨i.val, by omega⟩
  let apexIndex {i : Fin 7} (_ : ¬ i.val < 5) : Fin 2 := ⟨i.val - 5, by omega⟩
  let bag (i : Fin 7) : Set V :=
    if hi : i.val < 5 then B (bodyIndex hi) else {apex (apexIndex hi)}
  have hb {i : Fin 7} (hi : i.val < 5) : bag i = B (bodyIndex hi) := dite_eq_left hi
  have ha {i : Fin 7} (hi : ¬ i.val < 5) : bag i = {apex (apexIndex hi)} := dite_eq_right hi
  have hbodyCast {i : Fin 7} (hi : i.val < 5) : (bodyIndex hi).castSucc = i := Fin.ext rfl
  have hnotFork {i : Fin 7} (hi : i.val < 5) : bodyIndex hi ≠ 5 := by
    intro h
    have h' : i.val = 5 := congrArg Fin.val h
    omega
  let M : MinorModel wheelWithApices G := {
    bag := bag
    connected := fun i => by
      by_cases hi : i.val < 5
      · rw [hb hi]
        exact hconn _
      · rw [ha hi]
        refine (connected_iff_exists_forall_reachable _).2 ⟨⟨_, rfl⟩, ?_⟩
        rintro ⟨z, hz⟩
        obtain rfl : z = apex (apexIndex hi) := hz
        exact Reachable.rfl
    disjoint := by
      intro i j hij
      by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
      · rw [hb hi, hb hj]
        exact hdis (fun h => hij ((hbodyCast hi).symm.trans
          ((congrArg Fin.castSucc h).trans (hbodyCast hj))))
      · rw [hb hi, ha hj]
        exact Set.disjoint_left.2 fun z hz hz' =>
          hout _ ((show z = apex (apexIndex hj) from hz') ▸ hB _ hz)
      · rw [ha hi, hb hj]
        exact Set.disjoint_left.2 fun z hz hz' =>
          hout _ ((show z = apex (apexIndex hi) from hz) ▸ hB _ hz')
      · rw [ha hi, ha hj]
        apply Set.disjoint_left.2
        intro z hz hz'
        apply hij
        apply Fin.ext
        have h := congrArg Fin.val (apex.injective
          ((show z = apex (apexIndex hi) from hz).symm.trans (show z = apex (apexIndex hj) from hz')))
        change i.val - 5 = j.val - 5 at h
        omega
    contact := by
      intro i j hij
      by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
      · rw [hb hi, hb hj]
        exact hbody _ _ (hnotFork hi) (hnotFork hj)
          (by simpa only [hbodyCast hi, hbodyCast hj] using hij)
      · rw [hb hi, ha hj]
        exact ⟨_, hleaf (bodyIndex hi) (apexIndex hj), _, rfl, (hroot _ _).symm⟩
      · rw [ha hi, hb hj]
        exact ⟨_, rfl, _, hleaf (bodyIndex hj) (apexIndex hi), hroot _ _⟩
      · exfalso
        have hne := hij.ne
        have hi' : i.val = 5 ∨ i.val = 6 := by omega
        have hj' : j.val = 5 ∨ j.val = 6 := by omega
        rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj'
        · exact hne (Fin.ext (hi'.trans hj'.symm))
        · exact hij.2 ⟨2, Or.inl ⟨Fin.ext hi', Fin.ext hj'⟩⟩
        · exact hij.2 ⟨2, Or.inr ⟨Fin.ext hi', Fin.ext hj'⟩⟩
        · exact hne (Fin.ext (hi'.trans hj'.symm)) }
  let start : Fin 3 → V := ![foot 0, foot 1, apex 0]
  let finish : Fin 3 → V := ![foot 2, foot 3, apex 1]
  let paths : ∀ i, G.Walk (start i) (finish i) :=
    Fin.cases P (Fin.cases Q (fun j => (Fin.eq_zero j).symm ▸ fork.val))
  refine k7_minor_of_wheel_and_cross M start finish paths ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact hP
    · exact hQ
    · exact fork.property
  · intro i
    fin_cases i
    · change foot 0 ∈ bag 0
      rw [hb (i := 0) (by decide)]
      exact hfoot 0
    · change foot 1 ∈ bag 1
      rw [hb (i := 1) (by decide)]
      exact hfoot 1
    · change apex 0 ∈ bag 5
      exact (ha (i := 5) (by decide)).symm ▸ (show apex 0 ∈ ({apex 0} : Set V) from rfl)
  · intro i
    fin_cases i
    · change foot 2 ∈ bag 2
      rw [hb (i := 2) (by decide)]
      exact hfoot 2
    · change foot 3 ∈ bag 3
      rw [hb (i := 3) (by decide)]
      exact hfoot 3
    · change apex 1 ∈ bag 6
      exact (ha (i := 6) (by decide)).symm ▸ (show apex 1 ∈ ({apex 1} : Set V) from rfl)
  · intro i j
    apply Set.disjoint_left.2
    rintro z ⟨hz, hs, ht⟩ hbag
    have inBody (hj : j.val < 5) : z ∈ B (bodyIndex hj) := hb hj ▸ hbag
    have isApex (hj : ¬ j.val < 5) : z = apex (apexIndex hj) :=
      show z ∈ ({apex (apexIndex hj)} : Set V) from ha hj ▸ hbag
    fin_cases i
    · by_cases hj : j.val < 5
      · exact forbids₁ z hz hs ht (hB _ (inBody hj))
      · exact Set.disjoint_left.1 hPo hz (Or.inr ⟨_, (isApex hj).symm⟩)
    · by_cases hj : j.val < 5
      · exact forbids₂ z hz hs ht (hB _ (inBody hj))
      · exact Set.disjoint_left.1 hQo hz (Or.inr ⟨_, (isApex hj).symm⟩)
    · have hf := fork_private z hz hs ht
      by_cases hj : j.val < 5
      · exact Set.disjoint_left.1 (hdis (hnotFork hj).symm) hf (inBody hj)
      · exact hout _ ((isApex hj) ▸ hB 5 hf)
  · intro i j hij
    apply Set.disjoint_left.2
    rintro z ⟨hz, hs, ht⟩ ⟨hz', hs', ht'⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Set.disjoint_left.1 hPQ hz hz'
    · exact forbids₁ z hz hs ht (hB 5 (fork_private z hz' hs' ht'))
    · exact Set.disjoint_left.1 hPQ hz' hz
    · exact (hij rfl).elim
    · exact forbids₂ z hz hs ht (hB 5 (fork_private z hz' hs' ht'))
    · exact forbids₁ z hz' hs' ht' (hB 5 (fork_private z hz hs ht))
    · exact forbids₂ z hz' hs' ht' (hB 5 (fork_private z hz hs ht))
    · exact (hij rfl).elim

end Paper2.HighTangle
