import PaperFour.Bundle

namespace PaperFour.SideConnected
open C21 C21.Graph Finset
open scoped Classical
theorem within_compl_T_mem_A {G : Graph} {T A B : Finset (Fin G.n)}
    (hsep : G.Separated A B) (hpart : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    {a x : Fin G.n} (ha : a ∈ A)
    (p : Within G.graph (fun z => z ∉ T) a x) : x ∈ A := by
  have mem_step : ∀ {y z}, G.graph.Adj y z → y ∈ A → z ∉ T → z ∈ A := by
    intro y z adj hy hz
    by_contra hza
    have hzb : z ∈ B := by
      by_contra hnb
      exact hz ((hpart z).mpr ⟨hza, hnb⟩)
    exact hsep.2 y hy z hzb adj
  induction p with
  | refl _ => exact ha
  | step _ adj hz ih => exact mem_step adj ih hz
theorem within_compl_T_outside_B {G : Graph} {T A B : Finset (Fin G.n)}
    (hsep : G.Separated A B) (hpart : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    {a x : Fin G.n} (ha : a ∈ A)
    (p : Within G.graph (fun z => z ∉ T) a x) :
    Within G.graph (fun z => z ∉ B) a x := by
  induction p with
  | refl _ =>
    exact .refl ((Finset.disjoint_left.mp hsep.1) ha)
  | step q e hz ih =>
    exact .step ih e ((Finset.disjoint_left.mp hsep.1)
      (within_compl_T_mem_A hsep hpart ha (q.step e hz)))
theorem reaches_cut_vertex {G : Graph} {T A B : Finset (Fin G.n)}
    (hmin : ∀ S ⊂ T, ¬ PaperFour.Cut G S) (hB : B.Nonempty)
    (hsep : G.Separated A B) (hpart : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    {a : Fin G.n} (ha : a ∈ A) {t : Fin G.n} (ht : t ∈ T) :
    Within G.graph (fun z => z ∉ B) a t := by
  classical
  let D := Finset.univ.filter (fun x => Within G.graph (fun z => z ∉ T) a x)
  have haT : a ∉ T := by
    intro haT
    exact ((hpart a).mp haT).1 ha
  have haD : a ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Within.refl haT⟩
  have hDB : G.boundary D ⊆ T := by
    intro v hv
    rw [PaperFour.Bundle.boundary_mem_iff] at hv
    have hvD : v ∉ D := hv.1
    rcases hv.2 with ⟨w, hwD, hwadj⟩
    have hw : Within G.graph (fun z => z ∉ T) a w := (Finset.mem_filter.mp hwD).2
    have hwA : w ∈ A := within_compl_T_mem_A hsep hpart ha hw
    have hvB : v ∉ B := by
      intro hvB
      exact hsep.2 w hwA v hvB hwadj
    have hvA : v ∉ A := by
      intro hvA
      have hvT : v ∉ T := by
        intro hvT
        exact ((hpart v).mp hvT).1 hvA
      exact hvD (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Within.step hw hwadj hvT⟩)
    exact (hpart v).mpr ⟨hvA, hvB⟩
  have htB : t ∉ B := ((hpart t).mp ht).2
  have htouch : ∃ w ∈ D, G.graph.Adj w t := by
    by_contra hnone
    have hne : T.erase t ≠ T := by
      intro hEq
      have htE : t ∈ T.erase t := by
        rw [hEq]
        exact ht
      exact (Finset.mem_erase.mp htE).1 rfl
    have hsub : T.erase t ⊂ T := by
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.erase_subset t T, hne⟩
    have hcut : PaperFour.Cut G (T.erase t) := by
      refine ⟨D, ⟨a, haD⟩, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hxD hxE
        exact Within.finish (Finset.mem_filter.mp hxD).2 (Finset.mem_of_mem_erase hxE)
      · intro v hv
        have hvT : v ∈ T := hDB hv
        have hneq : v ≠ t := by
          intro hvt
          rw [hvt] at hv
          rw [PaperFour.Bundle.boundary_mem_iff] at hv
          rcases hv.2 with ⟨w, hwD, hwadj⟩
          exact hnone ⟨w, hwD, hwadj⟩
        exact Finset.mem_erase.mpr ⟨hneq, hvT⟩
      · obtain ⟨b, hbB⟩ := hB
        refine ⟨b, ?_, ?_⟩
        · intro hbD
          have hbA : b ∈ A :=
            within_compl_T_mem_A hsep hpart ha (Finset.mem_filter.mp hbD).2
          exact (Finset.disjoint_left.mp hsep.1) hbA hbB
        · intro hbE
          exact ((hpart b).mp (Finset.mem_of_mem_erase hbE)).2 hbB
    exact hmin (T.erase t) hsub hcut
  rcases htouch with ⟨w, hwD, hwadj⟩
  exact Within.step (within_compl_T_outside_B hsep hpart ha (Finset.mem_filter.mp hwD).2)
    hwadj htB
theorem side_connected : ∀ (G : Graph) (T A B : Finset (Fin G.n)), PaperFour.Cut G T →
    (∀ S ⊂ T, ¬ PaperFour.Cut G S) → T.Nonempty → A.Nonempty → B.Nonempty →
    G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) →
    ∀ x ∉ B, ∀ y ∉ B, Within G.graph (fun z => z ∉ B) x y := by
  intro G T A B _ hmin hT hA hB hsep hpart x hx y hy
  obtain ⟨a, ha⟩ := hA
  obtain ⟨t, ht⟩ := hT
  have hreach : ∀ z, z ∉ B → Within G.graph (fun w => w ∉ B) z t := by
    intro z hz
    by_cases hzA : z ∈ A
    · exact reaches_cut_vertex hmin hB hsep hpart hzA ht
    · have hzt : z ∈ T := (hpart z).mpr ⟨hzA, hz⟩
      exact Within.trans (Within.reverse (reaches_cut_vertex hmin hB hsep hpart ha hzt))
        (reaches_cut_vertex hmin hB hsep hpart ha ht)
  exact Within.trans (hreach x hx) (Within.reverse (hreach y hy))

end PaperFour.SideConnected

#print axioms PaperFour.SideConnected.side_connected
