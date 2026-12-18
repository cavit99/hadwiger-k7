import PaperFour.Bundle
import PaperFour.PairFull

namespace PaperFour.OtherSide
open C21 C21.Graph Finset
open scoped Classical
theorem exists_outside_uv (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n)
    (hcut : PaperFour.Cut G T) (hne : u ≠ v) (hu : u ∉ T) (hv : v ∉ T)
    (hW : ∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) :
    ∃ b, b ∉ T ∧ b ≠ u ∧ b ≠ v := by
  have hadj : G.graph.Adj u v := by
    have hpath : Within G.graph (fun z => z ∉ T) u v := (hW v).2 (Or.inr rfl)
    cases hpath with
    | refl => exact absurd rfl hne
    | step q adj _ =>
        cases (hW _).1 q with
        | inl hyu =>
            rw [hyu] at adj
            exact adj
        | inr hyv =>
            rw [hyv] at adj
            exact absurd adj (G.graph.loopless.irrefl v)
  rcases hcut with ⟨A, hAne, hdis, hbnd, b, hbA, hbT⟩
  have hmemT {x : Fin G.n} (hxA : x ∈ A) (hxT : x ∈ T) : False := by
    have hempty : A ∩ T = ∅ := disjoint_iff_inter_eq_empty.mp hdis
    have hx : x ∈ A ∩ T := mem_inter.mpr ⟨hxA, hxT⟩
    rw [hempty] at hx
    simp at hx
  have hnotT {x : Fin G.n} (hxA : x ∈ A) : x ∉ T := fun hxT => hmemT hxA hxT
  have hboundary {x y : Fin G.n} (hxA : x ∉ A) (hyA : y ∈ A)
      (hxy : G.graph.Adj y x) (hxT : x ∉ T) : False := by
    have hxB : x ∈ G.boundary A := by
      rw [PaperFour.Bundle.boundary_mem_iff]
      exact ⟨hxA, y, hyA, hxy⟩
    exact hxT (hbnd hxB)
  by_cases hbu : b = u
  · have huA : u ∉ A := hbu ▸ hbA
    by_cases hAv : ∃ w ∈ A, w ≠ v
    · rcases hAv with ⟨w, hwA, hwv⟩
      have hwu : w ≠ u := by
        intro hwu
        exact huA (hwu ▸ hwA)
      exact ⟨w, hnotT hwA, hwu, hwv⟩
    · have honly : ∀ w ∈ A, w = v := by
        intro w hwA
        by_cases hwv : w = v
        · exact hwv
        · exact absurd ⟨w, hwA, hwv⟩ hAv
      obtain ⟨w, hwA⟩ := hAne
      have hvA : v ∈ A := (honly w hwA) ▸ hwA
      exfalso
      exact hboundary huA hvA hadj.symm hu
  · by_cases hbv : b = v
    · have hvA : v ∉ A := hbv ▸ hbA
      by_cases hAu : ∃ w ∈ A, w ≠ u
      · rcases hAu with ⟨w, hwA, hwu⟩
        have hwv : w ≠ v := by
          intro hwv
          exact hvA (hwv ▸ hwA)
        exact ⟨w, hnotT hwA, hwu, hwv⟩
      · have honly : ∀ w ∈ A, w = u := by
          intro w hwA
          by_cases hwu : w = u
          · exact hwu
          · exact absurd ⟨w, hwA, hwu⟩ hAu
        obtain ⟨w, hwA⟩ := hAne
        have huA : u ∈ A := (honly w hwA) ▸ hwA
        exfalso
        exact hboundary hvA huA hadj hv
    · exact ⟨b, hbT, hbu, hbv⟩
theorem outside_component (G : Graph) (T : Finset (Fin G.n)) (u v b : Fin G.n)
    (hK : KConnected 7 G) (hcard : T.card = 7) (hcut : PaperFour.Cut G T)
    (hb : b ∉ T) (hbu : b ≠ u) (hbv : b ≠ v)
    (hW : ∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) :
    ∃ D : Finset (Fin G.n),
      (∀ x, x ∈ D ↔ Within G.graph (fun z => z ∉ T) b x) ∧
      G.boundary D = T ∧ u ∉ D ∧ v ∉ D ∧ b ∈ D := by
  have hmin : ∀ S : Finset (Fin G.n), S ⊂ T → ¬ PaperFour.Cut G S :=
    fun S hS => PaperFour.Bundle.cut_minimal G T hK hcard S hS
  obtain ⟨D, hmem, hbnd⟩ := PaperFour.Cuts.full_boundary G T hcut hmin b hb
  refine ⟨D, hmem, hbnd, ?_, ?_, (hmem b).mpr (Within.refl hb)⟩
  · intro huD
    rcases (hW b).mp (Within.reverse ((hmem u).mp huD)) with h | h
    · exact hbu h
    · exact hbv h
  · intro hvD
    have hvb : Within G.graph (fun z => z ∉ T) v b :=
      Within.reverse ((hmem v).mp hvD)
    have huv : Within G.graph (fun z => z ∉ T) u v :=
      (hW v).mpr (Or.inr rfl)
    rcases (hW b).mp (Within.trans huv hvb) with h | h
    · exact hbu h
    · exact hbv h
theorem remaining_bag : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n), G.Critical →
    KConnected 7 G → T.card = 7 → PaperFour.Cut G T →
    u ≠ v → u ∉ T → v ∉ T →
    (∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) →
    ∀ t ∈ T, ∃ C : Finset (Fin G.n), t ∈ C ∧ u ∉ C ∧ v ∉ C ∧
      (∀ x ∈ C, x ∈ T → x = t) ∧
      (∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun z => z ∈ C) x y) ∧
      (∀ y ∈ T, ∃ x ∈ C, G.graph.Adj y x) := by
  intro G T u v _ hK hcard hcut hne hu hv hW t ht
  obtain ⟨b, hbT, hbu, hbv⟩ := exists_outside_uv G T u v hcut hne hu hv hW
  obtain ⟨D, hD, hbd, huD, hvD, _⟩ :=
    outside_component G T u v b hK hcard hcut hbT hbu hbv hW
  let C := insert t D
  have htC : t ∈ C := Finset.mem_insert_self t D
  have hsub : ∀ z, z ∈ D → z ∈ C := fun z hz => Finset.mem_insert_of_mem hz
  have hpathD : ∀ p q, p ∈ D → q ∈ D → Within G.graph (fun z => z ∈ C) p q := by
    intro p q hp hq
    have hbp : Within G.graph (fun z => z ∉ T) b p := (hD p).mp hp
    have hbq : Within G.graph (fun z => z ∉ T) b q := (hD q).mp hq
    have hpq : Within G.graph (fun z => z ∉ T) p q :=
      Within.trans (Within.reverse hbp) hbq
    refine Within.mono ?_ (Within.inComponent hpq)
    intro z hz
    exact hsub z ((hD z).mpr (Within.trans hbp hz))
  have htB : t ∈ G.boundary D := by
    rw [hbd]
    exact ht
  rcases PaperFour.Bundle.boundary_mem_iff.mp htB with ⟨_, a, haD, haAdj⟩
  refine ⟨C, htC, ?_, ?_, ?_, ?_, ?_⟩
  · intro huC
    rcases Finset.mem_insert.mp huC with huC | huC
    · rw [huC] at hu
      exact hu ht
    · exact huD huC
  · intro hvC
    rcases Finset.mem_insert.mp hvC with hvC | hvC
    · rw [hvC] at hv
      exact hv ht
    · exact hvD hvC
  · intro x hx hxT
    rcases Finset.mem_insert.mp hx with hx | hx
    · exact hx
    · have hbx : Within G.graph (fun z => z ∉ T) b x := (hD x).mp hx
      have hn := Within.finish hbx
      exact absurd hxT hn
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with hx | hx
    · rcases Finset.mem_insert.mp hy with hy | hy
      · rw [hx, hy]
        exact Within.refl htC
      · rw [hx]
        exact Within.trans
          (Within.step (Within.refl htC) haAdj.symm (hsub a haD))
          (hpathD a y haD hy)
    · rcases Finset.mem_insert.mp hy with hy | hy
      · rw [hy]
        exact Within.step (hpathD x a hx haD) haAdj htC
      · exact hpathD x y hx hy
  · intro y hy
    have hyB : y ∈ G.boundary D := by
      rw [hbd]
      exact hy
    rcases PaperFour.Bundle.boundary_mem_iff.mp hyB with ⟨_, x, hxD, hxy⟩
    exact ⟨x, hsub x hxD, hxy.symm⟩

end PaperFour.OtherSide

#print axioms PaperFour.OtherSide.remaining_bag
