import PaperFour.TransportSupport
import PaperFour.PackingRanges
import PaperFour.PackingFixed

namespace PaperFour.TransportPaths
open C21 C21.Graph Finset
open scoped Classical
private theorem transport_walk_from_start {V : Type*} {H : SimpleGraph V}
    {a b : V} (p : H.Walk a b) (B : V → Prop)
    (hB : ∀ x ∈ p.support, B x) :
    ∀ x ∈ p.support, Within H B a x := by
  revert hB
  induction p with
  | @nil a =>
      intro hB x hx
      have he : x = a := by simpa [SimpleGraph.Walk.support] using hx
      rw [he]
      exact Within.refl (hB a (by simp [SimpleGraph.Walk.support]))
  | @cons a c b e p ih =>
      intro hB x hx
      have ha : B a := hB a (by simp [SimpleGraph.Walk.support])
      have hp : ∀ y ∈ p.support, B y := by
        intro y hy
        exact hB y (List.mem_cons_of_mem _ hy)
      have hc : B c := hp c (by
        first
        | exact SimpleGraph.Walk.start_mem_support p
        | cases p <;> simp [SimpleGraph.Walk.support])
      change x ∈ a :: p.support at hx
      rcases List.mem_cons.mp hx with he | hx
      · rw [he]
        exact Within.refl ha
      · have hac : Within H B a c := Within.step (Within.refl ha) e hc
        exact hac.trans (ih hp x hx)

theorem transport_paths : ∀ (G : Graph) (A E : Finset (Fin G.n)), E ⊆ A → (G.boundary A).card = 7 → (G.boundary E).card = 7 → KConnected 7 G → ∃ (t s : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n)), Function.Injective t ∧ Function.Injective s ∧ (∀ x, x ∈ G.boundary A ↔ ∃ i, t i = x) ∧ (∀ x, x ∈ G.boundary E ↔ ∃ i, s i = x) ∧ (∀ i, t i ∈ M i ∧ s i ∈ M i ∧ M i ⊆ insert (t i) (A \ E)) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ (∀ i, t i ∈ G.boundary E → M i = {t i}) := by
  intro G A E hEA hA hE hG
  obtain ⟨P, htrim⟩ :=
    PaperFour.TransportMenger.transport_menger G A E hEA hA hE hG
  have hranges :=
    PaperFour.PackingRanges.packing_ranges G (A \ E ∪ G.boundary A)
      (G.boundary A) (G.boundary E) 7 G.graph P hA hE
  have hfixed :=
    PaperFour.PackingFixed.packing_fixed G (A \ E ∪ G.boundary A)
      (G.boundary A) (G.boundary E) 7 G.graph P hA hE htrim
  have hsupport :=
    PaperFour.TransportSupport.transport_support G A E hEA hA hE P htrim
  let t : Fin 7 → Fin G.n := fun i => (P.route i).start
  let s : Fin 7 → Fin G.n := fun i => (P.route i).finish
  let M : Fin 7 → Finset (Fin G.n) := fun i =>
    if t i ∈ G.boundary E then {t i} else (P.route i).walk.support.toFinset
  have hstart (i : Fin 7) : t i ∈ (P.route i).walk.support := by
    change (P.route i).start ∈ (P.route i).walk.support
    first
    | exact SimpleGraph.Walk.start_mem_support _
    | simp
  have hfinish (i : Fin 7) : s i ∈ (P.route i).walk.support := by
    change (P.route i).finish ∈ (P.route i).walk.support
    first
    | exact SimpleGraph.Walk.end_mem_support _
    | simp
  have hends (i : Fin 7) : t i ∈ M i ∧ s i ∈ M i := by
    by_cases hi : t i ∈ G.boundary E
    · have he : t i = s i := (hfixed i).2 hi
      rw [← he]
      simp [M, hi]
    · simpa only [M, if_neg hi, List.mem_toFinset] using
        And.intro (hstart i) (hfinish i)
  have hmem (i : Fin 7) (x : Fin G.n) (hx : x ∈ M i) :
      x ∈ (P.route i).walk.support := by
    by_cases hi : t i ∈ G.boundary E
    · have he : x = t i := by
        simpa only [M, if_pos hi, Finset.mem_singleton] using hx
      rw [he]
      exact hstart i
    · simpa only [M, if_neg hi, List.mem_toFinset] using hx
  have hexclusive (i j : Fin 7) (x : Fin G.n) (hx : x ∈ M i) (hy : x ∈ M j) :
      i = j :=
    P.exclusive i j x (hmem i x hx) (hmem j x hy)
  refine ⟨t, s, M, ?_, ?_, hranges.1, hranges.2, ?_, ?_, ?_, ?_⟩
  · intro i j he
    exact hexclusive i j (t i) (hends i).1 (he ▸ (hends j).1)
  · intro i j he
    exact hexclusive i j (s i) (hends i).2 (he ▸ (hends j).2)
  · intro i
    refine ⟨(hends i).1, (hends i).2, ?_⟩
    by_cases hi : t i ∈ G.boundary E
    · intro x hx
      have he : x = t i := by
        simpa only [M, if_pos hi, Finset.mem_singleton] using hx
      rw [he]
      exact Finset.mem_insert_self _ _
    · simpa only [M, if_neg hi] using hsupport i
  · intro i j hij
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact hij (hexclusive i j x hx hy)
  · intro i u hu v hv
    have hreach : ∀ x ∈ M i, Within G.graph (fun z => z ∈ M i) (t i) x := by
      intro x hx
      by_cases hi : t i ∈ G.boundary E
      · have he : x = t i := by
          simpa only [M, if_pos hi, Finset.mem_singleton] using hx
        rw [he]
        exact Within.refl (hends i).1
      · refine transport_walk_from_start (P.route i).walk
          (fun z => z ∈ M i) ?_ x (hmem i x hx)
        intro y hy
        simpa only [M, if_neg hi, List.mem_toFinset] using hy
    exact Within.trans (Within.reverse (hreach u hu)) (hreach v hv)
  · intro i hi
    simp only [M, if_pos hi]

end PaperFour.TransportPaths

#print axioms PaperFour.TransportPaths.transport_paths
