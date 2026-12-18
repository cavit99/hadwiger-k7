import PaperFour.FiveRootForestPacking
import PaperFour.RootSupport
import PaperFour.RootSingletons
import PaperFour.ModelToRooted

namespace PaperFour.CTenFourCompletionFromForestPaths
open C21 C21.Graph Finset
open scoped Classical
private theorem cten_reindex_model {U W V : Type} {G : SimpleGraph V}
    (M : Model (⊤ : SimpleGraph U) G) (s : W → U)
    (hs : Function.Injective s) :
    ∃ N : Model (⊤ : SimpleGraph W) G,
      ∀ i x, N.bag i x ↔ M.bag (s i) x := by
  have hsne : ∀ {i j : W}, i ≠ j → s i ≠ s j :=
    fun h e => h (hs e)
  have hsadj : ∀ {i j : W}, (⊤ : SimpleGraph W).Adj i j →
      (⊤ : SimpleGraph U).Adj (s i) (s j) := by
    intro i j h
    change i ≠ j at h
    change s i ≠ s j
    exact hsne h
  let N : Model (⊤ : SimpleGraph W) G := by
    apply Model.mk (bag := fun i => M.bag (s i))
    all_goals
      cases M
      dsimp only
      first
      | solve_by_elim
      | intros
        first
        | solve_by_elim (config := { maxDepth := 8 })
        | apply hs
          solve_by_elim (config := { maxDepth := 8 })
        | aesop
  exact ⟨N, fun _ _ => Iff.rfl⟩

theorem cten_four_completion_from_forest_paths : ∀ (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (g : Fin G.n → Fin 6), Function.Injective t → (∀ z : Fin G.n, z ∈ T ↔ ∃ i : Fin 7, t i = z) → Disjoint A T → let E := ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)); (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ i = 0 ∧ j = 4)) → (∀ e ∈ E, [0,4,e.1,e.2].Nodup → Within G.graph (fun z => z ∈ A ∪ T ∧ (g z = g (t e.1) ∨ g z = g (t e.2))) (t e.1) (t e.2)) → ∃ X : Fin 7 → Finset (Fin G.n), (∀ i : Fin 7, t i ∈ X i ∧ X i ⊆ insert (t i) A) ∧ (∀ i j : Fin 7, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i : Fin 7, ∀ u ∈ X i, ∀ v ∈ X i, Within G.graph (fun z => z ∈ X i) u v) ∧ (∀ i j : Fin 7, i ≠ j → i ∉ ({0,4} : Finset (Fin 7)) → j ∉ ({0,4} : Finset (Fin 7)) → ¬ G.graph.Adj (t i) (t j) → ∃ u ∈ X i, ∃ v ∈ X j, G.graph.Adj u v) := by
  intro G A T t g ht hT hAT E hE hg hp
  classical
  let R : Finset (Fin 7) := {1, 2, 3, 5, 6}
  let r : Fin 5 → Fin 7 := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 5
    | 2 => 1
    | 3 => 6
    | _ => 2
  let q : Fin 7 → Fin 5 := fun i =>
    match i.val with
    | 3 => 0
    | 5 => 1
    | 1 => 2
    | 6 => 3
    | _ => 4
  let p : Fin 5 → Option (Fin 5) := fun i =>
    match i.val with
    | 0 => none
    | 1 => some 0
    | 2 => some 1
    | 3 => some 2
    | _ => some 3
  have hrR : ∀ i : Fin 5, r i ∈ R := by
    dsimp only [r, R]
    decide
  have hqr : ∀ i : Fin 5, q (r i) = i := by
    dsimp only [q, r]
    decide
  have hrq : ∀ i : Fin 7, i ∈ R → r (q i) = i := by
    dsimp only [r, q, R]
    decide
  have hrinj : Function.Injective r := by
    intro i j h
    exact (hqr i).symm.trans ((congrArg q h).trans (hqr j))
  have hR : ∀ i : Fin 7, i ∈ R ↔ i ∉ ({0,4} : Finset (Fin 7)) := by
    dsimp only [R]
    decide
  have hcover : ∀ i : Fin 7, i ∈ R ∨ i = 0 ∨ i = 4 := by
    dsimp only [R]
    decide
  have h0 : (0 : Fin 7) ∉ R := by
    dsimp only [R]
    decide
  have h4 : (4 : Fin 7) ∉ R := by
    dsimp only [R]
    decide
  have hcolour (i j : Fin 7) (hi : i ∈ R) (h : g (t i) = g (t j)) : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · have he := ((hg i j hij).1 h).1
      exact (h0 (by simpa only [he] using hi)).elim
    · exact hij
    · have he := ((hg j i hij).1 h.symm).2
      exact (h4 (by simpa only [he] using hi)).elim
  have hav (i : Fin 7) (hi : i ∈ R) : g (t i) ≠ g (t 0) := by
    intro h
    have he := hcolour i 0 hi h
    exact h0 (by simpa only [he] using hi)
  have h04 : g (t 0) = g (t 4) := (hg 0 4 (by decide)).2 ⟨rfl, rfl⟩
  let H := (A ∪ T).filter (fun z => g z ≠ g (t 0))
  have hroot (i : Fin 5) : t (r i) ∈ H :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_union.mpr (Or.inr ((hT _).2 ⟨r i, rfl⟩)), hav (r i) (hrR i)⟩
  have hsupp (x : Fin G.n) (hx : x ∈ H) : x ∈ A ∪ image t R := by
    change x ∈ (A ∪ T).filter (fun z => g z ≠ g (t 0)) at hx
    obtain ⟨hxAT, hxc⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_union.mp hxAT with hxa | hxt
    · exact Finset.mem_union.mpr (Or.inl hxa)
    · obtain ⟨j, hj⟩ := (hT x).1 hxt
      have hjR : j ∈ R := by
        rcases hcover j with h | h | h
        · exact h
        · exact (hxc (by rw [← hj, h])).elim
        · exact (hxc (by rw [← hj, h]; exact h04.symm)).elim
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j, hjR, hj⟩))
  have hpar : ∀ i j : Fin 5, p j = some i → i < j := by
    dsimp only [p]
    decide
  have hforest : ∀ i j : Fin 5, i < j →
      ((r i, r j) ∈ E ∨ (r j, r i) ∈ E) → p j = some i := by
    dsimp only [r, p, E]
    decide
  have hpath : ∀ i j : Fin 5, p j = some i →
      ((r i, r j) ∈ E ∧ ([0,4,r i,r j] : List (Fin 7)).Nodup) ∨
      ((r j, r i) ∈ E ∧ ([0,4,r j,r i] : List (Fin 7)).Nodup) := by
    dsimp only [r, p, E]
    decide
  have hnarrow (i j : Fin 5)
      (w : Within G.graph
        (fun z => z ∈ A ∪ T ∧ (g z = g (t (r i)) ∨ g z = g (t (r j))))
        (t (r i)) (t (r j))) :
      Within G.graph
        (fun z => z ∈ H ∧ (g z = g (t (r i)) ∨ g z = g (t (r j))))
        (t (r i)) (t (r j)) := by
    refine Within.mono (fun z hz => ?_) w
    refine ⟨Finset.mem_filter.mpr ⟨hz.1, ?_⟩, hz.2⟩
    intro he
    rcases hz.2 with hi | hj
    · exact hav (r i) (hrR i) (hi.symm.trans he)
    · exact hav (r j) (hrR j) (hj.symm.trans he)
  have hmissing (i j : Fin 5) (hij : i < j)
      (h : ¬ G.graph.Adj (t (r i)) (t (r j))) : p j = some i := by
    apply hforest i j hij
    have hn : r i ≠ r j := fun he => (ne_of_lt hij) (hrinj he)
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact Or.inl ((hE _ _).2 ⟨hlt, h⟩)
    · exact Or.inr ((hE _ _).2 ⟨hgt, fun ha => h ha.symm⟩)
  have hwithin (i j : Fin 5) (hij : p j = some i) :
      Within G.graph
        (fun z => z ∈ H ∧ (g z = g (t (r i)) ∨ g z = g (t (r j))))
        (t (r i)) (t (r j)) := by
    rcases hpath i j hij with ⟨he, hd⟩ | ⟨he, hd⟩
    · exact hnarrow i j (hp (r i, r j) he hd)
    · exact Within.mono (fun _ hz => ⟨hz.1, hz.2.elim Or.inr Or.inl⟩)
        (hnarrow j i (hp (r j, r i) he hd)).reverse
  have hgInj : Function.Injective (fun i : Fin 5 => g (t (r i))) := by
    intro i j h
    exact hrinj (hcolour (r i) (r j) (hrR i) h)
  obtain ⟨M, hm, hM⟩ :=
    PaperFour.FiveRootForestPacking.five_root_forest_packing G H
      (fun i => t (r i)) g p (ht.comp hrinj) hroot hgInj hpar hmissing hwithin
  let s : ↥R → Fin 5 := fun i => q i.val
  have hs : Function.Injective s := by
    intro i j hij
    apply Subtype.ext
    exact (hrq i.val i.property).symm.trans
      ((congrArg r hij).trans (hrq j.val j.property))
  obtain ⟨N, hN⟩ := cten_reindex_model M s hs
  have hnroot (i : ↥R) : N.bag i (t i.val) := by
    apply (hN i (t i.val)).2
    change M.bag (q i.val) (t i.val)
    simpa only [hrq i.val i.property] using hm (q i.val)
  have hnsupp (i : ↥R) (x : Fin G.n) (hx : N.bag i x) : x ∈ A ∪ image t R :=
    hsupp x (hM (s i) x ((hN i x).1 hx))
  have htA (i : Fin 7) : t i ∉ A := by
    intro hi
    exact Finset.disjoint_left.mp hAT hi ((hT _).2 ⟨i, rfl⟩)
  obtain ⟨X, hX, hd, hc, he⟩ :=
    PaperFour.ModelToRooted.model_to_rooted G t A R ht htA N hnroot hnsupp
  refine ⟨X, hX, hd, hc, ?_⟩
  intro i j hij hi hj _
  exact he i j hij (Or.inr ⟨(hR i).2 hi, (hR j).2 hj⟩)

end PaperFour.CTenFourCompletionFromForestPaths

#print axioms PaperFour.CTenFourCompletionFromForestPaths.cten_four_completion_from_forest_paths
