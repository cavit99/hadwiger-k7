import C21.EightVerification
import C21.SharpExample
import C21.SplitException

namespace C21.SmallOrder

open EightCases

private theorem classifyDense (checked : TransitionsValid) (H : SimpleGraph (Fin 8))
    [DecidableRel H.Adj] (dense : 24 ≤ H.edgeFinset.card) :
    ∃ r : Fin 20, weight r + H.edgeFinset.card ≤ 28 ∧ Nonempty (H ≃g shape r) := by
  classical
  let top := (⊤ : SimpleGraph (Fin 8)).edgeFinset
  let F := top \ H.edgeFinset
  have topCount : top.card = 28 := by decide
  have count : F.card + H.edgeFinset.card = 28 := by
    rw [← topCount]
    exact Finset.card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_mono le_top)
  obtain ⟨r,size,⟨e⟩⟩ := classify checked F (by omega)
  have same : without F = H := by
    ext i j
    change i ≠ j ∧ s(i,j) ∉ top \ H.edgeFinset ↔ H.Adj i j
    have present (ne : i ≠ j) : s(i,j) ∈ top := SimpleGraph.mem_edgeFinset.mpr ne
    constructor
    · rintro ⟨ne,ok⟩
      by_contra h
      exact ok (Finset.mem_sdiff.mpr ⟨present ne,fun he => h (SimpleGraph.mem_edgeFinset.mp he)⟩)
    · intro h
      exact ⟨h.ne,fun he => (Finset.mem_sdiff.mp he).2 (SimpleGraph.mem_edgeFinset.mpr h)⟩
  exact ⟨r,by omega,same ▸ ⟨e⟩⟩

theorem eightUpperOfChecks (checked : TransitionsValid) (H : SimpleGraph (Fin 8))
    [DecidableRel H.Adj] (dense : 25 ≤ H.edgeFinset.card) : IsMinor k7minus H := by
  obtain ⟨r,hs,⟨e⟩⟩ := classifyDense checked H (by omega)
  have no14 : r ≠ 14 := by rintro rfl; have := exceptionalWeight.1; omega
  have no19 : r ≠ 19 := by rintro rfl; have := exceptionalWeight.2; omega
  exact (normalModel r no14 no19).trans ⟨Model.ofInjectiveHom e.symm e.symm.injective (fun h => e.symm.map_rel_iff.mpr h)⟩

/-- The edge count alone puts every graph at the sharp threshold on at least
seven vertices. This part of the order bound uses only the complete-graph count. -/
theorem seven_le_order (G : Graph) (lo : 3 ≤ G.n) (dense : 4*G.n ≤ G.edges+7) : 7 ≤ G.n := by
  classical
  obtain ⟨n,H⟩ := G
  change 4*n ≤ H.edgeFinset.card + 7 at dense
  change 3 ≤ n at lo
  change 7 ≤ n
  by_contra small
  have maxEdges := H.card_edgeFinset_le_card_choose_two
  simp only [Fintype.card_fin] at maxEdges
  have slots : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases slots with rfl|rfl|rfl|rfl <;> norm_num [Nat.choose] at maxEdges dense <;> omega

theorem denseSmallOfChecks (checked : TransitionsValid) (G : Graph) (lo : 3 ≤ G.n)
    (hi : G.n ≤ 8) (dense : 4*G.n ≤ G.edges+7) : IsMinor k7minus G.graph := by
  classical
  have bound := seven_le_order G lo dense
  obtain ⟨n,H⟩ := G
  change 7 ≤ n at bound
  change 4*n ≤ H.edgeFinset.card + 7 at dense
  change 3 ≤ n at lo
  change n ≤ 8 at hi
  change IsMinor k7minus H
  by_cases eight : n = 8
  · subst n; exact eightUpperOfChecks checked H (by omega)
  by_cases seven : n = 7
  · subst n
    have count : (⊤ : SimpleGraph (Fin 7)).edgeFinset.card = 21 := by decide
    have all : H = ⊤ := SimpleGraph.edgeFinset_inj.mp
      (Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono le_top) (by omega))
    rw [all]
    exact ⟨Model.ofInjectiveHom id Function.injective_id (fun h => h.1)⟩
  omega

private theorem exceptionalCut : ¬Graph.KConnected 5 ⟨8,shape 14⟩ := by
  let A : Finset (Fin 8) := {0,3}
  let B : Finset (Fin 8) := {1,2}
  let C : Finset (Fin 8) := {4,5,6,7}
  have sep : anticompletePair (shape 14) A B := by unfold anticompletePair; decide
  have cut : ∀ (w : Fin 8), w ∉ A → (∃ a ∈ A, (shape 14).Adj a w) → w ∈ C := by decide
  have sz : C.card = 4 := by decide
  intro high
  have required := high.2 A B (by decide) (by decide) sep
  have sub : vertexBoundary (shape 14) A ⊆ C := by
    intro w hw
    obtain ⟨out,edge⟩ := (mem_vertexBoundary _ _ _).mp hw
    exact cut w out edge
  have le := Finset.card_le_card sub
  change 5 ≤ (vertexBoundary (shape 14) A).card at required
  omega

private def octLabel (i : Fin 8) : Fin 4 × Bool := (⟨i.val/2,by omega⟩,i.val%2 == 1)

private theorem exceptionalIso : Nonempty (shape 19 ≃g crossPolytope) := by
  have inj : ∀ i j, octLabel i = octLabel j → i = j := by decide
  have sur : ∀ x, ∃ i, octLabel i = x := by decide
  refine ⟨{ toEquiv := Equiv.ofBijective octLabel ⟨fun _ _ h => inj _ _ h,sur⟩, map_rel_iff' := ?_ }⟩
  change ∀ {i j : Fin 8}, crossPolytope.Adj (octLabel i) (octLabel j) ↔ (shape 19).Adj i j
  decide

private def side (v : Fin 8) := v == 0 || v == 3

private theorem sideContact : ∀ i j : Fin 8, i.val < 4 → j.val < 4 →
    (shape 14).Adj i j → side i = side j := by decide

private theorem sideSize : ∀ b : Bool, (Finset.univ.filter (fun i : Fin 8 => i.val < 4 ∧ side i = b)).card = 2 := by decide

/-- Four universal vertices separate two disjoint edges. Three bags avoid
the universal vertices, and a universal target among them forces all three
into one of the two-vertex components. -/
theorem fourCycleExcludes : ¬IsMinor k7minus (shape 14) := by
  classical
  rintro ⟨M⟩
  choose rep hrep using M.inhabited
  have inj : Function.Injective rep := fun i j e => M.exclusive (hrep i) (e ▸ hrep j)
  let inside := Finset.univ.filter (fun i : Fin 7 => ∀ x, M.bag i x → x.val < 4)
  let above := Finset.univ.filter (fun x : Fin 8 => 4 ≤ x.val)
  let rest := Finset.univ \ inside
  have reaches (i : {i // i ∈ rest}) : ∃ x : {x // x ∈ above}, M.bag i.val x.val := by
    have no := (Finset.mem_sdiff.mp i.property).2
    by_contra missing
    apply no; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    intro x hx
    by_contra small
    exact missing ⟨⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩,hx⟩
  choose high owned using reaches
  have one : Function.Injective high := by
    intro i j eq
    exact Subtype.ext (M.exclusive (owned i) (eq ▸ owned j))
  have cap := Fintype.card_le_of_injective high one
  simp only [Fintype.card_coe] at cap
  have asz : above.card = 4 := by decide
  have split : rest.card + inside.card = 7 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have three : 3 ≤ inside.card := by omega
  have anchor : ∃ i ∈ inside, i ≠ 0 ∧ i ≠ 1 := by
    by_contra no
    have sub : inside ⊆ ({0,1} : Finset (Fin 7)) := by
      intro i hi
      by_contra miss
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
      exact no ⟨i,hi,miss⟩
    have count := Finset.card_le_card sub
    have two : ({0,1} : Finset (Fin 7)).card = 2 := by decide
    omega
  obtain ⟨a,ha,na,nb⟩ := anchor
  have small {i : Fin 7} (hi : i ∈ inside) {x : Fin 8} (hx : M.bag i x) : x.val < 4 :=
    (Finset.mem_filter.mp hi).2 x hx
  have fixed {i : Fin 7} (hi : i ∈ inside) {x y : Fin 8} (p : Within (shape 14) (M.bag i) x y) :
      side x = side y := by
    induction p with
    | refl => rfl
    | step past edge owner ih => exact ih.trans (sideContact _ _ (small hi past.finish) (small hi owner) edge)
  have common (i : Fin 7) (hi : i ∈ inside) : side (rep i) = side (rep a) := by
    by_cases eq : i = a
    · rw [eq]
    have edge : k7minus.Adj i a := ⟨eq,by
      rintro (⟨_,one⟩|⟨_,zero⟩)
      · exact nb one
      · exact na zero⟩
    obtain ⟨x,y,hx,hy,xy⟩ := M.contact edge
    exact (fixed hi (M.connected (hrep i) hx)).trans
      ((sideContact _ _ (small hi hx) (small ha hy) xy).trans (fixed ha (M.connected hy (hrep a))))
  let cluster := Finset.univ.filter (fun i : Fin 8 => i.val < 4 ∧ side i = side (rep a))
  have embed : inside.image rep ⊆ cluster := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,small hi (hrep i),common i hi⟩
  have upper := Finset.card_le_card embed
  rw [Finset.card_image_of_injective _ inj] at upper
  have two : cluster.card = 2 := sideSize _
  omega

theorem eightFreeIffOfChecks (checked : TransitionsValid) (H : SimpleGraph (Fin 8))
    [DecidableRel H.Adj] (dense : 24 ≤ H.edgeFinset.card) :
    ¬IsMinor k7minus H ↔ Nonempty (H ≃g crossPolytope) ∨ Nonempty (H ≃g shape 14) := by
  obtain ⟨r,_,⟨e⟩⟩ := classifyDense checked H dense
  constructor
  · intro free
    by_cases cycle : r = 14
    · subst r; exact Or.inr ⟨e⟩
    by_cases matched : r = 19
    · subst r; obtain ⟨g⟩ := exceptionalIso; exact Or.inl ⟨e.trans g⟩
    · exact False.elim (free ((normalModel r cycle matched).trans
        ⟨Model.ofInjectiveHom e.symm e.symm.injective (fun h => e.symm.map_rel_iff.mpr h)⟩))
  · rintro (g|g) model
    · obtain ⟨iso⟩ := g
      exact crossPolytopeExcludes (model.trans ⟨Model.ofInjectiveHom iso iso.injective (fun h => iso.map_rel_iff.mpr h)⟩)
    · obtain ⟨iso⟩ := g
      exact fourCycleExcludes (model.trans ⟨Model.ofInjectiveHom iso iso.injective (fun h => iso.map_rel_iff.mpr h)⟩)

/-- Both exceptional sparse complements are explicit. Only the perfect matching
complement can occur in a five-connected host. -/
theorem fiveConnectedEightOfChecks (checked : TransitionsValid) (H : SimpleGraph (Fin 8))
    [DecidableRel H.Adj] (conn : Graph.KConnected 5 ⟨8,H⟩) (dense : 24 ≤ H.edgeFinset.card) :
    IsMinor k7minus H ∨ Nonempty (H ≃g crossPolytope) := by
  obtain ⟨r,_,⟨e⟩⟩ := classifyDense checked H dense
  by_cases fourCycle : r = 14
  · subst r
    exact False.elim (exceptionalCut (SplitException.connectionOfIso (H := ⟨8,shape 14⟩) e.symm conn))
  by_cases matching : r = 19
  · subst r; obtain ⟨iso⟩ := exceptionalIso
    exact Or.inr ⟨e.trans iso⟩
  · exact Or.inl ((normalModel r fourCycle matching).trans
      ⟨Model.ofInjectiveHom e.symm e.symm.injective (fun h => e.symm.map_rel_iff.mpr h)⟩)

/-- The complete small-order base for the sharp 4-bilight upper threshold. -/
theorem denseSmall (G : Graph) (lo : 3 ≤ G.n) (hi : G.n ≤ 8) (dense : 4*G.n ≤ G.edges+7) :
    IsMinor k7minus G.graph := denseSmallOfChecks transitionsValid G lo hi dense

/-- The only eight-vertex minor-free graphs with at least 24 edges are the
complete four-partite graph and the join of a four-clique with two disjoint edges. -/
theorem eightFreeIff (H : SimpleGraph (Fin 8)) [DecidableRel H.Adj] (dense : 24 ≤ H.edgeFinset.card) :
    ¬IsMinor k7minus H ↔ Nonempty (H ≃g crossPolytope) ∨ Nonempty (H ≃g shape 14) :=
  eightFreeIffOfChecks transitionsValid H dense

theorem fiveConnectedEight (H : SimpleGraph (Fin 8)) [DecidableRel H.Adj]
    (conn : Graph.KConnected 5 ⟨8,H⟩) (dense : 24 ≤ H.edgeFinset.card) :
    IsMinor k7minus H ∨ Nonempty (H ≃g crossPolytope) :=
  fiveConnectedEightOfChecks transitionsValid H conn dense

end C21.SmallOrder
