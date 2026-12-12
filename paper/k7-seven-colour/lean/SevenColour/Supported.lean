import SevenColour.SectionTwo
import C21.Restriction

/-! Apply the extremal bound after packing the surviving names. -/
namespace SevenColour
open C21 C21.Graph C21.Graph.BilightGlobal Finset

variable {P : Graph} {U : Finset (Fin P.n)}

def Supported (P : Graph) (U : Finset (Fin P.n)) : Prop :=
  ∀ ⦃x y⦄, P.graph.Adj x y → x ∈ U

theorem Supported.count (s : Supported P U) : (restriction P U).edges = P.edges := by
  have eq := restriction_count (G := P) Uᶜ
  rw [compl_compl] at eq
  have empty : incidentEdges P.graph Uᶜ = ∅ := by
    ext e
    simp only [not_mem_empty,iff_false]
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro m
      obtain ⟨adj,v,hv,ends⟩ := (mem_incidentEdges _ _ _).mp m
      rcases Sym2.mem_iff.mp ends with rfl | rfl
      · exact mem_compl.mp hv (s adj)
      exact mem_compl.mp hv (s adj.symm)
  change _ + (incidentEdges P.graph Uᶜ).card = _ at eq
  simpa [empty] using eq

theorem Supported.bound (s : Supported P U) (me : MaderEdgeBound)
    (free : ¬ IsMinor K7 P.graph) (size : 7 ≤ U.card) :
    P.edges + 15 ≤ 5 * U.card := by
  rw [← s.count]
  exact me (restriction P U) size (fun m => free (IsMinor.trans m (restriction_minor U)))

/-- Edge contraction at equality in the extremal bound. -/
theorem tight_triangles (me : MaderEdgeBound) (free : ¬ IsMinor K7 P.graph)
    (size : 8 ≤ P.n) (conn : KConnected 1 P) (tight : P.edges + 15 = 5 * P.n)
    {x y : Fin P.n} (e : P.graph.Adj x y) :
    4 ≤ P.trianglesOn x y := by
  obtain ⟨H,n,m,_,count⟩ := contractEdge (k := 0) e conn
  have bound := me H (by omega) (fun h => free (IsMinor.trans h m))
  omega

#print axioms Supported.bound
#print axioms tight_triangles

private theorem part_estimate (me : MaderEdgeBound) (free : ¬ IsMinor K7 P.graph)
    (S : Finset (Fin P.n)) :
    (7 ≤ S.card ∧ (restrictTo P S).edges + 15 ≤ 5*S.card) ∨
      (restrictTo P S).edges ≤ 3*S.card := by
  classical
  let J := restrictTo P S
  by_cases large : 7 ≤ S.card
  · left
    have minor : IsMinor J.graph P.graph :=
      ⟨Model.ofInjectiveHom id Function.injective_id (fun h => h.1)⟩
    have s : Supported J S := fun _ _ h => h.2.1
    exact ⟨large,s.bound me (fun h => free (IsMinor.trans h minor)) large⟩
  right
  have hand (L : Graph) : (∑ x : Fin L.n, L.deg x) = 2 * L.edges :=
    L.graph.sum_degrees_eq_twice_card_edges
  have le (x : Fin P.n) (_ : x ∈ univ) : J.deg x ≤ if x ∈ S then 6 else 0 := by
    rw [← card_neighbours]
    split
    · have sub : J.neighbours x ⊆ S := fun _ m => ((mem_neighbours _ _ _).mp m).2.2
      exact (card_le_card sub).trans (by omega)
    · rename_i out
      have empty : J.neighbours x = ∅ := by
        ext v
        simp only [not_mem_empty,iff_false]
        exact fun m => out ((mem_neighbours _ _ _).mp m).2.1
      simp [empty]
  have count := sum_le_sum le
  have eq : univ.filter (· ∈ S) = S := by ext x; simp
  rw [hand J,← sum_filter,eq,sum_const,smul_eq_mul] at count
  change J.edges ≤ _
  omega

theorem tight_connected (me : MaderEdgeBound) (free : ¬ IsMinor K7 P.graph)
    (size : 8 ≤ P.n) (tight : P.edges + 15 = 5 * P.n) : KConnected 1 P := by
  classical
  refine ⟨by omega,?_⟩
  intro A B a b sep
  by_contra! low
  have no : P.boundary A = ∅ := card_eq_zero.mp (by omega)
  have closed (u v) (e : P.graph.Adj u v) (m : u ∈ A) : v ∈ A := by
    by_contra out
    have mem : v ∈ P.boundary A := (mem_vertexBoundary P.graph A v).mpr ⟨out,u,m,e⟩
    simp [no] at mem
  have sub : P.graph.edgeFinset ⊆
      (restrictTo P A).graph.edgeFinset ∪ (restrictTo P Aᶜ).graph.edgeFinset := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro he
      have adj := SimpleGraph.mem_edgeFinset.mp he
      by_cases m : u ∈ A
      · exact mem_union_left _ (SimpleGraph.mem_edgeFinset.mpr ⟨adj,m,closed _ _ adj m⟩)
      exact mem_union_right _ (SimpleGraph.mem_edgeFinset.mpr
        ⟨adj,mem_compl.mpr m,mem_compl.mpr fun h => m (closed _ _ adj.symm h)⟩)
  have count : P.edges ≤ (restrictTo P A).edges + (restrictTo P Aᶜ).edges :=
    by
      rw [EndCount.edges_card,EndCount.edges_card,EndCount.edges_card]
      exact (card_le_card sub).trans (card_union_le (restrictTo P A).graph.edgeFinset (restrictTo P Aᶜ).graph.edgeFinset)
  have total := card_add_card_compl A
  rw [Fintype.card_fin] at total
  obtain ⟨v,m⟩ := b
  have pos := card_pos.mpr a
  have other := card_pos.mpr (show Aᶜ.Nonempty from
    ⟨v,mem_compl.mpr fun h => disjoint_left.mp sep.1 h m⟩)
  have l := part_estimate me free A
  have r := part_estimate me free Aᶜ
  omega

#print axioms tight_connected

theorem Supported.triangles (s : Supported P U) (me : MaderEdgeBound)
    (free : ¬ IsMinor K7 P.graph) (size : 8 ≤ U.card)
    (tight : P.edges + 15 = 5 * U.card)
    {x y : Fin P.n} (e : P.graph.Adj x y) :
    4 ≤ (P.neighbours x ∩ P.neighbours y).card := by
  classical
  let J := restriction P U
  let f (i : Fin U.card) := (label U i).val
  have inj : Function.Injective f := Subtype.val_injective.comp (label U).injective
  obtain ⟨i,hi⟩ := (label U).surjective ⟨x,s e⟩
  obtain ⟨j,hj⟩ := (label U).surjective ⟨y,s e.symm⟩
  have fi : f i = x := congrArg Subtype.val hi
  have fj : f j = y := congrArg Subtype.val hj
  have adj : J.graph.Adj i j := show P.graph.Adj (f i) (f j) by rwa [fi,fj]
  have no : ¬ IsMinor K7 J.graph := fun m => free (IsMinor.trans m (restriction_minor U))
  have eq : J.edges + 15 = 5 * J.n := by
    change (restriction P U).edges + 15 = 5 * U.card
    rwa [s.count]
  have lower := tight_triangles me no size (tight_connected me no size eq) eq adj
  let T := univ.filter (fun k => J.graph.Adj i k ∧ J.graph.Adj j k)
  have sub : T.image f ⊆ P.neighbours x ∩ P.neighbours y := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    rw [mem_inter,mem_neighbours,mem_neighbours,← fi,← fj]
    exact (mem_filter.mp hk).2
  have upper := card_le_card sub
  rw [card_image_of_injective _ inj] at upper
  exact lower.trans upper

#print axioms Supported.triangles

end SevenColour
