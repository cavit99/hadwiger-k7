import SevenColour.TripleLoss

/-! From a losing completion to a clique on its boundary and any chosen
reserved vertex. The five labels are prescribed before choosing the model. -/

namespace SevenColour.Triple

open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset

variable {G : Graph} {A K R S : Finset (Fin G.n)} {H : SimpleGraph (Fin G.n)}

private theorem keep_walk {V : Type} {J L : SimpleGraph V} {B : V → Prop} {x y : V}
    (p : Within J B x y) (keep : ∀ u, B u → ∀ v, B v → J.Adj u v → L.Adj u v) :
    Within L B x y := by
  induction p with
  | refl h => exact .refl h
  | step q e m ih => exact ih.step (keep _ q.finish _ m e) m

/-- Ask the original side to supply exactly the edges missing in the
current boundary. All old model edges still exist between surviving names. -/
private theorem use_existing (facts : SevenCutFacts G) (side : SevenSide G A)
    (r : Fin 5 ↪ Fin G.n) (rs : rootSet r ⊆ G.boundary A)
    (keep : ∀ x ∈ A ∪ rootSet r, ∀ y ∈ A ∪ rootSet r, G.graph.Adj x y → H.Adj x y)
    (small : missing ⟨G.n,H⟩ r ≤ 8) :
    Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) ⟨G.n,H⟩ r A id) := by
  obtain ⟨M⟩ := facts.contacts A side r rs (rootGraph ⟨G.n,H⟩ r)ᶜ small
  have inside (i x) (m : M.bag i x) := mem_union.mpr (M.support i x m)
  refine ⟨{
    bag := M.bag
    inhabited := M.inhabited
    exclusive := M.exclusive
    rooted := M.rooted
    support := M.support
    connected := ?_
    contact := ?_ }⟩
  · intro i x y a b
    exact keep_walk (M.connected a b) fun u m v n => keep u (inside i u m) v (inside i v n)
  intro i j e
  by_cases adj : H.Adj (r i) (r j)
  · exact ⟨r i,r j,M.rooted i,M.rooted j,adj⟩
  obtain ⟨x,y,a,b,p⟩ := M.contact ⟨e,adj⟩
  exact ⟨x,y,a,b,keep x (inside i x a) y (inside j y b) p⟩

private theorem restrict_edges_mono (G : Graph) {R K : Finset (Fin G.n)} (s : R ⊆ K) :
    (restrictTo G R).edges ≤ (restrictTo G K).edges := by
  classical
  rw [edges_card,edges_card]
  apply card_le_card
  intro p
  induction p using Sym2.inductionOn with
  | _ x y =>
    intro h
    obtain ⟨e,a,b⟩ := SimpleGraph.mem_edgeFinset.mp h
    exact SimpleGraph.mem_edgeFinset.mpr ⟨e,s a,s b⟩

private theorem missing_le (G : Graph) (r : Fin 5 ↪ Fin G.n)
    (two : 2 ≤ (restrictTo G (rootSet r)).edges) : missing G r ≤ 8 := by
  have b := root_edge_budget G r ∅
  rw [empty_union] at b
  have eq : rootGraph (restrictTo G (rootSet r)) r = rootGraph G r := by
    ext i j
    change (G.graph.Adj (r i) (r j) ∧ r i ∈ rootSet r ∧ r j ∈ rootSet r) ↔ _
    exact ⟨fun a => a.1,fun e => ⟨e,(mem_roots _ _).mpr ⟨i,rfl⟩,(mem_roots _ _).mpr ⟨j,rfl⟩⟩⟩
  unfold missing at b ⊢
  rw [eq] at b
  omega

/-- Returning b contributes at least one genuinely new incident edge. -/
theorem extra_edge (G : Graph) (A F R : Finset (Fin G.n)) (b)
    (bf : b ∈ F) (rb : G.boundary A \ F ⊆ R)
    (edge : b ∈ G.boundary A) :
    (restrictTo G Fᶜ).incident A + 1 ≤ (restrictTo G (A ∪ insert b R)).incident A := by
  classical
  let U := A ∪ insert b R
  have close (x y) (hx : x ∈ A) (e : G.graph.Adj x y) (m : y ∈ Fᶜ) : y ∈ U := by
    by_cases a : y ∈ A
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_insert_of_mem
      (rb (mem_sdiff.mpr ⟨(mem_vertexBoundary _ _ _).mpr ⟨a,x,hx,e⟩,mem_compl.mp m⟩)))
  apply card_lt_card
  constructor
  · intro p
    induction p using Sym2.inductionOn with
    | _ x y =>
      intro m
      obtain ⟨⟨e,hx,hy⟩,z,za,hit⟩ := (mem_incidentEdges _ _ _).mp m
      apply (mem_incidentEdges _ _ _).mpr
      refine ⟨?_,z,za,hit⟩
      rcases Sym2.mem_iff.mp hit with rfl | rfl
      · exact ⟨e,mem_union_left _ za,close _ _ za e hy⟩
      exact ⟨e,close _ _ za e.symm hx,mem_union_left _ za⟩
  intro sub
  obtain ⟨_,x,xa,e⟩ := (mem_vertexBoundary _ _ _).mp edge
  have new : s(x,b) ∈ incidentEdges (restrictTo G U).graph A :=
    (mem_incidentEdges _ _ _).mpr ⟨⟨e,mem_union_left _ xa,mem_union_right _
      (mem_insert_self _ _)⟩,x,xa,Sym2.mem_mk_left _ _⟩
  have old := (mem_incidentEdges _ _ _).mp (sub new)
  exact mem_compl.mp old.1.2.2 bf

private theorem keep_five {V : Type} {J L : SimpleGraph V} {A K : Finset V}
    (expand : FiveOutside J A K)
    (kept : ∀ x, x ∈ A ∨ x ∈ K → ∀ y, y ∈ A ∨ y ∈ K → J.Adj x y → L.Adj x y) :
    FiveOutside L A K := by
  classical
  intro X sub ne
  apply (expand X sub ne).trans
  apply card_le_card
  intro y hy
  obtain ⟨m,x,hx,e⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨m,x,hx,kept _ (Or.inl (sub hx)) _ (mem_union.mp (mem_sdiff.mp m).1) e⟩

theorem clique_from_loss (targets : RootedTargets) (facts : SevenCutFacts G)
    (side : SevenSide G A) (J : SimpleGraph (Fin G.n)) (F R : Finset (Fin G.n))
    (b : Fin G.n) (bf : b ∈ F) (br : b ∈ (Graph.mk G.n J).boundary A)
    (eq : (Graph.mk G.n J).boundary A \ F = R)
    (r : Fin 5 ↪ Fin G.n) (labels : rootSet r = insert b R)
    (rs : rootSet r ⊆ G.boundary A)
    (keep : ∀ x ∈ A ∪ rootSet r, ∀ y ∈ A ∪ rootSet r, G.graph.Adj x y → J.Adj x y)
    (loss : 4 * A.card + 7 ≤ (restrictTo ⟨G.n,J⟩ Fᶜ).incident A +
      (restrictTo ⟨G.n,J⟩ R).edges) :
    Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) ⟨G.n,J⟩ r A id) := by
  let L : Graph := ⟨G.n,J⟩
  have labL : rootSet (G := L) r = insert b R := labels
  by_cases two : 2 ≤ (restrictTo L R).edges
  · apply use_existing facts side r rs keep
    apply missing_le L r
    apply two.trans
    apply restrict_edges_mono
    rw [labL]
    exact subset_insert _ _
  have extra := extra_edge L A F R b bf (by rw [eq]) br
  rw [← labL] at extra
  have seven : 7 ≤ density (restrictTo L (A ∪ rootSet (G := L) r)) A := by
    change 4 * A.card + 7 ≤ (restrictTo L Fᶜ).incident A + (restrictTo L R).edges at loss
    unfold density
    omega
  have sep := disjoint_boundary rs
  have expand : FiveOutside J A (rootSet r) :=
    keep_five (five_on_side facts.conn side rs (roots_card r))
      (fun x u y v => keep x (mem_union.mpr u) y (mem_union.mpr v))
  obtain ⟨M⟩ := targets (restrictTo L (A ∪ rootSet r)) r A
    (restrictedSide (G := L) (r := r) sep) (light_of_five L _ _ expand) ⊤ (by
      unfold Allowed
      omega)
  exact ⟨liftRestricted (G := L) (r := r) M⟩

theorem loss_clique (targets : RootedTargets) (facts : SevenCutFacts G)
    {W F : Finset (Fin G.n)} (d : D.card = 3) (w : W.card = 5) (wd : W ⊆ Dᶜ)
    (steps : Completions W G.graph D H F) (p : MaximalPiece ⟨G.n,H⟩ F W A)
    (drop : potential (completeAt ⟨G.n,H⟩ F A).graph (F ∪ A) < potential H F)
    (b : Fin G.n) (bd : b ∈ D) (r : Fin 5 ↪ Fin G.n)
    (labels : rootSet r = insert b (G.boundary A \ D)) :
    Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) ⟨G.n,H⟩ r A id) := by
  obtain ⟨old,eq,same⟩ := steps.original p.toPiece
  obtain ⟨side,sub,four⟩ := old.seven facts.conn d w wd
  have br : b ∈ (Graph.mk G.n H).boundary A := by
    obtain ⟨out,x,hx,e⟩ := (mem_vertexBoundary _ _ _).mp (sub bd)
    exact (mem_vertexBoundary _ _ _).mpr ⟨out,x,hx,(same _ hx _).mpr e⟩
  have rs : rootSet r ⊆ G.boundary A := by rw [labels]; exact insert_subset (sub bd) sdiff_subset
  have safe : A ∪ rootSet r ⊆ D ∪ Fᶜ := by
    rw [labels,← eq]
    intro x hx
    rcases mem_union.mp hx with a | k
    · exact mem_union_right _ (mem_sdiff.mp (p.allowed a)).1
    rcases mem_insert.mp k with m | t
    · exact mem_union_left _ (m.symm ▸ bd)
    exact mem_union_right _ (mem_compl.mpr (mem_sdiff.mp t).2)
  have count := loss_bound ⟨G.n,H⟩ F A (p.allowed.trans sdiff_subset)
    (by rw [eq]; exact four) drop
  rw [eq] at count
  exact clique_from_loss targets facts side H F _ b (steps.survive.1 bd) br eq r labels rs
    (fun x hx y hy => steps.reserve x (safe hx) y (safe hy)) count

#print axioms loss_clique

end SevenColour.Triple
