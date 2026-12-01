import C21.NineCases
import C21.Reduction

namespace C21.SplitException

/- Vertices 0 through 5 are the three unchanged pairs, vertex 6 is the mate
of the vertex that was split, and vertices 7 and 8 are the two split ends. -/
private def forward (X Y : Finset (Fin 6)) (i j : Fin 9) : Prop :=
  if hi : i.val < 6 then
    if j.val < 6 then i.val/2 ≠ j.val/2
    else j = 6 ∨ (j = 7 ∧ ⟨i.val,hi⟩ ∈ X) ∨ (j = 8 ∧ ⟨i.val,hi⟩ ∈ Y)
  else i = 7 ∧ j = 8

private instance (X Y : Finset (Fin 6)) (i j : Fin 9) : Decidable (forward X Y i j) := by
  unfold forward
  infer_instance

def graph (X Y : Finset (Fin 6)) : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel (forward X Y)

instance (X Y : Finset (Fin 6)) : DecidableRel (graph X Y).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (forward X Y i j ∨ forward X Y j i)))

private def part (a : Fin 3) : Finset (Fin 6) := Finset.univ.filter (fun j => j.val/2 = a.val)
private def completeParts (X : Finset (Fin 6)) : Finset (Fin 3) :=
  Finset.univ.filter (fun a => part a ⊆ X)

private theorem onePart : ∀ X : Finset (Fin 6), 4 ≤ X.card → 1 ≤ (completeParts X).card := by decide
private theorem twoParts : ∀ X : Finset (Fin 6), 5 ≤ X.card → 2 ≤ (completeParts X).card := by decide
private theorem chooseParts : ∀ A B : Finset (Fin 3), 1 ≤ A.card → 2 ≤ B.card →
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b := by decide

private def endOf (a : Fin 3) (b : Bool) : Fin 9 := Fin.ofNat' 9 (2*a.val+b.toNat)
private def other (a b : Fin 3) : Fin 3 := Fin.ofNat' 3 (3-(a.val+b.val))

private def bags (a b : Fin 3) (v : Fin 7) : Finset (Fin 9) :=
  match v.val with
  | 0 => {endOf (other a b) false}
  | 1 => {endOf (other a b) true}
  | 2 => {7,endOf a false}
  | 3 => {8,endOf b false}
  | 4 => {endOf a true}
  | 5 => {endOf b true}
  | _ => {6}

private instance : DecidableRel k7minus.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))))
private instance (a b : Fin 3) :
    Decidable (CliqueBags k7minus (graph (part a) (part b)) (bags a b)) := by
  unfold CliqueBags; infer_instance

set_option maxRecDepth 8000 in
private theorem certificates : ∀ a b : Fin 3, a ≠ b →
    CliqueBags k7minus (graph (part a) (part b)) (bags a b) := by decide

private theorem monotone {A B X Y : Finset (Fin 6)} (ax : A ⊆ X) (by' : B ⊆ Y) :
    graph A B ≤ graph X Y := by
  have up (i j : Fin 9) (h : forward A B i j) : forward X Y i j := by
    unfold forward at *
    split at h <;> rename_i hi
    · rw [dif_pos hi]
      split at h <;> rename_i hj
      · rwa [if_pos hj]
      · rw [if_neg hj]
        rcases h with six | ⟨seven,e⟩ | ⟨eight,e⟩
        · exact Or.inl six
        · exact Or.inr (Or.inl ⟨seven,ax e⟩)
        · exact Or.inr (Or.inr ⟨eight,by' e⟩)
    · rwa [dif_neg hi]
  rintro i j ⟨ne,h|h⟩
  · exact ⟨ne,Or.inl (up i j h)⟩
  · exact ⟨ne,Or.inr (up j i h)⟩

/-- An inverse split of a vertex of the octahedral four-partite graph gives a
target minor as soon as each end sees at least four unchanged vertices and
there are at least nine incident edges to those six vertices in total. -/
theorem splitException (X Y : Finset (Fin 6)) (hx : 4 ≤ X.card) (hy : 4 ≤ Y.card)
    (total : 9 ≤ X.card + Y.card) : IsMinor k7minus (graph X Y) := by
  have distinct : ∃ a ∈ completeParts X, ∃ b ∈ completeParts Y, a ≠ b := by
    by_cases big : 5 ≤ Y.card
    · exact chooseParts _ _ (onePart _ hx) (twoParts _ big)
    · obtain ⟨b,hb,a,ha,ne⟩ := chooseParts _ _ (onePart _ hy) (twoParts X (by omega))
      exact ⟨a,ha,b,hb,ne.symm⟩
  obtain ⟨a,ha,b,hb,ne⟩ := distinct
  have sub := monotone (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  exact (modelOfCliqueBags (certificates a b ne)).trans
    ⟨Model.ofInjectiveHom id Function.injective_id (fun h => sub h)⟩

private def liftRoot (a : Fin 6) : Fin 9 := a.castLE (by decide)

private def star (X : Finset (Fin 6)) (z : Fin 9) : Finset (Sym2 (Fin 9)) :=
  X.image (fun i => s(liftRoot i,z))

private theorem baseCount : (graph ∅ ∅).edgeFinset.card = 19 := by decide

private theorem countBound (X Y : Finset (Fin 6)) :
    (graph X Y).edgeFinset.card ≤ 19 + X.card + Y.card := by
  let E := (graph ∅ ∅).edgeFinset ∪ star X 7 ∪ star Y 8
  have classify (i j : Fin 9) (ne : i ≠ j) (h : forward X Y i j) : s(i,j) ∈ E := by
    change _ ∈ _ ∪ _ ∪ _
    simp only [Finset.mem_union]
    have base (h0 : forward ∅ ∅ i j) : s(i,j) ∈ (graph ∅ ∅).edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr (show (graph ∅ ∅).Adj i j from ⟨ne,Or.inl h0⟩)
    by_cases hi : i.val < 6
    · by_cases hj : j.val < 6
      · exact Or.inl (Or.inl (base (by simpa [forward,hi,hj] using h)))
      · simp only [forward,dif_pos hi,if_neg hj] at h
        rcases h with h | ⟨rfl,h⟩ | ⟨rfl,h⟩
        · exact Or.inl (Or.inl (base (by unfold forward; rw [dif_pos hi,if_neg hj]; exact Or.inl h)))
        · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨⟨_,hi⟩,h,rfl⟩))
        · exact Or.inr (Finset.mem_image.mpr ⟨⟨_,hi⟩,h,rfl⟩)
    · exact Or.inl (Or.inl (base (by simpa [forward,hi] using h)))
  have sub : (graph X Y).edgeFinset ⊆ E := by
    intro e
    induction e using Sym2.ind with
    | h i j =>
      intro he
      have adj : (graph X Y).Adj i j := SimpleGraph.mem_edgeFinset.mp he
      obtain ⟨ne,h|h⟩ := adj
      · exact classify i j ne h
      · rw [Sym2.eq_swap]; exact classify j i ne.symm h
  have total := Finset.card_le_card sub
  have top := Finset.card_union_le ((graph ∅ ∅).edgeFinset ∪ star X 7) (star Y 8)
  have left := Finset.card_union_le (graph ∅ ∅).edgeFinset (star X 7)
  have x : (star X 7).card ≤ X.card := Finset.card_image_le
  have y : (star Y 8).card ≤ Y.card := Finset.card_image_le
  rw [baseCount] at left
  dsimp only [E] at total
  omega

private theorem leftNeighbours (X Y : Finset (Fin 6)) (i : Fin 9) (adj : (graph X Y).Adj 7 i) :
    i ∈ insert 8 (X.image liftRoot) := by
  obtain ⟨ne,h|h⟩ := adj
  · have end8 : i = 8 := (show (7 : Fin 9) = 7 ∧ i = 8 from h).2
    simp [end8]
  · by_cases hi : i.val < 6
    · have mem : (⟨i.val,hi⟩ : Fin 6) ∈ X := by simpa [forward,hi] using h
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨_,hi⟩,mem,rfl⟩)
    · simp [forward,hi] at h

private theorem rightNeighbours (X Y : Finset (Fin 6)) (i : Fin 9) (adj : (graph X Y).Adj 8 i) :
    i ∈ insert 7 (Y.image liftRoot) := by
  obtain ⟨ne,h|h⟩ := adj
  · have no : (8 : Fin 9) = 7 := (show (8 : Fin 9) = 7 ∧ i = 8 from h).1
    contradiction
  · by_cases hi : i.val < 6
    · have mem : (⟨i.val,hi⟩ : Fin 6) ∈ Y := by simpa [forward,hi] using h
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨_,hi⟩,mem,rfl⟩)
    · have seven : i = 7 := (show i = 7 ∧ (8 : Fin 9) = 8 by simpa [forward,hi] using h).1
      simp [seven]

/-- In the labelled inverse split, five-connectivity supplies four attachments
at each split end. The 28-edge hypothesis supplies the ninth attachment. -/
theorem fiveConnectedSplit (X Y : Finset (Fin 6)) (conn : Graph.KConnected 5 ⟨9,graph X Y⟩)
    (dense : 28 ≤ (graph X Y).edgeFinset.card) : IsMinor k7minus (graph X Y) := by
  let G : Graph := ⟨9,graph X Y⟩
  have lower (z opposite : Fin 9) (A : Finset (Fin 6))
      (distinct : z ≠ 6) (away : ¬(graph X Y).Adj z 6)
      (bound : ∀ i, (graph X Y).Adj z i → i ∈ insert opposite (A.image liftRoot)) : 4 ≤ A.card := by
    have sep : G.Separated {z} {6} := by
      refine ⟨by simpa using distinct.symm,?_⟩
      simpa using away
    have h := conn.2 {z} {6} (Finset.singleton_nonempty _) (Finset.singleton_nonempty _) sep
    have sub : G.boundary {z} ⊆ insert opposite (A.image liftRoot) := by
      intro w hw
      obtain ⟨_,q,hq,hqw⟩ := (mem_vertexBoundary G.graph {z} w).mp hw
      exact bound w ((Finset.mem_singleton.mp hq) ▸ hqw)
    have hi := Finset.card_le_card sub
    have hj := Finset.card_insert_le opposite (A.image liftRoot)
    have hk : (A.image liftRoot).card ≤ A.card := Finset.card_image_le
    change 5 ≤ (G.boundary {z}).card at h
    omega
  have hx := lower 7 8 X (by decide) (by
    rintro ⟨_,h|h⟩
    · exact (by decide : ¬ ((7 : Fin 9) = 7 ∧ (6 : Fin 9) = 8)) h
    · exact (by decide : ¬ ((6 : Fin 9) = 7 ∧ (7 : Fin 9) = 8)) h) (leftNeighbours X Y)
  have hy := lower 8 7 Y (by decide) (by
    rintro ⟨_,h|h⟩
    · exact (by decide : ¬ ((8 : Fin 9) = 7 ∧ (6 : Fin 9) = 8)) h
    · exact (by decide : ¬ ((6 : Fin 9) = 7 ∧ (8 : Fin 9) = 8)) h) (rightNeighbours X Y)
  exact splitException X Y hx hy (by have := countBound X Y; omega)

/-- The usual vertex split, up to isomorphism. The union condition says that
contracting the two new ends retains every old neighbour of the split vertex. -/
def IsSplitOfCrossPolytope (G : Graph) : Prop :=
  ∃ X Y : Finset (Fin 6), X ∪ Y = Finset.univ ∧ Nonempty (graph X Y ≃g G.graph)

/-- Vertex connectivity is invariant under relabelling, including the boundary definition. -/
theorem connectionOfIso {H G : Graph} (e : H.graph ≃g G.graph) {k : ℕ}
    (hk : Graph.KConnected k G) : Graph.KConnected k H := by
  classical
  have order := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_fin] at order
  refine ⟨order.symm ▸ hk.1,?_⟩
  intro A B ha hb sep
  let emb := e.toEquiv.toEmbedding
  have ha' : (A.map emb).Nonempty := by
    obtain ⟨a,ha'⟩ := ha; exact ⟨e a,Finset.mem_map_of_mem emb ha'⟩
  have hb' : (B.map emb).Nonempty := by
    obtain ⟨b,hb'⟩ := hb; exact ⟨e b,Finset.mem_map_of_mem emb hb'⟩
  have sep' : G.Separated (A.map emb) (B.map emb) := by
    refine ⟨(Finset.disjoint_map emb).mpr sep.1,?_⟩
    intro x hx y hy edge
    obtain ⟨a,ha',rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb',rfl⟩ := Finset.mem_map.mp hy
    exact sep.2 a ha' b hb' (e.map_rel_iff.mp edge)
  have eq : G.boundary (A.map emb) = (H.boundary A).map emb := by
    ext w
    obtain ⟨x,rfl⟩ := e.surjective w
    change emb x ∈ G.boundary (A.map emb) ↔ emb x ∈ (H.boundary A).map emb
    rw [Finset.mem_map',mem_vertexBoundary,mem_vertexBoundary,Finset.mem_map']
    constructor
    · rintro ⟨out,y,hy,edge⟩
      obtain ⟨a,ha',rfl⟩ := Finset.mem_map.mp hy
      exact ⟨out,a,ha',e.map_rel_iff.mp edge⟩
    · rintro ⟨out,a,ha',edge⟩
      exact ⟨out,e a,Finset.mem_map_of_mem emb ha',e.map_rel_iff.mpr edge⟩
  have bound := hk.2 _ _ ha' hb' sep'
  rwa [eq,Finset.card_map] at bound

/-- Every five-connected inverse split of the exceptional graph meeting the
`4n−8` bound contains the target, with arbitrary vertex labels. -/
theorem inverseSplitOfCrossPolytope (G : Graph) (split : IsSplitOfCrossPolytope G)
    (conn : Graph.KConnected 5 G) (dense : 4*G.n ≤ G.edges+8) : IsMinor k7minus G.graph := by
  classical
  obtain ⟨X,Y,_,⟨e⟩⟩ := split
  let H : Graph := ⟨9,graph X Y⟩
  have localConn : Graph.KConnected 5 H := connectionOfIso (H := H) e conn
  have order : 9 = G.n := by simpa using Fintype.card_congr e.toEquiv
  have eq : (graph X Y).edgeFinset.card = G.edges := by
    change (graph X Y).edgeFinset.card = G.graph.edgeFinset.card
    rw [SimpleGraph.edgeFinset_card,SimpleGraph.edgeFinset_card]
    exact Fintype.card_congr e.mapEdgeSet
  have model := fiveConnectedSplit X Y localConn (by omega)
  exact model.trans ⟨Model.ofInjectiveHom e e.injective (fun h => e.map_rel_iff.mpr h)⟩

end C21.SplitException
