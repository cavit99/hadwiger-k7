import C21.Model

namespace C21

noncomputable def vertexBoundary {V : Type*} [Fintype V] (G : SimpleGraph V)
    (A : Finset V) : Finset V := by
  classical exact Finset.univ.filter (fun v => v ∉ A ∧ ∃ a ∈ A, G.Adj a v)

theorem mem_vertexBoundary {V : Type*} [Fintype V] (G : SimpleGraph V)
    (A : Finset V) (v : V) : v ∈ vertexBoundary G A ↔ v ∉ A ∧ ∃ a ∈ A, G.Adj a v := by
  classical simp [vertexBoundary]

noncomputable def incidentEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (A : Finset V) : Finset (Sym2 V) := by
  classical exact G.edgeFinset.filter (fun e => ∃ v ∈ A, v ∈ e)

theorem mem_incidentEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (A : Finset V) (e : Sym2 V) : e ∈ incidentEdges G A ↔ e ∈ G.edgeSet ∧ ∃ v ∈ A, v ∈ e := by
  classical simp [incidentEdges]

noncomputable def incidentCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (A : Finset V) : ℕ := (incidentEdges G A).card

def anticompletePair {V : Type*} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

def IsBilight {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ A B : Finset V, A.Nonempty → B.Nonempty → anticompletePair G A B →
    (vertexBoundary G A).card ≤ 4 → (vertexBoundary G B).card ≤ 4 →
    4*A.card < incidentCount G A → 4*B.card < incidentCount G B → False

/-- A single type containing graphs of every finite order, with standard vertex labels. -/
structure Graph where
  n : ℕ
  graph : SimpleGraph (Fin n)

namespace Graph

noncomputable def edges (G : Graph) : ℕ := by classical exact G.graph.edgeFinset.card

noncomputable abbrev boundary (G : Graph) := vertexBoundary G.graph

/-- Every edge internal to, or leaving, a vertex set is counted once. -/
noncomputable abbrev incident (G : Graph) := incidentCount G.graph

abbrev Separated (G : Graph) := anticompletePair G.graph

def KConnected (k : ℕ) (G : Graph) : Prop :=
  k < G.n ∧ ∀ A B, A.Nonempty → B.Nonempty → G.Separated A B → k ≤ (G.boundary A).card

abbrev Bilight (G : Graph) := IsBilight G.graph

theorem bilight_of_connected {G : Graph} {k : ℕ} (hc : KConnected k G) (hk : 5 ≤ k) :
    G.Bilight := by
  intro A B ha hb hab ha4 _ _ _
  have low : k ≤ (vertexBoundary G.graph A).card := hc.2 A B ha hb hab
  omega

def Smaller (H G : Graph) : Prop := H.n < G.n ∨ (H.n = G.n ∧ H.edges < G.edges)

def Minor (H G : Graph) : Prop := IsMinor H.graph G.graph

def ProperMinor (H G : Graph) : Prop := H.Minor G ∧ ¬Nonempty (H.graph ≃g G.graph)

/-- A branch model reserving as many vertices as the host has singleton bags. If its
edge count also preserves equality, the induced bijection is a graph isomorphism. -/
theorem properMinor_decreases {H G : Graph} (proper : H.ProperMinor G) : H.Smaller G := by
  classical
  obtain ⟨⟨M⟩,noniso⟩ := proper
  choose f hf using M.inhabited
  have fi : Function.Injective f := fun i j e => M.exclusive (hf i) (e ▸ hf j)
  have card := Fintype.card_le_of_injective f fi
  simp only [Fintype.card_fin] at card
  rcases lt_or_eq_of_le card with lt | equal
  · exact Or.inl lt
  refine Or.inr ⟨equal, ?_⟩
  have fb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,by simpa⟩
  have singleton (i : Fin H.n) (x : Fin G.n) (hx : M.bag i x) : x = f i := by
    obtain ⟨j,rfl⟩ := fb.surjective x
    exact congrArg f (M.exclusive (hf j) hx)
  let hom : H.graph →g G.graph := ⟨f, by
    intro i j edge
    obtain ⟨x,y,hx,hy,hxy⟩ := M.contact edge
    rwa [singleton i x hx,singleton j y hy] at hxy⟩
  have hi := SimpleGraph.Hom.mapEdgeSet.injective hom fi
  have sizes (J : Graph) : J.edges = Fintype.card J.graph.edgeSet := J.graph.edgeFinset_card
  have ecard := Fintype.card_le_of_injective _ hi
  by_contra notLess
  have sameEdges : Fintype.card H.graph.edgeSet = Fintype.card G.graph.edgeSet := by
    rw [sizes H,sizes G] at notLess
    omega
  have full := ((Fintype.bijective_iff_injective_and_card hom.mapEdgeSet).mpr ⟨hi,sameEdges⟩).surjective
  apply noniso
  refine ⟨{ toEquiv := Equiv.ofBijective f fb, map_rel_iff' := ?_ }⟩
  intro i j
  constructor
  · intro e
    obtain ⟨t,ht⟩ := full ⟨s(f i,f j),e⟩
    have hmap : Sym2.map f t.val = Sym2.map f s(i,j) := congrArg Subtype.val ht
    have heq := Sym2.map.injective fi hmap
    change s(i,j) ∈ H.graph.edgeSet
    exact heq ▸ t.property
  · exact hom.map_adj

def Critical (G : Graph) : Prop :=
  ¬G.graph.Colorable 6 ∧ ∀ H : Graph, H.ProperMinor G → H.graph.Colorable 6

theorem minimalFailure (G : Graph) (bad : ¬ G.graph.Colorable 6) :
    ∃ H : Graph, H.Minor G ∧ H.Critical := by
  classical
  let P (n : ℕ) := ∃ H : Graph, H.n = n ∧ H.Minor G ∧ ¬ H.graph.Colorable 6
  have hn : ∃ n, P n := ⟨G.n, G, rfl, ⟨Model.identity G.graph⟩, bad⟩
  let Q (e : ℕ) := ∃ H : Graph, H.n = Nat.find hn ∧ H.edges = e ∧ H.Minor G ∧ ¬ H.graph.Colorable 6
  have he : ∃ e, Q e := by
    obtain ⟨H,hnH,hm,hb⟩ := Nat.find_spec hn
    exact ⟨H.edges,H,hnH,rfl,hm,hb⟩
  obtain ⟨H,hHn,hHe,hHG,hHbad⟩ := Nat.find_spec he
  refine ⟨H, hHG, hHbad, ?_⟩
  rintro J proper
  have hJH := proper.1
  have smaller := properMinor_decreases proper
  by_contra badJ
  have hJG := IsMinor.trans hJH hHG
  rcases smaller with hn' | ⟨hn',he'⟩
  · have bound := Nat.find_min' hn (show P J.n from ⟨J,rfl,hJG,badJ⟩)
    omega
  · have bound := Nat.find_min' he (show Q J.edges from ⟨J,hn'.trans hHn,rfl,hJG,badJ⟩)
    omega

/-- Dvořák–Norin–Rahman, Theorem 1.6 (arXiv:2609.17760v1), as a proposition. -/
def DNR16 : Prop := ∀ G : Graph, ¬IsMinor k7minus G.graph → G.Critical →
  KConnected 7 G ∧ 4 * G.n ≤ G.edges + 2

/-- The manuscript extremal bound with an integer deficit encoded without subtraction. -/
def Extremal (deficit : ℕ) : Prop := ∀ G : Graph, 3 ≤ G.n → G.Bilight →
  4 * G.n ≤ G.edges + deficit → IsMinor k7minus G.graph

def ColourConclusion : Prop := ∀ G : Graph, ¬IsMinor k7minus G.graph → G.graph.Colorable 6

/-- The full critical-minor descent and C21 implication; the density bound and DNR
are explicit hypotheses. -/
theorem colour_of_extremal {d : ℕ} (hd : 2 ≤ d) (dnr : DNR16) (density : Extremal d) :
    ColourConclusion := by
  intro G excludes
  by_contra bad
  obtain ⟨H,hm,hcrit⟩ := minimalFailure G bad
  have free : ¬ IsMinor k7minus H.graph := fun small => excludes (small.trans hm)
  obtain ⟨hc,he⟩ := dnr H free hcrit
  have n := hc.1
  exact free (density H (by omega) (bilight_of_connected hc (by decide)) (by omega))

end Graph
end C21
