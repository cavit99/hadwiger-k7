import C21.SixConnectivity

/-! The unique interior neighbour of a separator vertex in a five-fragment
gives an edge whose contraction is quasi-five-connected. -/

namespace C21.Graph.LocalRooted

open FragmentEnd FragmentEnd.Region RootedSeparation

variable {G : Graph}

/-- A four-connected graph with no four-separation having two vertices in each
open shore. The second shore may be any separated set; taking the entire
opposite shore gives the usual cut formulation. -/
def QuasiFiveConnected (G : Graph) : Prop :=
  KConnected 4 G ∧ ∀ A B : Finset (Fin G.n), 2 ≤ A.card → 2 ≤ B.card →
    G.Separated A B → 5 ≤ (G.boundary A).card

private theorem singleton_incident_le_boundary (v : Fin G.n) :
    G.incident {v} ≤ (G.boundary {v}).card := by
  classical
  let image := (G.boundary {v}).image (fun w => s(v,w))
  have mem {w : Fin G.n} (h : G.graph.Adj v w) : w ∈ G.boundary {v} :=
    (mem_vertexBoundary _ _ _).mpr ⟨by simpa using h.ne.symm,v,by simp,h⟩
  have sub : incidentEdges G.graph {v} ⊆ image := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u w =>
      intro he
      obtain ⟨edge,z,hz,hit⟩ := (mem_incidentEdges _ _ _).mp he
      have adj : G.graph.Adj u w := edge
      have eq := Finset.mem_singleton.mp hz
      subst z
      rcases Sym2.mem_iff.mp hit with rfl | rfl
      · exact Finset.mem_image.mpr ⟨w,mem adj,rfl⟩
      · exact Finset.mem_image.mpr ⟨u,mem adj.symm,Sym2.eq_swap⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

/-- A positive set with at most four external neighbours has at least two vertices. -/
theorem two_of_positive (A : Finset (Fin G.n)) (ha : A.Nonempty)
    (small : (G.boundary A).card ≤ 4) (pos : 4*A.card < G.incident A) : 2 ≤ A.card := by
  by_contra one
  have nonzero := Finset.card_pos.mpr ha
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
  have upper := singleton_incident_le_boundary (G := G) v
  simp only [Finset.card_singleton] at pos
  omega

theorem QuasiFiveConnected.bilight (q : QuasiFiveConnected G) : G.Bilight := by
  intro A B ha hb sep sa sb pa pb
  have lower := q.2 A B (two_of_positive A ha sa pa) (two_of_positive B hb sb pb) sep
  change (G.boundary A).card ≤ 4 at sa
  omega

/-- Crossing-cut obstruction for Lemma 3.4. The boundary vertex x misses
both open corners of the first shore because its only neighbour there is a,
which belongs to the second separator. -/
theorem no_crossing_unique (five : KConnected 5 G) (P Q : Cut G)
    (ps : (P.part separator).card = 5) (qs : (Q.part separator).card = 5)
    (left : 3 ≤ (P.part (shore false)).card) (right : 2 ≤ (P.part (shore true)).card)
    (shores : ∀ i, 2 ≤ (Q.part (shore i)).card) (x a : Fin G.n)
    (px : P.region x = separator) (qx : Q.region x = separator) (qa : Q.region a = separator)
    (unique : ∀ w ∈ P.part (shore false), G.graph.Adj x w → w = a) : False := by
  classical
  have pne (i : Bool) : (P.part (shore i)).Nonempty := by
    apply Finset.card_pos.mp
    cases i <;> omega
  have strong (j : Bool) (h : 0 < (cell P Q (shore false) (shore j)).card) :
      6 ≤ (cell P Q (shore false) separator).card + (cell P Q separator separator).card +
        (cell P Q separator (shore j)).card := by
    let U := cell P Q (shore false) (shore j)
    have lower := five.2 _ _ (Finset.card_pos.mp h) (pne true)
      (separated_from_opposite P Q false j)
    have missed : x ∉ G.boundary U := by
      intro hx
      obtain ⟨_,w,hw,e⟩ := (mem_vertexBoundary _ _ _).mp hx
      have eq := unique w (Finset.inter_subset_left hw) e.symm
      have q := ((mem_cell _ _ _ _ _).mp hw).2
      simp [eq,qa] at q
    have inside : x ∈ cornerCover P Q false j := by
      simp [cornerCover,px,qx]
    have strict : G.boundary U ⊂ cornerCover P Q false j :=
      Finset.ssubset_iff_subset_ne.mpr ⟨boundary_subset_cover P Q false j,
        fun eq => missed (eq.symm ▸ inside)⟩
    have lt := Finset.card_lt_card strict
    change 5 ≤ (G.boundary U).card at lower
    rw [← cover_card]
    omega
  have weak (j : Bool) (h : 0 < (cell P Q (shore true) (shore j)).card) :
      5 ≤ (cell P Q (shore true) separator).card + (cell P Q separator separator).card +
        (cell P Q separator (shore j)).card := by
    rw [← cover_card]
    exact corner_lower P Q five true j (pne false) (Finset.card_pos.mp h)
  have common : 0 < (cell P Q separator separator).card :=
    Finset.card_pos.mpr ⟨x,(mem_cell _ _ _ _ _).mpr ⟨px,qx⟩⟩
  have rs := row_card P Q separator
  have cs := column_card P Q separator
  have ra := row_card P Q (shore false)
  have rc := row_card P Q (shore true)
  have cb := column_card P Q (shore false)
  have cd := column_card P Q (shore true)
  have sb := shores false
  have sd := shores true
  have ab := strong false
  have ad := strong true
  have cbound := weak false
  have dbound := weak true
  omega

theorem realize_separated (A B : Finset (Fin G.n)) (ha : A.Nonempty)
    (hb : B.Nonempty) (sep : G.Separated A B) (bound : (G.boundary A).card = 5) :
    ∃ P : Cut G, P.part (shore false) = A ∧ P.part separator = G.boundary A ∧
      B ⊆ P.part (shore true) := by
  obtain ⟨P,left,root,_⟩ := SixConnectivity.realize A ⟨ha,bound,B,hb,sep⟩
  refine ⟨P.toCut,left,root,?_⟩
  intro w hw
  apply (mem_part _ _ _).mpr
  cases h : P.region w with
  | separator =>
    have mem : w ∈ G.boundary A := root ▸ (mem_part _ _ _).mpr h
    obtain ⟨_,z,hz,edge⟩ := (mem_vertexBoundary _ _ _).mp mem
    exact (sep.2 z hz w hw edge).elim
  | shore b =>
    cases b with
    | false =>
      have mem : w ∈ A := left ▸ (mem_part _ _ _).mpr h
      exact (Finset.disjoint_left.mp sep.1 mem hw).elim
    | true => rfl

/-- Lemma 3.4. Contract the edge from a boundary vertex x to its unique
neighbour a in a five-fragment A. A separated set B supplies at least two
vertices on the opposite side. The edge-count estimate refers to this same
contraction. -/
theorem quasiFiveContraction (five : KConnected 5 G) {A B : Finset (Fin G.n)}
    (left : 3 ≤ A.card) (right : 2 ≤ B.card) (apart : G.Separated A B)
    (bound : (G.boundary A).card = 5) {x a : Fin G.n} (hx : x ∈ G.boundary A)
    (ha : a ∈ A) (edge : G.graph.Adj x a)
    (unique : ∀ w ∈ A, G.graph.Adj x w → w = a) :
    let H := edgeContraction edge
    H.n + 1 = G.n ∧ H.Minor G ∧ QuasiFiveConnected H ∧ H.Bilight ∧
      G.edges ≤ H.edges + 1 + G.trianglesOn x a := by
  obtain ⟨H,heq,order,minor,four,count,lift⟩ := contractEdgeWithCutLift edge five
  obtain ⟨P,pA,pS,pB⟩ := realize_separated A B ⟨a,ha⟩ (Finset.card_pos.mp (by omega)) apart bound
  have quasi : QuasiFiveConnected H := by
    refine ⟨four,?_⟩
    intro L R lsize rsize sep
    by_contra small
    obtain ⟨U,V,cu,cv,uv,ub,ux,ua⟩ := lift L R (Finset.card_pos.mp (by omega))
      (Finset.card_pos.mp (by omega)) sep (by omega)
    obtain ⟨Q,qU,qT,qV⟩ := realize_separated U V (Finset.card_pos.mp (by omega))
      (Finset.card_pos.mp (by omega)) uv ub
    apply no_crossing_unique five P Q (pS ▸ bound) (qT ▸ ub) (pA ▸ left)
      (right.trans (Finset.card_le_card pB)) _ x a
      ((mem_part _ _ _).mp (pS ▸ hx)) ((mem_part _ _ _).mp (qT ▸ ux))
      ((mem_part _ _ _).mp (qT ▸ ua)) (pA ▸ unique)
    intro j
    cases j with
    | false => rw [qU]; omega
    | true => exact (rsize.trans cv).trans (Finset.card_le_card qV)
  exact heq ▸ And.intro order ⟨minor,quasi,quasi.bilight,count⟩

end C21.Graph.LocalRooted
