import C21.FragmentEnd
import C21.Upper

/-! Root-labelled models, the rooted target theorem and its two-helper
companion, and their use on the two sides of an actual five-separation. -/

namespace C21.Graph.RootedSeparation

open C21
open FragmentEnd
open FragmentEnd.Region

variable {G : Graph}

def rootSet (r : Fin 5 ↪ Fin G.n) : Finset (Fin G.n) := Finset.univ.image r

@[simp] theorem mem_roots (r : Fin 5 ↪ Fin G.n) (x : Fin G.n) :
    x ∈ rootSet r ↔ ∃ i, r i = x := by simp [rootSet]

@[simp] theorem roots_card (r : Fin 5 ↪ Fin G.n) : (rootSet r).card = 5 := by
  simp [rootSet,Finset.card_image_of_injective _ r.injective]

/-- The open side A, together with the five labelled roots, is an induced
rooted graph: no nonroot in A has a neighbour outside its closed side. -/
structure Side (G : Graph) (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)) : Prop where
  disjoint : Disjoint A (rootSet r)
  boundary : G.boundary A ⊆ rootSet r

noncomputable def density (G : Graph) (A : Finset (Fin G.n)) : ℤ :=
  (G.incident A : ℤ) - 4 * (A.card : ℤ)

noncomputable def globalDensity (G : Graph) : ℤ := (G.edges : ℤ) - 4 * (G.n : ℤ)

def Light (G : Graph) (A : Finset (Fin G.n)) : Prop :=
  ∀ Z ⊆ A, (G.boundary Z).card ≤ 4 → density G Z ≤ 0

def rootGraph (G : Graph) (r : Fin 5 ↪ Fin G.n) : SimpleGraph (Fin 5) :=
  G.graph.comap r

noncomputable def edgeCount {V : Type} (H : SimpleGraph V) : ℕ := Nat.card H.edgeSet

private theorem edgeCount_finset {V : Type} (H : SimpleGraph V) [Fintype H.edgeSet] :
    edgeCount H = H.edgeFinset.card := by
  rw [edgeCount,Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card]

noncomputable def missing (G : Graph) (r : Fin 5 ↪ Fin G.n) : ℕ :=
  edgeCount (rootGraph G r)ᶜ

/-- Five roots are prescribed individually, and every bag of the displayed
minor, including any helper bags, stays inside the indicated closed side. -/
structure RootedModel {I : Type} (H : SimpleGraph I) (G : Graph)
    (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)) (slot : Fin 5 → I)
    extends Model H G.graph where
  rooted : ∀ i, bag (slot i) (r i)
  support : ∀ i x, bag i x → x ∈ A ∨ x ∈ rootSet r

def triangleAndEdge : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ ((i.val < 3) = (j.val < 3))
  symm := by rintro i j ⟨n,s⟩; exact ⟨n.symm,s.symm⟩
  loopless := fun _ h => h.1 rfl

/-- The labelled target classes from Dvořák, Theorem 4, including the
disjoint triangle and edge exception at density three. -/
noncomputable def Allowed (d : ℤ) (H : SimpleGraph (Fin 5)) : Prop :=
  edgeCount H = 0 ∨ (1 ≤ d ∧ edgeCount H ≤ 1) ∨ (2 ≤ d ∧ edgeCount H ≤ 3) ∨
  (3 ≤ d ∧ edgeCount H ≤ 4 ∧ ¬ Nonempty (H ≃g triangleAndEdge)) ∨
  (4 ≤ d ∧ edgeCount H ≤ 6) ∨ (5 ≤ d ∧ edgeCount H ≤ 8) ∨
  (6 ≤ d ∧ edgeCount H ≤ 9) ∨ 7 ≤ d

def RootedTargets : Prop := ∀ (G : Graph) (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)),
  Side G r A → Light G A → ∀ H : SimpleGraph (Fin 5), Allowed (density G A) H →
    Nonempty (RootedModel H G r A id)

def rootSlot (i : Fin 5) : Fin 7 := ⟨i.val,by omega⟩

def omitted (a b i j : Fin 7) : Prop := (i = a ∧ j = b) ∨ (i = b ∧ j = a)

def minusPair (a b : Fin 7) : SimpleGraph (Fin 7) where
  Adj i j := i ≠ j ∧ ¬omitted a b i j
  symm := by intro i j h; obtain ⟨n,x⟩ := h; exact ⟨n.symm,by unfold omitted at *; tauto⟩
  loopless := fun _ h => h.1 rfl

/-- The ten or eleven required contacts that involve at least one of the
two helpers. Slots 0 through 4 contain the corresponding original roots. -/
def helperGraph (a b : Fin 7) : SimpleGraph (Fin 7) where
  Adj i j := (minusPair a b).Adj i j ∧ (5 ≤ i.val ∨ 5 ≤ j.val)
  symm := by rintro i j ⟨h,z⟩; exact ⟨h.symm,z.symm⟩
  loopless := fun i h => (minusPair a b).loopless i h.1

def RootedHelpers : Prop := ∀ (G : Graph) (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)),
  Side G r A → Light G A → 2 ≤ density G A → ∃ a b : Fin 7,
    a ≠ b ∧ Nonempty (RootedModel (helperGraph a b) G r A rootSlot)

private theorem all_five_targets {H : SimpleGraph (Fin 5)} {d : ℤ}
    (bound : (edgeCount H : ℤ) + 3 ≤ 2*d) : Allowed d H := by
  unfold Allowed
  omega

/-- Retain existing edges between the prescribed roots and add exactly the
missing ones supplied by the labelled target model. -/
theorem rootedClique (targets : RootedTargets) (r : Fin 5 ↪ Fin G.n) (A)
    (side : Side G r A) (light : Light G A) (bound : (missing G r : ℤ)+3 ≤ 2*density G A) :
    Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) G r A id) := by
  classical
  obtain ⟨M⟩ := targets G r A side light (rootGraph G r)ᶜ (all_five_targets bound)
  refine ⟨{ toModel := { M.toModel with contact := ?_ }, rooted := M.rooted, support := M.support }⟩
  intro i j distinct
  have ne : i ≠ j := distinct
  by_cases edge : G.graph.Adj (r i) (r j)
  · exact ⟨r i,r j,M.rooted i,M.rooted j,edge⟩
  · exact M.contact ⟨ne,edge⟩

private theorem standard_minor (a b : Fin 7) (ab : a ≠ b) : IsMinor k7minus (minusPair a b) := by
  let s := Equiv.swap (0 : Fin 7) a
  let f := s.trans (Equiv.swap (s 1) b)
  have s0 : s 0 = a := Equiv.swap_apply_left _ _
  have diff : a ≠ s 1 := fun h => (by decide : (0 : Fin 7) ≠ 1) (s.injective (s0.trans h))
  have f0 : f 0 = a := by
    change Equiv.swap (s 1) b (s 0) = a
    rw [s0,Equiv.swap_apply_of_ne_of_ne diff ab]
  have f1 : f 1 = b := Equiv.swap_apply_left _ _
  refine ⟨Model.ofInjectiveHom f f.injective ?_⟩
  intro i j edge
  obtain ⟨ne,exc⟩ := edge
  refine ⟨f.injective.ne ne,?_⟩
  rintro (⟨i0,j1⟩ | ⟨i1,j0⟩)
  · exact exc (.inl ⟨f.injective (i0.trans f0.symm),f.injective (j1.trans f1.symm)⟩)
  · exact exc (.inr ⟨f.injective (i1.trans f1.symm),f.injective (j0.trans f0.symm)⟩)

/-- Join the bags at their actual common root. No connectivity or density
hypothesis is needed once the two side models have been constructed. -/
theorem glue {r : Fin 5 ↪ Fin G.n} {A B : Finset (Fin G.n)} (dis : Disjoint A B)
    {a b : Fin 7} (ab : a ≠ b)
    (K : RootedModel (⊤ : SimpleGraph (Fin 5)) G r A id)
    (H : RootedModel (helperGraph a b) G r B rootSlot) : IsMinor k7minus G.graph := by
  classical
  let bag (i : Fin 7) (x : Fin G.n) := H.bag i x ∨ ∃ k, rootSlot k = i ∧ K.bag k x
  have common {i k x} (hh : H.bag i x) (hk : K.bag k x) : i = rootSlot k := by
    have root : x ∈ rootSet r := by
      rcases H.support i x hh with h | h
      · rcases K.support k x hk with q | q
        · exact (Finset.disjoint_left.mp dis q h).elim
        · exact q
      · exact h
    obtain ⟨j,rfl⟩ := (mem_roots r x).mp root
    have kj : k = j := K.exclusive hk (K.rooted j)
    exact (H.exclusive hh (H.rooted j)).trans (congrArg rootSlot kj.symm)
  have attach {i x} (hx : bag i x) : ∃ y, H.bag i y ∧ Within G.graph (bag i) x y := by
    rcases hx with h | ⟨k,rfl,hk⟩
    · exact ⟨x,h,.refl (.inl h)⟩
    · exact ⟨r k,H.rooted k,(K.connected hk (K.rooted k)).mono (fun _ h => .inr ⟨k,rfl,h⟩)⟩
  apply IsMinor.trans (standard_minor a b ab)
  refine ⟨{ bag := bag, inhabited := ?_, exclusive := ?_, connected := ?_, contact := ?_ }⟩
  · intro i; obtain ⟨x,h⟩ := H.inhabited i; exact ⟨x,.inl h⟩
  · intro i j x hx hy
    rcases hx with h | ⟨k,rfl,kx⟩ <;> rcases hy with q | ⟨t,rfl,tx⟩
    · exact H.exclusive h q
    · exact common h tx
    · exact (common q kx).symm
    · exact congrArg rootSlot (K.exclusive kx tx)
  · intro i x y hx hy
    obtain ⟨u,hu,pu⟩ := attach hx
    obtain ⟨v,hv,pv⟩ := attach hy
    exact (pu.trans ((H.connected hu hv).mono (fun _ h => Or.inl h))).trans pv.reverse
  · intro i j edge
    by_cases small : i.val < 5 ∧ j.val < 5
    · let k : Fin 5 := ⟨i.val,small.1⟩
      let t : Fin 5 := ⟨j.val,small.2⟩
      have ht : k ≠ t := fun eq => edge.1 (congrArg rootSlot eq)
      obtain ⟨x,y,hx,hy,e⟩ := K.contact (show (⊤ : SimpleGraph (Fin 5)).Adj k t from ht)
      exact ⟨x,y,.inr ⟨k,rfl,hx⟩,.inr ⟨t,rfl,hy⟩,e⟩
    · obtain ⟨x,y,hx,hy,e⟩ := H.contact ⟨edge,by omega⟩
      exact ⟨x,y,.inl hx,.inl hy,e⟩

structure FiveCut (G : Graph) extends Cut G where
  roots : Fin 5 ↪ Fin G.n
  labels : toCut.part separator = rootSet roots

def FiveCut.openSide (P : FiveCut G) (b : Bool) := P.toCut.part (shore b)

private theorem in_part (P : Cut G) (i : Region) (x : Fin G.n) :
    x ∈ P.part i ↔ P.region x = i := by simp [Cut.part]

private theorem in_open (P : FiveCut G) (b : Bool) (x : Fin G.n) :
    x ∈ P.openSide b ↔ P.region x = shore b := in_part _ _ _

private theorem in_roots (P : FiveCut G) (x : Fin G.n) :
    x ∈ rootSet P.roots ↔ P.region x = separator := P.labels ▸ in_part _ _ _

/-- Every cut of order five admits a labelling of its separator. -/
theorem label_five_cut (P : Cut G) (order : (P.part separator).card = 5) :
    ∃ Q : FiveCut G, Q.toCut = P := by
  let e : Fin 5 ≃ ↥(P.part separator) := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,Fintype.card_coe,order])
  let r : Fin 5 ↪ Fin G.n := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨⟨P,r,?_⟩,rfl⟩
  ext x
  rw [mem_roots]
  constructor
  · intro h
    obtain ⟨j,hj⟩ := e.surjective ⟨x,h⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  · rintro ⟨j,rfl⟩
    exact (e j).property

theorem cutSide (P : FiveCut G) (b : Bool) : Side G P.roots (P.openSide b) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hr
    have := ((in_open P _ _).mp hx).symm.trans ((in_roots P x).mp hr)
    contradiction
  · intro x hx
    obtain ⟨outside,a,ha,edge⟩ := (mem_vertexBoundary _ _ _).mp hx
    apply (in_roots P x).mpr
    cases h : P.region x with
    | separator => rfl
    | shore k =>
      have eq := P.noCross ((in_open _ _ _).mp ha) h edge
      exact (outside ((in_open _ _ _).mpr (h.trans (congrArg shore eq.symm)))).elim

theorem opposite_separated (P : FiveCut G) (b : Bool) :
    G.Separated (P.openSide b) (P.openSide (!b)) := by
  have diff : b ≠ !b := by cases b <;> decide
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    exact diff (Region.shore.inj (((in_open _ _ _).mp hx).symm.trans ((in_open _ _ _).mp hy)))
  · intro x hx y hy e
    exact diff (P.noCross ((in_open _ _ _).mp hx) ((in_open _ _ _).mp hy) e)

theorem vertex_count (P : FiveCut G) (b : Bool) :
    (P.openSide b).card + (P.openSide (!b)).card + 5 = G.n := by
  let A := P.openSide b
  let B := P.openSide (!b)
  let S := rootSet P.roots
  have cover : (A ∪ B) ∪ S = Finset.univ := by
    ext x
    simp only [A,B,S,Finset.mem_union,in_open,in_roots,Finset.mem_univ,iff_true]
    cases h : P.region x with
    | separator => exact .inr rfl
    | shore k => cases b <;> cases k <;> simp
  have disj : Disjoint (A ∪ B) S :=
    Finset.disjoint_union_left.mpr ⟨(cutSide P b).disjoint,(cutSide P (!b)).disjoint⟩
  have h := congrArg Finset.card cover
  rw [Finset.card_union_of_disjoint disj,
      Finset.card_union_of_disjoint (opposite_separated P b).1] at h
  simpa [A,B,S] using h

private theorem root_edge_count (r : Fin 5 ↪ Fin G.n) :
    edgeCount (rootGraph G r) + missing G r = 10 := by
  classical
  have count (H : SimpleGraph (Fin 5)) : edgeCount H + edgeCount Hᶜ = 10 := by
    have dis : Disjoint H.edgeFinset (Hᶜ).edgeFinset :=
      SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right
    have combine : edgeCount H + edgeCount Hᶜ = edgeCount (H ⊔ Hᶜ) := by
      rw [edgeCount_finset H,edgeCount_finset Hᶜ,edgeCount_finset (H ⊔ Hᶜ),
          SimpleGraph.edgeFinset_sup,Finset.card_union_of_disjoint dis]
    rw [combine,sup_compl_eq_top,edgeCount_finset,SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  exact count (rootGraph G r)

private theorem vertex_incident {A : Finset (Fin G.n)} {x y : Fin G.n} :
    s(x,y) ∈ incidentEdges G.graph A ↔ G.graph.Adj x y ∧ (x ∈ A ∨ y ∈ A) := by
  rw [mem_incidentEdges]
  change (G.graph.Adj x y ∧ _) ↔ _
  simp only [Sym2.mem_iff]
  constructor
  · rintro ⟨edge,v,h,hx|hy⟩
    · exact ⟨edge,.inl (hx ▸ h)⟩
    · exact ⟨edge,.inr (hy ▸ h)⟩
  · rintro ⟨edge,h|h⟩
    · exact ⟨edge,x,h,.inl rfl⟩
    · exact ⟨edge,y,h,.inr rfl⟩

theorem edge_count (P : FiveCut G) (b : Bool) :
    G.incident (P.openSide b) + G.incident (P.openSide (!b)) +
      edgeCount (rootGraph G P.roots) = G.edges := by
  classical
  let A := incidentEdges G.graph (P.openSide b)
  let B := incidentEdges G.graph (P.openSide (!b))
  let R := (rootGraph G P.roots).edgeFinset.image (Sym2.map P.roots)
  have inR (x y : Fin G.n) : s(x,y) ∈ R ↔
      G.graph.Adj x y ∧ P.region x = separator ∧ P.region y = separator := by
    constructor
    · intro h
      obtain ⟨e,he,eq⟩ := Finset.mem_image.mp h
      induction e using Sym2.inductionOn with
      | _ i j =>
        have adj : G.graph.Adj (P.roots i) (P.roots j) := SimpleGraph.mem_edgeFinset.mp he
        have root (t : Fin 5) := (in_roots P (P.roots t)).mp ((mem_roots _ _).mpr ⟨t,rfl⟩)
        rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨adj,root i,root j⟩
        · exact ⟨adj.symm,root j,root i⟩
    · rintro ⟨edge,hx,hy⟩
      obtain ⟨i,rfl⟩ := (mem_roots _ _).mp ((in_roots P _).mpr hx)
      obtain ⟨j,rfl⟩ := (mem_roots _ _).mp ((in_roots P _).mpr hy)
      exact Finset.mem_image.mpr ⟨s(i,j),SimpleGraph.mem_edgeFinset.mpr edge,rfl⟩
  have inA (x y : Fin G.n) : s(x,y) ∈ A ↔
      G.graph.Adj x y ∧ (P.region x = shore b ∨ P.region y = shore b) := by
    simp only [A,vertex_incident,in_open]
  have inB (x y : Fin G.n) : s(x,y) ∈ B ↔
      G.graph.Adj x y ∧ (P.region x = shore (!b) ∨ P.region y = shore (!b)) := by
    simp only [B,vertex_incident,in_open]
  have disAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [inA,inB]
      rintro ⟨edge,hx|hy⟩ ⟨_,ux|uy⟩
      · have := Region.shore.inj (hx.symm.trans ux); cases b <;> contradiction
      · have := P.noCross hx uy edge; cases b <;> contradiction
      · have := P.noCross hy ux edge.symm; cases b <;> contradiction
      · have := Region.shore.inj (hy.symm.trans uy); cases b <;> contradiction
  have disR : Disjoint (A ∪ B) R := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [Finset.mem_union,inA,inB,inR]
      intro h q
      simp [q.2.1,q.2.2] at h
  have cover : (A ∪ B) ∪ R = G.graph.edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [Finset.mem_union,Finset.mem_union,inA,inB,inR,SimpleGraph.mem_edgeFinset]
      change _ ↔ G.graph.Adj x y
      cases hx : P.region x <;> cases hy : P.region y <;> cases b <;>
        first | rfl | (rename_i i j; cases i <;> cases j <;> simp) |
          (rename_i i; cases i <;> simp) | simp
  have countR : R.card = edgeCount (rootGraph G P.roots) :=
    (Finset.card_image_of_injective _ (Sym2.map.injective P.roots.injective)).trans
      (edgeCount_finset _).symm
  have counts := congrArg Finset.card cover
  rw [Finset.card_union_of_disjoint disR,Finset.card_union_of_disjoint disAB,countR] at counts
  exact counts

/-- Every vertex and edge is counted in the original finite graph. -/
theorem density_sum (P : FiveCut G) (b : Bool) :
    density G (P.openSide b) + density G (P.openSide (!b)) =
      globalDensity G + 10 + missing G P.roots := by
  have v := vertex_count P b
  have e := edge_count P b
  have r := root_edge_count P.roots
  unfold density globalDensity
  omega

/-- A heavy side makes the other side light in a minimum counterexample.
Given this structural input, the two labelled minor theorems orient every
five-cut; the larger density records the full slack in the host. -/
theorem orientation (P : FiveCut G) (targets : RootedTargets) (helpers : RootedHelpers)
    (free : ¬IsMinor k7minus G.graph) (dense : -7 ≤ globalDensity G)
    (opposite : ∀ b, 2 ≤ density G (P.openSide b) → Light G (P.openSide (!b))) :
    ∃ b, 2 ≤ density G (P.openSide b) ∧ density G (P.openSide (!b)) ≤ 1 ∧
      globalDensity G + 9 + (missing G P.roots : ℤ) ≤ density G (P.openSide b) := by
  obtain ⟨b,large⟩ : ∃ b : Bool, density G (P.openSide (!b)) ≤ density G (P.openSide b) := by
    rcases le_total (density G (P.openSide false)) (density G (P.openSide true)) with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have sum := density_sum P b
  have enough : (missing G P.roots : ℤ) + 3 ≤ 2*density G (P.openSide b) := by omega
  have heavy : 2 ≤ density G (P.openSide b) := by omega
  have low : density G (P.openSide (!b)) ≤ 1 := by
    by_contra h
    have other : 2 ≤ density G (P.openSide (!b)) := by omega
    have light : Light G (P.openSide b) := by simpa using opposite (!b) other
    obtain ⟨K⟩ := rootedClique targets P.roots _ (cutSide P b) light enough
    obtain ⟨i,j,ij,⟨H⟩⟩ := helpers G P.roots _ (cutSide P (!b)) (opposite b heavy) other
    exact free (glue (opposite_separated P b).1 ij K H)
  exact ⟨b,heavy,low,by omega⟩

private theorem density_empty : density G ∅ = 0 := by
  classical
  simp [density,incidentCount,incidentEdges]

theorem cut_light_of_five_connected (P : FiveCut G) (five : KConnected 5 G) (b : Bool)
    (hn : (P.openSide (!b)).Nonempty) : Light G (P.openSide b) := by
  intro Z sub bound
  rcases Z.eq_empty_or_nonempty with rfl | nz
  · rw [density_empty]
  · have opp := opposite_separated P b
    have sep : G.Separated Z (P.openSide (!b)) :=
      ⟨opp.1.mono_left sub,fun z hz y hy => opp.2 z (sub hz) y hy⟩
    have lower := five.2 Z _ nz hn sep
    omega

/-- On a proper cut of a five-connected graph the lightness required for
both rooted inputs follows immediately from the external boundary condition. -/
theorem orientation_of_five_connected (P : FiveCut G) (targets : RootedTargets)
    (helpers : RootedHelpers) (free : ¬IsMinor k7minus G.graph) (dense : -7 ≤ globalDensity G)
    (five : KConnected 5 G) (proper : ∀ b, (P.openSide b).Nonempty) :
    ∃ b, 2 ≤ density G (P.openSide b) ∧ density G (P.openSide (!b)) ≤ 1 ∧
      globalDensity G + 9 + (missing G P.roots : ℤ) ≤ density G (P.openSide b) :=
  orientation P targets helpers free dense fun b _ => cut_light_of_five_connected P five (!b) (proper _)

/-- A rooted model on a fragment and its actual external neighbourhood.
The index type may include the extra nonroot of a dart. -/
structure BoundaryModel {I : Type} (J : SimpleGraph I) (G : Graph) (Y : Finset (Fin G.n))
    (slot : ↥(G.boundary Y) → I) extends Model J G.graph where
  rooted : ∀ x, bag (slot x) x.val
  support : ∀ i x, bag i x → x ∈ Y ∪ G.boundary Y

/-- The four roots occupy slots 0 through 3, and slot 4 is the universal
nonroot. Root edges 01 and 12 form a three-vertex path. -/
def dart : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ (i = 4 ∨ j = 4 ∨
    (i = 1 ∧ (j = 0 ∨ j = 2)) ∨ (j = 1 ∧ (i = 0 ∨ i = 2)))
  symm := by rintro i j ⟨ne,h⟩; exact ⟨ne.symm,by tauto⟩
  loopless := fun _ h => h.1 rfl

def LocallyReducible (G : Graph) (Y : Finset (Fin G.n)) : Prop :=
  Y.Nonempty ∧ (G.boundary Y).card ≤ 4 ∧ density G Y ≤ 0 ∧
    (Nonempty (BoundaryModel (⊤ : SimpleGraph ↥(G.boundary Y)) G Y id) ∨
      (2 ≤ Y.card ∧ ∃ e : ↥(G.boundary Y) ≃ Fin 4,
        Nonempty (BoundaryModel dart G Y (fun x => (e x).castSucc))))

def Reducible (G : Graph) (Y : Finset (Fin G.n)) : Prop :=
  LocallyReducible G Y ∧ 3 ≤ Yᶜ.card

/-- The maximal-fragment reduction of Dvořák–Norin–Rahman, Lemma 3.3,
with the minor and size properties of the clique/dart replacement. -/
def MaximalReduction : Prop := ∀ (G : Graph) (Y : Finset (Fin G.n)), G.Bilight →
  Reducible G Y → (∀ Z, Y ⊂ Z → ¬Reducible G Z) →
  ∃ H : Graph, H.n < G.n ∧ 3 ≤ H.n ∧ H.Minor G ∧ H.Bilight ∧ globalDensity G ≤ globalDensity H

/-- Dvořák–Norin–Rahman, Corollary 4.2, restricted to either pattern
contained in a two-helper model. The host of the extraction is the
induced graph on E ∪ X, rooted at X; root-free neighbourhoods in E
are the original neighbourhoods because their external neighbours are in X. -/
def SmallRootExtraction : Prop := ∀ (G : Graph) (E X : Finset (Fin G.n)),
  Disjoint E X → G.boundary E ⊆ X → X.card ≤ 4 →
  (∀ Z ⊆ E, (G.boundary Z).card < X.card → density G Z ≤ 0) → density G E ≤ 0 →
  ∀ (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)), Side G r A →
  A ⊆ E → rootSet r ⊆ E ∪ X → ∀ i j : Fin 7, i ≠ j →
  RootedModel (helperGraph i j) G r A rootSlot → ∃ Y ⊆ E, A ⊆ Y ∧ LocallyReducible G Y

/-- The DNR maximal reducible-fragment replacement input (Lemma 3.3). -/
abbrev DNR_Reduction := MaximalReduction

/-- The DNR small-root extraction input (Corollary 4.2). -/
abbrev DNR_Extraction := SmallRootExtraction

theorem no_reducible (reduction : MaximalReduction) (minimal : MinBad 7 G) :
    ∀ Y, ¬Reducible G Y := by
  classical
  intro Y hy
  let candidates := Finset.univ.filter (fun Z : Finset (Fin G.n) => Reducible G Z)
  have eligible (Z : Finset (Fin G.n)) : Z ∈ candidates ↔ Reducible G Z := by simp [candidates]
  obtain ⟨Z,hZ,maximal⟩ := Finset.exists_max_image candidates Finset.card ⟨Y,(eligible _).mpr hy⟩
  obtain ⟨H,less,order,minor,bilight,dense⟩ := reduction G Z minimal.1.2.1 ((eligible _).mp hZ)
    (by
      intro W strict good
      have upper := maximal W ((eligible W).mpr good)
      exact (Nat.not_le_of_lt (Finset.card_lt_card strict)) upper)
  obtain ⟨_,_,large,free⟩ := minimal.1
  unfold globalDensity at dense
  exact minimal.2 H (.inl less) ⟨order,bilight,by omega,fun m => free (m.trans minor)⟩

private theorem positive_nonempty {A : Finset (Fin G.n)} (h : 0 < density G A) : A.Nonempty := by
  rcases A.eq_empty_or_nonempty with rfl | ne
  · rw [density_empty] at h; omega
  · exact ne

private theorem positive_closed_size {L : Finset (Fin G.n)} (h : 0 < density G L) :
    3 ≤ (L ∪ G.boundary L).card := by
  classical
  have ne := Finset.card_pos.mpr (positive_nonempty h)
  let C := L ∪ G.boundary L
  have both {x y : Fin G.n} (hx : x ∈ L) (edge : G.graph.Adj x y) : y ∈ C := by
    by_cases hy : y ∈ L
    · exact Finset.mem_union_left _ hy
    · exact Finset.mem_union_right _ ((mem_vertexBoundary _ _ _).mpr ⟨hy,x,hx,edge⟩)
  have sub : incidentEdges G.graph L ⊆ C.sym2 := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [vertex_incident,Finset.mk_mem_sym2_iff]
      rintro ⟨edge,hx|hy⟩
      · exact ⟨Finset.mem_union_left _ hx,both hx edge⟩
      · exact ⟨both hy edge.symm,Finset.mem_union_left _ hy⟩
  by_contra small
  have upper : C.card + 1 ≤ 3 := by change ¬3 ≤ C.card at small; omega
  have bound := Finset.card_le_card sub
  rw [Finset.card_sym2] at bound
  have upper' := Nat.choose_le_choose 2 upper
  have incident : G.incident L ≤ 3 := bound.trans (upper'.trans_eq (by decide))
  unfold density at h
  omega

/-- A positive fragment with small boundary forces the other member of an
anticomplete pair, and each of its small-boundary subsets, to be light. -/
theorem light_opposite_positive (bilight : G.Bilight) {L W : Finset (Fin G.n)}
    (sep : G.Separated L W) (small : (G.boundary L).card ≤ 4) (pos : 0 < density G L) :
    Light G W := by
  intro Z sub zbound
  by_contra high
  have zpos : 0 < density G Z := by omega
  have pair : G.Separated L Z :=
    ⟨sep.1.mono_right sub,fun a ha b hb => sep.2 a ha b (sub hb)⟩
  exact bilight L Z (positive_nonempty pos) (positive_nonempty zpos) pair small zbound
    (by change 4*L.card < G.incident L; unfold density at pos; omega)
    (by change 4*Z.card < G.incident Z; unfold density at zpos; omega)

/-- In a minimum counterexample, a failure of opposite lightness produces
a specific small rooted enclosing graph. Extraction and maximal reduction
then give a smaller counterexample. -/
theorem opposite_light (P : FiveCut G) (helpers : RootedHelpers)
    (extract : SmallRootExtraction) (reduction : MaximalReduction) (minimal : MinBad 7 G)
    (b : Bool) (heavy : 2 ≤ density G (P.openSide b)) : Light G (P.openSide (!b)) := by
  classical
  intro L sub small
  by_contra bad
  have pos : 0 < density G L := by omega
  let X := G.boundary L
  let E := (L ∪ X)ᶜ
  have inE (x : Fin G.n) : x ∈ E ↔ x ∉ L ∧ x ∉ X := by simp [E]
  have sepLA : G.Separated L (P.openSide b) := by
    have opp := opposite_separated P (!b)
    simp only [Bool.not_not] at opp
    exact ⟨opp.1.mono_left sub,fun x hx y hy => opp.2 x (sub hx) y hy⟩
  have inc : P.openSide b ⊆ E := by
    intro x hx
    refine (inE x).mpr ⟨fun h => Finset.disjoint_left.mp sepLA.1 h hx,?_⟩
    intro h
    obtain ⟨_,a,ha,e⟩ := (mem_vertexBoundary _ _ _).mp h
    exact sepLA.2 a ha x hx e
  have sepLE : G.Separated L E := by
    refine ⟨Finset.disjoint_left.mpr (fun {x} h e => ((inE x).mp e).1 h),?_⟩
    intro x hx y hy e
    exact ((inE y).mp hy).2 ((mem_vertexBoundary _ _ _).mpr ⟨((inE y).mp hy).1,x,hx,e⟩)
  have edgesE : G.boundary E ⊆ X := by
    intro x hx
    obtain ⟨outside,y,hy,edge⟩ := (mem_vertexBoundary _ _ _).mp hx
    by_cases inX : x ∈ X
    · exact inX
    have notL : x ∉ L := fun h => sepLE.2 x h y hy edge.symm
    exact (outside ((inE _).mpr ⟨notL,inX⟩)).elim
  have lightE := light_opposite_positive minimal.1.2.1 sepLE small pos
  have lightA := light_opposite_positive minimal.1.2.1 sepLA small pos
  obtain ⟨i,j,ij,⟨H⟩⟩ := helpers G P.roots _ (cutSide P b) lightA heavy
  have disEX : Disjoint E X := Finset.disjoint_left.mpr (fun {x} he hx => ((inE x).mp he).2 hx)
  have roots : rootSet P.roots ⊆ E ∪ X := by
    intro x hx
    by_cases h : x ∈ X
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ ((inE x).mpr ⟨fun l =>
        Finset.disjoint_left.mp (cutSide P (!b)).disjoint (sub l) hx,h⟩)
  obtain ⟨Y,ys,_,red⟩ := extract G E X disEX edgesE small
    (fun Z hz hb => lightE Z hz ((Nat.le_of_lt hb).trans small))
    (lightE E (fun _ h => h) ((Finset.card_le_card edgesE).trans small))
    P.roots _ (cutSide P b) inc roots i j ij H
  have outside : L ∪ X ⊆ Yᶜ := by
    intro x hx
    apply Finset.mem_compl.mpr
    intro hy
    exact (Finset.mem_compl.mp (ys hy)) hx
  exact no_reducible reduction minimal Y ⟨red,(positive_closed_size pos).trans (Finset.card_le_card outside)⟩

theorem orientation_minBad (P : FiveCut G) (targets : RootedTargets) (helpers : RootedHelpers)
    (extract : SmallRootExtraction) (reduction : MaximalReduction) (minimal : MinBad 7 G) :
    ∃ b, 2 ≤ density G (P.openSide b) ∧ density G (P.openSide (!b)) ≤ 1 ∧
      globalDensity G + 9 + (missing G P.roots : ℤ) ≤ density G (P.openSide b) := by
  have bound := minimal.1.2.2.1
  apply orientation P targets helpers minimal.1.2.2.2 (by unfold globalDensity; omega)
  exact opposite_light P helpers extract reduction minimal

end C21.Graph.RootedSeparation
