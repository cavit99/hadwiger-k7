module

public import Paper2.RuralCycleCuts
public import Paper2.ClawEuler
public import Paper2.RuralAlternatingMinor

/-! A facial cycle of a four-connected graph does not separate its
complement when the universal fan over the cycle is planar. -/

@[expose] public section

namespace Paper2.RuralStrip

open Set SimpleGraph

variable {m : ℕ}

/-- The open arc from the first index to the second, read cyclically. -/
def openRimArc (a b x : Fin m) : Prop :=
  if a < b then a < x ∧ x < b else a < x ∨ x < b

def closedRimArc (a b x : Fin m) : Prop :=
  x = a ∨ x = b ∨ openRimArc a b x

/-- Cyclic alternation of the two pairs `a,b` and `x,y`. -/
def rimAlternation (a x b y : Fin m) : Prop :=
  (a < x ∧ x < b ∧ b < y) ∨ (x < b ∧ b < y ∧ y < a) ∨
    (b < y ∧ y < a ∧ a < x) ∨ (y < a ∧ a < x ∧ x < b)

theorem alternate_of_arc {a x b y : Fin m}
    (hx : openRimArc a b x) (hy : ¬ closedRimArc a b y) :
    rimAlternation a x b y := by
  have hya : y ≠ a := fun he => hy (Or.inl he)
  have hyb : y ≠ b := fun he => hy (Or.inr (Or.inl he))
  have hy' : ¬ openRimArc a b y := fun h => hy (Or.inr (Or.inr h))
  unfold openRimArc at hx hy'
  unfold rimAlternation
  by_cases h : a < b
  · rw [ite_eq_left h] at hx hy'
    rcases lt_or_gt_of_ne hya with h₀ | h₀
    · exact Or.inr (Or.inr (Or.inr ⟨h₀,hx⟩))
    · exact Or.inl ⟨hx.1,hx.2,lt_of_le_of_ne (not_lt.mp (fun h₁ => hy' ⟨h₀,h₁⟩)) hyb.symm⟩
  · rw [ite_eq_right h] at hx hy'
    have hby : b < y := lt_of_le_of_ne (not_lt.mp (fun hx => hy' (Or.inr hx))) hyb.symm
    have hya' : y < a := lt_of_le_of_ne (not_lt.mp (fun hx => hy' (Or.inl hx))) hya
    exact hx.elim (fun hx => Or.inr (Or.inr (Or.inl ⟨hby,hya',hx⟩)))
      (fun hx => Or.inr (Or.inl ⟨hx,hby,hya'⟩))

theorem exists_gap_between_contacts (S : Set (Fin m)) (hS : 2 ≤ S.ncard)
    {x : Fin m} (hx : x ∉ S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ openRimArc a b x ∧ ∀ y ∈ S, ¬ openRimArc a b y := by
  classical
  let Z := (Set.toFinite S).toFinset
  have hZ : 2 ≤ Z.card := by
    rw [Set.ncard_eq_toFinset_card] at hS
    exact hS
  let L := Z.filter (· < x)
  let R := Z.filter (x < ·)
  have above_or_below {i : Fin m} (hi : i ∈ Z) : i < x ∨ x < i :=
    lt_or_gt_of_ne (fun h => hx ((Set.toFinite S).mem_toFinset.mp (h ▸ hi)))
  have outside (ha : ¬ L.Nonempty ∨ ¬ R.Nonempty) :
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ openRimArc a b x ∧ ∀ y ∈ S, ¬ openRimArc a b y := by
    have ne : Z.Nonempty := Finset.card_pos.mp (by omega)
    let a := Z.max' ne
    let b := Z.min' ne
    have hma : a ∈ Z := Finset.max'_mem _ _
    have hmb : b ∈ Z := Finset.min'_mem _ _
    have hmin (y : Fin m) (hy : y ∈ Z) : b ≤ y := Finset.min'_le _ _ hy
    have hmax (y : Fin m) (hy : y ∈ Z) : y ≤ a := Finset.le_max' _ _ hy
    have diff : a ≠ b := by
      intro he
      have hsub : Z ⊆ {a} := by
        intro y hy
        exact Finset.mem_singleton.mpr (le_antisymm (hmax y hy) (he.symm ▸ hmin y hy))
      have hc := Finset.card_le_card hsub
      simp at hc
      omega
    have nba : ¬ a < b := not_lt_of_ge (hmin a hma)
    refine ⟨a,(Set.toFinite S).mem_toFinset.mp hma,b,(Set.toFinite S).mem_toFinset.mp hmb,diff,?_,?_⟩
    · rw [openRimArc,ite_eq_right nba]
      rcases ha with hl | hr
      · exact Or.inr ((above_or_below hmb).resolve_left (fun h => hl ⟨b,Finset.mem_filter.mpr ⟨hmb,h⟩⟩))
      · exact Or.inl ((above_or_below hma).resolve_right (fun h => hr ⟨a,Finset.mem_filter.mpr ⟨hma,h⟩⟩))
    · intro y hy
      have hy' := (Set.toFinite S).mem_toFinset.mpr hy
      rw [openRimArc,ite_eq_right nba]
      exact fun h => h.elim (not_lt_of_ge (hmax y hy')) (not_lt_of_ge (hmin y hy'))
  by_cases hL : L.Nonempty
  · by_cases hR : R.Nonempty
    · let a := L.max' hL
      let b := R.min' hR
      have hma := Finset.mem_filter.mp (Finset.max'_mem L hL)
      have hmb := Finset.mem_filter.mp (Finset.min'_mem R hR)
      have hab : a < b := hma.2.trans hmb.2
      refine ⟨a,(Set.toFinite S).mem_toFinset.mp hma.1,b,(Set.toFinite S).mem_toFinset.mp hmb.1,
        hab.ne,?_,?_⟩
      · rw [openRimArc,ite_eq_left hab]
        exact ⟨hma.2,hmb.2⟩
      · intro y hy
        have hy' := (Set.toFinite S).mem_toFinset.mpr hy
        rw [openRimArc,ite_eq_left hab]
        intro hyArc
        rcases above_or_below hy' with he | he
        · exact (not_lt_of_ge (Finset.le_max' L y (Finset.mem_filter.mpr ⟨hy',he⟩))) hyArc.1
        · exact (not_lt_of_ge (Finset.min'_le R y (Finset.mem_filter.mpr ⟨hy',he⟩))) hyArc.2
    · exact outside (Or.inr hR)
  · exact outside (Or.inl hL)

theorem exists_four_ordered_contacts (S : Set (Fin m)) (hS : 4 ≤ S.ncard) :
    ∃ a ∈ S, ∃ x ∈ S, ∃ b ∈ S, ∃ y ∈ S, a < x ∧ x < b ∧ b < y := by
  classical
  let Z := (Set.toFinite S).toFinset
  have hZ : 4 ≤ Z.card := by
    rw [Set.ncard_eq_toFinset_card] at hS
    exact hS
  let e : Fin 4 ↪o Fin m := (Fin.castLEOrderEmb hZ).trans (Z.orderEmbOfFin rfl)
  have inside (i : Fin 4) : e i ∈ S :=
    (Set.toFinite S).mem_toFinset.mp (Z.orderEmbOfFin_mem rfl (i.castLE hZ))
  refine ⟨e 0,inside 0,e 1,inside 1,e 2,inside 2,e 3,inside 3,?_⟩
  exact ⟨e.strictMono (by decide),e.strictMono (by decide),e.strictMono (by decide)⟩

section Components

variable {V : Type} {J : SimpleGraph V} (p : Fin m ↪ V)

abbrev RimComponents := (J.induce (range p)ᶜ).ConnectedComponent

def RimComponents.carrier (K : RimComponents (J := J) p) : Set V := Subtype.val '' K.supp

def RimComponents.contacts (K : RimComponents (J := J) p) : Set (Fin m) :=
  {i | ∃ x ∈ K.carrier p, J.Adj x (p i)}

theorem RimComponents.carrier_nonempty (K : RimComponents (J := J) p) : (K.carrier p).Nonempty :=
  K.nonempty_supp.image _

theorem RimComponents.carrier_compl (K : RimComponents (J := J) p) :
    K.carrier p ⊆ (range p)ᶜ := by
  rintro x ⟨y,_,rfl⟩
  exact y.property

theorem RimComponents.carriers_disjoint {K L : RimComponents (J := J) p} (hne : K ≠ L) :
    Disjoint (K.carrier p) (L.carrier p) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
  have eq : v = u := Subtype.ext he
  exact hne (ConnectedComponent.eq_of_common_vertex hu (eq ▸ hv))

theorem RimComponents.edge_stays_in_carrier (K : RimComponents (J := J) p) {x y : V}
    (hx : x ∈ K.carrier p) (hy : y ∉ range p) (h : J.Adj x y) : y ∈ K.carrier p := by
  obtain ⟨u,hu,rfl⟩ := hx
  let v : ↥((range p)ᶜ : Set V) := ⟨y,hy⟩
  exact ⟨v,K.mem_supp_of_adj_mem_supp hu (show (J.induce (range p)ᶜ).Adj u v from h),rfl⟩

theorem RimComponents.contacts_ge_four [Finite V] (hJ : IsKConnected 4 J)
    {K L : RimComponents (J := J) p} (hne : K ≠ L) : 4 ≤ (K.contacts p).ncard := by
  let T := p '' K.contacts p
  let A := K.carrier p
  let B := (A ∪ T)ᶜ
  have hA := K.carrier_nonempty p
  have hB : B.Nonempty := by
    obtain ⟨x,hx⟩ := L.carrier_nonempty p
    refine ⟨x,?_⟩
    rintro (h | ⟨i,_,rfl⟩)
    · exact Set.disjoint_left.mp (RimComponents.carriers_disjoint p hne) h hx
    · exact L.carrier_compl p hx (mem_range_self i)
  have hd : Disjoint A B := Set.disjoint_left.mpr (fun _ ha hb => hb (Or.inl ha))
  have closed (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) (e : J.Adj x y) : False := by
    by_cases hp : y ∈ range p
    · obtain ⟨i,rfl⟩ := hp
      exact hy (Or.inr ⟨i,⟨x,hx,e⟩,rfl⟩)
    · exact hy (Or.inl (K.edge_stays_in_carrier p hx hp e))
  have bound := hJ.2 A B hA hB hd closed
  have hs : (A ∪ B)ᶜ ⊆ T := by
    intro x hx
    by_contra hn
    exact hx (Or.inr (fun h => h.elim (fun hA => hx (Or.inl hA)) hn))
  have card := bound.trans (Set.ncard_le_ncard hs)
  rwa [Set.ncard_image_of_injective _ p.injective] at card

/-- Every other component attaching in a gap of the chosen component
has all its contacts in that closed arc. The two ends separate the
gap unless an exterior component or a real chord alternates. -/
theorem connected_complement_of_no_rim_alternation [Finite V]
    (hJ : IsKConnected 4 J) (outside : ((range p)ᶜ : Set V).Nonempty)
    (noComponents : ∀ {K L : RimComponents (J := J) p}, K ≠ L →
      ∀ {a x b y : Fin m}, rimAlternation a x b y →
        a ∈ K.contacts p → b ∈ K.contacts p → x ∈ L.contacts p → y ∈ L.contacts p → False)
    (noChord : ∀ (K : RimComponents (J := J) p) {a x b y : Fin m}, rimAlternation a x b y →
      a ∈ K.contacts p → b ∈ K.contacts p → ¬ J.Adj (p x) (p y)) :
    (J.induce (range p)ᶜ).Connected := by
  classical
  apply (connected_iff_exists_forall_reachable _).mpr
  obtain ⟨x,hx⟩ := outside
  let u : ↥((range p)ᶜ : Set V) := ⟨x,hx⟩
  let K : RimComponents (J := J) p := (J.induce (range p)ᶜ).connectedComponentMk u
  refine ⟨u, fun v => ?_⟩
  by_contra no
  let L : RimComponents (J := J) p := (J.induce (range p)ᶜ).connectedComponentMk v
  have ne : K ≠ L := fun h => no (ConnectedComponent.exact h)
  have cardK := RimComponents.contacts_ge_four p hJ ne
  have cardL := RimComponents.contacts_ge_four p hJ ne.symm
  have diff : ¬ L.contacts p ⊆ K.contacts p := by
    intro h
    obtain ⟨a,ha,x,hx,b,hb,y,hy,order⟩ := exists_four_ordered_contacts _ cardL
    exact noComponents ne (Or.inl order) (h ha) (h hb) hx hy
  obtain ⟨x,hx,hxNot⟩ := Set.not_subset.mp diff
  obtain ⟨a,ha,b,hb,ab,inside,gap⟩ := exists_gap_between_contacts _ (by omega) hxNot
  let W : Set V := p '' {z | openRimArc a b z} ∪
    ⋃ (M : RimComponents (J := J) p) (_ : ∃ z ∈ M.contacts p, openRimArc a b z), M.carrier p
  let Z : Set V := {p a,p b}
  let F := (W ∪ Z)ᶜ
  have hW : W.Nonempty := ⟨p x,Or.inl ⟨x,inside,rfl⟩⟩
  have disjointK : Disjoint (K.carrier p) W := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    rcases hw with ⟨i,_,rfl⟩ | hm
    · exact K.carrier_compl p hz (mem_range_self i)
    · obtain ⟨M,hM⟩ := mem_iUnion.mp hm
      obtain ⟨⟨i,hi,hiw⟩,hzm⟩ := mem_iUnion.mp hM
      have hne : K ≠ M := fun h => gap i (h.symm ▸ hi) hiw
      exact Set.disjoint_left.mp (RimComponents.carriers_disjoint p hne) hz hzm
  have hF : F.Nonempty := by
    obtain ⟨z,hz⟩ := K.carrier_nonempty p
    refine ⟨z,?_⟩
    rintro (h | h)
    · exact Set.disjoint_left.mp disjointK hz h
    · have hp : z ∈ range p := by
        rcases h with h | h
        · exact ⟨a,h.symm⟩
        · exact ⟨b,h.symm⟩
      exact K.carrier_compl p hz hp
  have noEdges (s : V) (hs : s ∈ W) (t : V) (ht : t ∈ F) (e : J.Adj s t) : False := by
    have outArc {i : Fin m} (hi : p i ∈ F) : ¬ closedRimArc a b i := by
      rintro (rfl | rfl | hw)
      · exact hi (Or.inr (Or.inl rfl))
      · exact hi (Or.inr (Or.inr rfl))
      · exact hi (Or.inl (Or.inl ⟨i,hw,rfl⟩))
    rcases hs with ⟨i,hi,rfl⟩ | hm
    · by_cases ht' : t ∈ range p
      · obtain ⟨j,rfl⟩ := ht'
        exact noChord K (alternate_of_arc hi (outArc ht)) ha hb e
      · let z : ↥((range p)ᶜ : Set V) := ⟨t,ht'⟩
        let M : RimComponents (J := J) p := (J.induce (range p)ᶜ).connectedComponentMk z
        have mt : t ∈ M.carrier p := ⟨z,ConnectedComponent.connectedComponentMk_mem,rfl⟩
        exact ht (Or.inl (Or.inr (mem_iUnion.mpr ⟨M,mem_iUnion.mpr ⟨⟨i,⟨t,mt,e.symm⟩,hi⟩,mt⟩⟩)))
    · obtain ⟨M,hM⟩ := mem_iUnion.mp hm
      obtain ⟨⟨i,hi,hiw⟩,hs⟩ := mem_iUnion.mp hM
      by_cases ht' : t ∈ range p
      · obtain ⟨j,rfl⟩ := ht'
        have hne : K ≠ M := fun h => gap i (h.symm ▸ hi) hiw
        exact noComponents hne (alternate_of_arc hiw (outArc ht)) ha hb hi ⟨s,hs,e⟩
      · exact ht (Or.inl (Or.inr (mem_iUnion.mpr ⟨M,mem_iUnion.mpr
          ⟨⟨i,hi,hiw⟩, M.edge_stays_in_carrier p hs ht' e⟩⟩)))
  have sep := hJ.2 W F hW hF (Set.disjoint_left.mpr (fun _ hW hF => hF (Or.inl hW))) noEdges
  have hsub : (W ∪ F)ᶜ ⊆ Z := by
    intro z hz
    by_contra hn
    exact hz (Or.inr (fun he => he.elim (fun hw => hz (Or.inl hw)) hn))
  have bound := sep.trans (Set.ncard_le_ncard hsub)
  have hcard : Z.ncard = 2 := Set.ncard_pair (p.injective.ne ab)
  omega

end Components

section FacialRim

variable {V : Type} {J : SimpleGraph V} {v : V}

theorem RimComponents.carrier_connected {p : Fin m ↪ V} (K : RimComponents (J := J) p) :
    (J.induce (K.carrier p)).Connected := by
  let incl : K.toSimpleGraph →g J.induce (K.carrier p) :=
    ⟨fun x => ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩,fun h => h⟩
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨incl ⟨K.out,K.out_eq⟩,?_⟩
  rintro ⟨x,⟨y,hy,rfl⟩⟩
  exact (K.connected_toSimpleGraph.preconnected ⟨K.out,K.out_eq⟩ ⟨y,hy⟩).map incl

def RimComponents.chord {c : J.Walk v v} (hc : c.IsCycle)
    (K : RimComponents (J := J) (rimEnumeration hc)) {a b : Fin c.length}
    (ha : a ∈ K.contacts (rimEnumeration hc)) (hb : b ∈ K.contacts (rimEnumeration hc)) :
    RimChord J (walkVertices c) (c.getVert a.val) (c.getVert b.val) := by
  have hOutside : Disjoint (K.carrier (rimEnumeration hc)) (walkVertices c) := by
    rw [← rimEnumeration_range hc]
    exact Set.disjoint_left.mpr (fun _ hx hy => K.carrier_compl _ hx hy)
  have conn (i : Fin c.length) (hi : i ∈ K.contacts (rimEnumeration hc)) :
      (J.induce (insert (c.getVert i.val) (K.carrier (rimEnumeration hc)))).Connected := by
    obtain ⟨x,hx,he⟩ := hi
    exact J.connected_induce_union (singleton_induce_connected J (c.getVert i.val)).preconnected
      (K.carrier_connected).preconnected (Set.mem_singleton _) hx he.symm
  refine ⟨K.carrier _,hOutside,conn a ha,?_,conn b hb,?_⟩
  · obtain ⟨x,hx,he⟩ := hb
    exact ⟨x,Or.inr hx,he⟩
  · obtain ⟨x,hx,he⟩ := ha
    exact ⟨x,Or.inr hx,he⟩

private theorem linear_alternating_k5 {c : J.Walk v v} (hc : c.IsCycle)
    {a x b y : Fin c.length} (hab : a < x ∧ x < b ∧ b < y)
    (P : RimChord J (walkVertices c) (c.getVert a.val) (c.getVert b.val))
    (Q : RimChord J (walkVertices c) (c.getVert x.val) (c.getVert y.val))
    (hd : Disjoint P.extra Q.extra) :
    IsMinor (clique 5) (ClawAugmentation.exteriorFan J (walkVertices c)) := by
  let pos (i : Fin 4) := if i = 0 then a.val else if i = 1 then x.val else if i = 2 then b.val else y.val
  have order : StrictMono pos := Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    fin_cases i
    · exact hab.1
    · exact hab.2.1
    · exact hab.2.2)
  have inside (i : Fin 4) : pos i < c.length := by
    fin_cases i
    · exact a.isLt
    · exact x.isLt
    · exact b.isLt
    · exact y.isLt
  exact alternating_rim_has_k5 hc pos order inside P Q hd

theorem cyclic_alternating_k5 {c : J.Walk v v} (hc : c.IsCycle)
    {a x b y : Fin c.length} (order : rimAlternation a x b y)
    (P : RimChord J (walkVertices c) (c.getVert a.val) (c.getVert b.val))
    (Q : RimChord J (walkVertices c) (c.getVert x.val) (c.getVert y.val))
    (hd : Disjoint P.extra Q.extra) :
    IsMinor (clique 5) (ClawAugmentation.exteriorFan J (walkVertices c)) := by
  rcases order with h | h | h | h
  · exact linear_alternating_k5 hc h P Q hd
  · exact linear_alternating_k5 hc h Q P.reverse hd.symm
  · exact linear_alternating_k5 hc h P.reverse Q.reverse hd
  · exact linear_alternating_k5 hc h Q.reverse P hd.symm

/-- With no vertices behind the facial cycle, the universal fan and
the minimum degree four contradict Euler's edge bound. -/
theorem off_rim_nonempty [Finite V] (input : BoundedTwExternalInputs) (hJ : IsKConnected 4 J)
    (rim : Set V) (planar : IsPlanar (ClawAugmentation.exteriorFan J rim)) :
    (rimᶜ : Set V).Nonempty := by
  by_contra hn
  have hR : rim = univ := Set.eq_univ_iff_forall.mpr
    (fun x => Classical.byContradiction (fun h => hn ⟨x,h⟩))
  have degree := edges_ge_of_minDegree (G := J) hJ.minDegree
  have hCard : order (V ⊕ Unit) = order V + 1 := by simp [order,Nat.card_sum]
  have n := hJ.1
  have enough : 3 ≤ order (V ⊕ Unit) := by omega
  have bound := (input.Euler _ enough planar).1
  rw [hCard,ClawAugmentation.exteriorFan_edge_count,hR,Set.ncard_univ] at bound
  change edgeCount J + order V ≤ 3 * (order V + 1) - 6 at bound
  omega

/-- The complement of a literal facial cycle is connected. The
planarity input is the drawing of its universal facial fan. -/
theorem connected_off_facial_cycle [Finite V] (input : BoundedTwExternalInputs) (hJ : IsKConnected 4 J)
    {c : J.Walk v v} (hc : c.IsCycle)
    (planar : IsPlanar (ClawAugmentation.exteriorFan J (walkVertices c))) :
    (J.induce (walkVertices c)ᶜ).Connected := by
  have hFree := input.Wagner1937 _ planar
  have inside := off_rim_nonempty input hJ _ planar
  rw [← rimEnumeration_range hc] at inside ⊢
  apply connected_complement_of_no_rim_alternation (rimEnumeration hc) hJ inside
  · intro K L hne a x b y order ha hb hx hy
    exact hFree (cyclic_alternating_k5 hc order (K.chord hc ha hb) (L.chord hc hx hy)
      (RimComponents.carriers_disjoint _ hne))
  · intro K a x b y order ha hb e
    exact hFree (cyclic_alternating_k5 hc order (K.chord hc ha hb) (RimChord.of_edge e)
      (by simp [RimChord.of_edge]))

end FacialRim

end Paper2.RuralStrip
