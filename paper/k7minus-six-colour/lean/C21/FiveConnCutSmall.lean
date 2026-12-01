import C21.FiveConnCut
import C21.FiveConnBase
import C21.FiveConnDegFive

/-! Small closed sides in Proposition 5.4. Filling different missing root
pairs gives two minors on the same vertex set. -/

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd BilightGlobal

private abbrev shape (b : Bool) : SimpleGraph (Fin 8) := EightCases.shape (if b then 14 else 19)

private def octLabel (i : Fin 8) : Fin 4 × Bool := (⟨i.val/2,by omega⟩,i.val%2 == 1)

private theorem octIso : Nonempty (shape false ≃g crossPolytope) := by
  have inj : ∀ i j, octLabel i = octLabel j → i = j := by decide
  have sur : ∀ x, ∃ i, octLabel i = x := by decide
  refine ⟨{ toEquiv := Equiv.ofBijective octLabel ⟨fun _ _ h => inj _ _ h,sur⟩, map_rel_iff' := ?_ }⟩
  change ∀ {i j : Fin 8}, crossPolytope.Adj (octLabel i) (octLabel j) ↔ (shape false).Adj i j
  decide

private theorem exception_at_eight (H : SimpleGraph (Fin 8)) [DecidableRel H.Adj]
    (dense : 24 ≤ H.edgeFinset.card) (free : ¬IsMinor k7minus H) :
    ∃ b : Bool, Nonempty (H ≃g shape b) := by
  rcases (SmallOrder.eightFreeIff H dense).mp free with a | a
  · obtain ⟨iso⟩ := a
    obtain ⟨f⟩ := octIso
    exact ⟨false,⟨iso.trans f.symm⟩⟩
  · exact ⟨true,a⟩

private theorem exceptionalShape (J : Graph) (eight : J.n = 8) (dense : 24 ≤ J.edges)
    (free : ¬IsMinor k7minus J.graph) : ∃ b : Bool, Nonempty (J.graph ≃g shape b) := by
  classical
  obtain ⟨n,H⟩ := J
  change n = 8 at eight
  subst n
  exact exception_at_eight H dense free

/-- Remove the first filled pair and fill the alternative pair. -/
private def switched (b : Bool) (x y i j : Fin 8) : SimpleGraph (Fin 8) where
  Adj u v := ((shape b).Adj u v ∧ s(u,v) ≠ s(x,y)) ∨ (s(u,v) = s(i,j) ∧ u ≠ v)
  symm u v h := by
    rcases h with ⟨a,n⟩ | ⟨e,d⟩
    · exact .inl ⟨a.symm,by rwa [show s(v,u) = s(u,v) from Sym2.eq_swap]⟩
    · exact .inr ⟨by rwa [show s(v,u) = s(u,v) from Sym2.eq_swap],d.symm⟩
  loopless _ h := h.elim (fun h => h.1.ne rfl) (fun h => h.2 rfl)

private instance (b : Bool) (x y i j : Fin 8) : DecidableRel (switched b x y i j).Adj :=
  fun _ _ => inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

private theorem otherRootPair : ∀ (b : Bool) (S : Finset (Fin 8)), S.card = 5 →
    (∀ i ∉ S, 6 ≤ (shape b).degree i) → ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬(shape b).Adj i j := by
  native_decide

private theorem switch_counts : ∀ (b : Bool) (x y i j : Fin 8),
    (shape b).Adj x y → i ≠ j → ¬(shape b).Adj i j →
    let K := switched b x y i j
    24 ≤ K.edgeFinset.card ∧ (∃ w, K.degree w = 6) ∧ ∃ w, K.degree w = 7 := by
  native_decide

private theorem degree_shapes : (∀ w, (shape false).degree w ≠ 7) ∧
    (∀ w, (shape true).degree w ≠ 6) := by decide

private theorem switch_minor (b : Bool) {x y i j : Fin 8}
    (old : (shape b).Adj x y) (ne : i ≠ j) (absent : ¬(shape b).Adj i j) :
    IsMinor k7minus (switched b x y i j) := by
  classical
  obtain ⟨dense,⟨u,six⟩,v,seven⟩ := switch_counts b x y i j old ne absent
  by_contra no
  obtain ⟨c,⟨e⟩⟩ := exception_at_eight _ dense no
  cases c with
  | false => exact degree_shapes.1 (e v) (by
      have size := Fintype.card_congr (e.mapNeighborSet v)
      simp only [SimpleGraph.card_neighborSet_eq_degree] at size
      exact size.symm.trans seven)
  | true => exact degree_shapes.2 (e u) (by
      have size := Fintype.card_congr (e.mapNeighborSet u)
      simp only [SimpleGraph.card_neighborSet_eq_degree] at size
      exact size.symm.trans six)

end C21.Graph.FiveConn

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd BilightGlobal

variable {G : Graph}

/-- A closed shore on eight vertices cannot avoid the minor after *every*
single missing root-pair filling when its three interior vertices have
degree at least six. The edge switches keep every vertex label fixed. -/
private theorem eight_shore {S U : Finset (Fin G.n)} (size : S.card = 5) (sub : S ⊆ U)
    (interior : ∀ w ∈ U, w ∉ S → 6 ≤ G.deg w ∧ ∀ z, G.graph.Adj w z → z ∈ U)
    (missingPair : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬G.graph.Adj x y)
    (free : ¬IsMinor k7minus G.graph)
    (fill : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.graph.Adj x y →
      ∃ J : Graph, ∃ f : Fin J.n ≃ ↥U, J.n = 8 ∧ 24 ≤ J.edges ∧ J.Minor G ∧
        ∀ i j, J.graph.Adj i j ↔ G.graph.Adj (f i).val (f j).val ∨ s((f i).val,(f j).val) = s(x,y)) :
    False := by
  classical
  obtain ⟨x,xs,y,ys,xy,old⟩ := missingPair
  obtain ⟨J,f,n,dense,minor,adj⟩ := fill x xs y ys xy old
  obtain ⟨b,⟨e⟩⟩ := exceptionalShape J n dense (fun h => free (h.trans minor))
  let lab := e.symm.toEquiv.trans f
  let g (i : Fin 8) : Fin G.n := (lab i).val
  have ginj : Function.Injective g := Subtype.val_injective.comp lab.injective
  have eqAdj (i j : Fin 8) : (shape b).Adj i j ↔ G.graph.Adj (g i) (g j) ∨ s(g i,g j) = s(x,y) :=
    e.symm.map_rel_iff.symm.trans (adj _ _)
  let T := Finset.univ.filter (fun i : Fin 8 => g i ∈ S)
  have memT (i) : i ∈ T ↔ g i ∈ S := by simp [T]
  have image : T.image g = S := by
    ext w
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (memT _).mp hi
    · intro ws
      let i := lab.symm ⟨w,sub ws⟩
      have gi : g i = w := congrArg Subtype.val (lab.apply_symm_apply _)
      exact Finset.mem_image.mpr ⟨i,(memT _).mpr (gi ▸ ws),gi⟩
  have cardT := congrArg Finset.card image
  rw [Finset.card_image_of_injective _ ginj,size] at cardT
  have mind (i) (hi : i ∉ T) : 6 ≤ (shape b).degree i := by
    obtain ⟨deg,all⟩ := interior (g i) (lab i).property (fun h => hi ((memT _).mpr h))
    let map (w : G.graph.neighborSet (g i)) : (shape b).neighborSet i :=
      ⟨lab.symm ⟨w.val,all _ w.property⟩,(eqAdj _ _).mpr (.inl (by
        change G.graph.Adj (g i) (lab (lab.symm _)).val
        rw [lab.apply_symm_apply]; exact w.property))⟩
    have inj : Function.Injective map := by
      intro w z eq
      have ww : g (map w).val = w.val := congrArg Subtype.val (lab.apply_symm_apply _)
      have zz : g (map z).val = z.val := congrArg Subtype.val (lab.apply_symm_apply _)
      exact Subtype.ext (ww.symm.trans ((congrArg (fun q => g q.val) eq).trans zz))
    have le := Fintype.card_le_of_injective map inj
    rw [SimpleGraph.card_neighborSet_eq_degree,SimpleGraph.card_neighborSet_eq_degree] at le
    exact deg.trans le
  obtain ⟨i,is,j,js,ij,miss⟩ := otherRootPair b T cardT mind
  let a := lab.symm ⟨x,sub xs⟩
  let c := lab.symm ⟨y,sub ys⟩
  have ga : g a = x := congrArg Subtype.val (lab.apply_symm_apply _)
  have gc : g c = y := congrArg Subtype.val (lab.apply_symm_apply _)
  have ac : (shape b).Adj a c := (eqAdj _ _).mpr (.inr (by rw [ga,gc]))
  obtain ⟨K,f',_,_,minor',next⟩ := fill (g i) ((memT _).mp is) (g j) ((memT _).mp js)
    (ginj.ne ij) (fun h => miss ((eqAdj _ _).mpr (.inl h)))
  let m := lab.trans f'.symm
  have gm (w : Fin 8) : (f' (m w)).val = g w := congrArg Subtype.val (f'.apply_symm_apply _)
  have model : IsMinor (switched b a c i j) K.graph := by
    refine ⟨Model.ofInjectiveHom m m.injective ?_⟩
    intro u v h
    rw [next,gm,gm]
    rcases h with ⟨orig,keep⟩ | ⟨added,_⟩
    · rcases (eqAdj _ _).mp orig with old | pair
      · exact .inl old
      · apply False.elim; apply keep; apply (Sym2.map.injective ginj)
        change s(g u,g v) = s(g a,g c)
        rwa [ga,gc]
    · exact .inr (congrArg (Sym2.map g) added)
  exact free (((switch_minor b ac ij miss).trans model).trans minor')

/-- A proper five-fragment with minimum interior degree six has order at
least four under the oriented-cut hypotheses at the minus-eight threshold. -/
theorem largeShore (five : KConnected 5 G) (dense : 4 * G.n ≤ G.edges + 8)
    (free : ¬IsMinor k7minus G.graph)
    (orient : ∀ P : FiveCut G, (∀ b, (P.openSide b).Nonempty) →
      1 ≤ missing G P.roots ∧ ∃ b, density G (P.openSide (!b)) ≤ 1 ∧
        (missing G P.roots : ℤ) + 1 ≤ density G (P.openSide b))
    (A : Finset (Fin G.n)) (frag : ProperFiveFragment G A)
    (degree : ∀ v ∈ A, 6 ≤ G.deg v) : 4 ≤ A.card := by
  classical
  by_contra small
  have pos := Finset.card_pos.mpr frag.1
  have two : 2 ≤ A.card := by
    by_contra little
    obtain ⟨v,eq⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    have deg := degree v (eq ▸ Finset.mem_singleton_self v)
    have bd : G.boundary {v} = G.graph.neighborFinset v := by
      ext w
      rw [mem_vertexBoundary]
      simp [SimpleGraph.mem_neighborFinset,and_iff_right_of_imp (fun h : G.graph.Adj v w => h.ne.symm)]
    have h := frag.2.1
    rw [eq,bd] at h
    change 6 ≤ (G.graph.neighborFinset v).card at deg
    omega
  have heavy := LowSide.small_heavy A degree (by omega)
  have lowOpp (P : FiveCut G) (pr : ∀ b, (P.openSide b).Nonempty)
      (hd : 2 ≤ density G (P.openSide false)) : density G (P.openSide true) ≤ 1 := by
    obtain ⟨_,b,lo,_⟩ := orient P pr
    cases b with
    | false => exact lo
    | true => simp only [Bool.not_true] at lo; omega
  by_cases pair : A.card = 2
  · have lo := pairLow five dense free sevenDense lowOpp A frag pair
    omega
  have three : A.card = 3 := by omega
  obtain ⟨P,pa,_,proper⟩ := SixConnectivity.realize A frag
  let B := P.openSide true
  let S := rootSet P.roots
  have lowB : density G B ≤ 1 := lowOpp P proper (by rw [pa]; omega)
  have count := vertex_count P false
  change (P.openSide false).card + B.card + 5 = G.n at count
  rw [pa,three] at count
  have split := Finset.card_compl_add_card B
  rw [Fintype.card_fin] at split
  have eight : Bᶜ.card = 8 := by omega
  have nr := restriction_count (G := G) B
  have den : 23 ≤ (restriction G Bᶜ).edges := by unfold density at lowB; omega
  have sub : S ⊆ Bᶜ := fun w ws => Finset.mem_compl.mpr
    (fun h => Finset.disjoint_left.mp (cutSide P true).disjoint h ws)
  refine eight_shore (roots_card P.roots) sub ?_ ?_ free ?_
  · intro w hw ws
    have wa : w ∈ A := by
      rw [← pa]
      have ns : w ∉ P.toCut.part .separator := fun h => ws (P.labels ▸ h)
      have nb := Finset.mem_compl.mp hw
      change w ∉ P.openSide true at nb
      cases h : P.region w with
      | separator => exact (ns (by simpa [Cut.part] using h)).elim
      | shore b =>
        cases b with
        | false => simpa [FiveCut.openSide,Cut.part] using h
        | true => exact (nb (by simpa [FiveCut.openSide,Cut.part] using h)).elim
    refine ⟨degree w wa,?_⟩
    intro z e
    exact Finset.mem_compl.mpr (fun hz => (opposite_separated P false).2 w (pa ▸ wa) z hz e)
  · by_contra no
    have nil : (rootGraph G P.roots)ᶜ = ⊥ := by
      ext i j
      constructor
      · intro h
        exact no ⟨P.roots i,(mem_roots _ _).mpr ⟨i,rfl⟩,P.roots j,(mem_roots _ _).mpr ⟨j,rfl⟩,
          P.roots.injective.ne h.1,h.2⟩
      · intro h; exact h.elim
    have m := (orient P proper).1
    unfold missing edgeCount at m
    rw [nil,Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] at m
    simp at m
  · intro x xs y ys xy absent
    obtain ⟨D,dsub,_,bd,connected⟩ := fullComponent five (opposite_separated P true)
      (proper true) (proper false) (cutSide P true).boundary (le_of_eq (roots_card P.roots))
    obtain ⟨J,f,order,add,minor,adj⟩ := fillMissingEdgeLabelled Bᶜ D
      (Finset.disjoint_left.mpr (fun _ hd hb => Finset.mem_compl.mp hb (dsub hd))) connected
      (sub xs) (sub ys) (bd ▸ xs) (bd ▸ ys) xy absent
    exact ⟨J,f,order.trans eight,by omega,minor,adj⟩

end C21.Graph.FiveConn

namespace C21.Graph.FiveConn

/-- Removing an edge and filling a missing pair of the octahedral
eight-vertex exception forces the minor. The target graph may retain
additional adjacencies. -/
theorem octahedronSwitch {H K : Graph} (iso : H.graph ≃g crossPolytope)
    (f : Fin H.n ↪ Fin K.n) {x y i j : Fin H.n}
    (old : H.graph.Adj x y) (ne : i ≠ j) (absent : ¬H.graph.Adj i j)
    (keep : ∀ u v, H.graph.Adj u v → s(u,v) ≠ s(x,y) → K.graph.Adj (f u) (f v))
    (add : K.graph.Adj (f i) (f j)) : IsMinor k7minus K.graph := by
  obtain ⟨base⟩ := octIso
  let e := iso.trans base.symm
  have m := switch_minor false (e.map_rel_iff.mpr old) (e.injective.ne ne)
    (fun h => absent (e.map_rel_iff.mp h))
  apply m.trans
  refine ⟨Model.ofInjectiveHom (fun w => f (e.symm w)) (f.injective.comp e.symm.injective) ?_⟩
  intro a b h
  rcases h with ⟨adj,diff⟩ | ⟨pair,_⟩
  · apply keep _ _ (e.symm.map_rel_iff.mpr adj)
    intro same
    apply diff
    simpa using congrArg (Sym2.map e) same
  · rcases Sym2.eq_iff.mp pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa using add
    · simpa using add.symm

end C21.Graph.FiveConn
