import C21.FiveConnBalancedRoute
import C21.FiveConnCut

/-! Replacing one shore by a prescribed rooted minor on the five boundary vertices. -/

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd BilightGlobal

variable {G : Graph}

private theorem countEdges (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj] :
    edgeCount H = H.edgeFinset.card := by
  rw [edgeCount,Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card]

private noncomputable def erasePair (H : SimpleGraph (Fin 5)) (i j : Fin 5) :=
  H.deleteEdges (({s(i,j)} : Finset (Sym2 (Fin 5))) : Set _)

private theorem erasePair_adj (H : SimpleGraph (Fin 5)) {i j k l : Fin 5} :
    (erasePair H i j).Adj k l ↔ H.Adj k l ∧ s(k,l) ≠ s(i,j) := by simp [erasePair]

private theorem erasePair_count (H : SimpleGraph (Fin 5)) {i j : Fin 5} (edge : H.Adj i j) :
    edgeCount (erasePair H i j) + 1 = edgeCount H := by
  classical
  rw [countEdges,countEdges,erasePair,SimpleGraph.edgeFinset_deleteEdges]
  simpa [Finset.sdiff_singleton_eq_erase] using
    (Finset.card_erase_add_one (SimpleGraph.mem_edgeFinset.mpr edge : s(i,j) ∈ H.edgeFinset))

/-- Each balanced shore realizes all root edges except any one prescribed
missing pair. Edges already present are retained on singleton root witnesses. -/
theorem balancedModel (targets : RootedTargets) (P : FiveCut G) (b : Bool)
    (light : Light G (P.openSide b)) (balanced : BalancedCase P (density G (P.openSide b)))
    {i j : Fin 5} (ne : i ≠ j) (no : ¬G.graph.Adj (P.roots i) (P.roots j)) :
    Nonempty (RootedModel (erasePair ⊤ i j) G P.roots (P.openSide b) id) := by
  let F := (rootGraph G P.roots)ᶜ
  have count := erasePair_count F (show F.Adj i j from ⟨ne,no⟩)
  have ok : Allowed (density G (P.openSide b)) (erasePair F i j) := by
    change edgeCount (erasePair F i j) + 1 = missing G P.roots at count
    unfold Allowed
    rcases balanced with ⟨m,_,d⟩ | ⟨m,d⟩ <;> omega
  obtain ⟨M⟩ := targets G P.roots _ (cutSide P _) light _ ok
  refine ⟨{ toModel := { M.toModel with contact := ?_ }, rooted := M.rooted, support := M.support }⟩
  intro k l adj
  obtain ⟨kl,diff⟩ := (erasePair_adj _).mp adj
  by_cases e : G.graph.Adj (P.roots k) (P.roots l)
  · exact ⟨_,_,M.rooted k,M.rooted l,e⟩
  · exact M.contact ((erasePair_adj _).mpr ⟨⟨kl,e⟩,diff⟩)

private def augmented (G : Graph) (S : Finset (Fin G.n)) (x y : Fin G.n) : Graph :=
  ⟨G.n, { Adj := fun a b => G.graph.Adj a b ∨ (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ s(a,b) ≠ s(x,y))
          symm := by
            intro a b h
            rcases h with e|⟨h,k,n,d⟩
            · exact .inl e.symm
            · exact .inr ⟨k,h,n.symm,by rwa [Sym2.eq_swap]⟩
          loopless := fun a h => h.elim (G.graph.loopless a) (fun t => t.2.2.1 rfl) }⟩

private theorem inSide (P : FiveCut G) (b : Bool) (w : Fin G.n) :
    w ∈ P.openSide b ↔ P.region w = Region.shore b := mem_part _ _ _

private theorem inRoots (P : FiveCut G) (w : Fin G.n) :
    w ∈ rootSet P.roots ↔ P.region w = Region.separator := P.labels ▸ mem_part _ _ _

private theorem inRetained (P : FiveCut G) (b : Bool) (w : Fin G.n) :
    w ∈ (P.openSide (!b))ᶜ ↔ w ∈ rootSet P.roots ∨ w ∈ P.openSide b := by
  rw [Finset.mem_compl,inSide,inRoots,inSide]
  cases h : P.region w with
  | separator => simp
  | shore j => cases b <;> cases j <;> simp

noncomputable def replacement (P : FiveCut G) (b : Bool) (i j : Fin 5) : Graph :=
  restriction (augmented G (rootSet P.roots) (P.roots i) (P.roots j)) (P.openSide (!b))ᶜ

noncomputable def retainedLabel (P : FiveCut G) (b : Bool) :
    Fin (P.openSide (!b))ᶜ.card ↪ Fin G.n :=
  (label (P.openSide (!b))ᶜ).toEmbedding.trans (Function.Embedding.subtype _)

private theorem label_surj (P : FiveCut G) (b : Bool) {x : Fin G.n}
    (h : x ∈ (P.openSide (!b))ᶜ) : ∃ a, retainedLabel P b a = x := by
  obtain ⟨a,e⟩ := (label _).surjective ⟨x,h⟩
  exact ⟨a,congrArg Subtype.val e⟩

theorem replacement_adj (P : FiveCut G) (b : Bool) (i j : Fin 5) (a c : Fin (P.openSide (!b))ᶜ.card) :
    (replacement P b i j).graph.Adj a c ↔
      G.graph.Adj (retainedLabel P b a) (retainedLabel P b c) ∨
      (retainedLabel P b a ∈ rootSet P.roots ∧ retainedLabel P b c ∈ rootSet P.roots ∧
       retainedLabel P b a ≠ retainedLabel P b c ∧ s(retainedLabel P b a,retainedLabel P b c) ≠
       s(P.roots i,P.roots j)) := Iff.rfl

theorem replacement_minor (P : FiveCut G) (b : Bool) {i j : Fin 5}
    (M : RootedModel (erasePair ⊤ i j) G P.roots (P.openSide (!b)) id) :
    (replacement P b i j).Minor G := by
  classical
  let f := retainedLabel P b
  let bag (a : Fin (P.openSide (!b))ᶜ.card) (x : Fin G.n) :=
    x = f a ∨ ∃ k, P.roots k = f a ∧ M.bag k x
  have retained (a) : f a ∉ P.openSide (!b) := Finset.mem_compl.mp (label _ a).property
  have old {a k} (t : M.bag k (f a)) : P.roots k = f a := by
    obtain ⟨l,e⟩ := (mem_roots _ _).mp ((M.support k (f a) t).resolve_left (retained a))
    have eq := M.exclusive t (e ▸ M.rooted l)
    exact (congrArg P.roots eq).trans e
  have reach {a z} (hz : bag a z) : Within G.graph (bag a) z (f a) := by
    rcases hz with rfl | ⟨k,e,h⟩
    · exact .refl (.inl rfl)
    · exact (M.connected h (e ▸ M.rooted k)).mono (fun _ t => .inr ⟨k,e,t⟩)
  refine ⟨{ bag := bag, inhabited := fun a => ⟨_,.inl rfl⟩,
            connected := fun h t => (reach h).trans (reach t).reverse,
            exclusive := ?_, contact := ?_ }⟩
  · intro a c x ha hc
    apply f.injective
    rcases ha with h | ⟨k,h,hk⟩ <;> rcases hc with e | ⟨l,e,hl⟩
    · exact h.symm.trans e
    · exact (old (h ▸ hl)).symm.trans e
    · exact h.symm.trans (old (e ▸ hk))
    · exact h.symm.trans ((congrArg P.roots (M.exclusive hk hl)).trans e)
  · intro a c edge
    rcases (replacement_adj P b i j a c).mp edge with e | ⟨ha,hc,ne,diff⟩
    · exact ⟨_,_,.inl rfl,.inl rfl,e⟩
    obtain ⟨k,ek⟩ := (mem_roots _ _).mp ha
    obtain ⟨l,el⟩ := (mem_roots _ _).mp hc
    have kl : k ≠ l := fun h => ne (ek.symm.trans ((congrArg _ h).trans el))
    have distinct : s(k,l) ≠ s(i,j) := by
      intro e
      apply diff
      rw [← ek,← el]
      exact congrArg (Sym2.map P.roots) e
    obtain ⟨x,y,hx,hy,e⟩ := M.contact ((erasePair_adj _).mpr ⟨kl,distinct⟩)
    exact ⟨_,_,.inr ⟨k,ek,hx⟩,.inr ⟨l,el,hy⟩,e⟩

theorem replacement_order (P : FiveCut G) (b : Bool) (i j : Fin 5) :
    (replacement P b i j).n = (P.openSide b).card + 5 := by
  change (P.openSide (!b))ᶜ.card = _
  have n := vertex_count P b
  rw [Finset.card_compl,Fintype.card_fin]
  omega

theorem replacement_count (P : FiveCut G) (b : Bool) {i j : Fin 5}
    (ne : i ≠ j) (no : ¬G.graph.Adj (P.roots i) (P.roots j)) :
    (replacement P b i j).edges = G.incident (P.openSide b) + 9 := by
  classical
  let J := augmented G (rootSet P.roots) (P.roots i) (P.roots j)
  let Q : FiveCut J := {
    region := P.region
    roots := P.roots
    labels := P.labels
    noCross := by
      intro x y u v hx hy e
      rcases e with e | h
      · exact P.noCross hx hy e
      · have bad := ((inRoots P x).mp h.1).symm.trans hx; contradiction }
  have roots : rootGraph J Q.roots = erasePair ⊤ i j := by
    ext k l
    rw [erasePair_adj]
    change G.graph.Adj (P.roots k) (P.roots l) ∨ _ ↔ k ≠ l ∧ _
    have hr (s : Fin 5) : P.roots s ∈ rootSet P.roots := (mem_roots _ _).mpr ⟨s,rfl⟩
    have pair : s(P.roots k,P.roots l) = s(P.roots i,P.roots j) ↔ s(k,l) = s(i,j) :=
      by change Sym2.map P.roots s(k,l) = Sym2.map P.roots s(i,j) ↔ _; exact (Sym2.map.injective P.roots.injective).eq_iff
    constructor
    · rintro (e | ⟨_,_,d,n⟩)
      · refine ⟨fun h => e.ne (congrArg _ h),?_⟩
        intro h
        rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact no e
        · exact no e.symm
      · exact ⟨fun h => d (congrArg _ h),fun h => n (pair.mpr h)⟩
    · rintro ⟨diff,t⟩
      exact .inr ⟨hr k,hr l,P.roots.injective.ne diff,fun h => t (pair.mp h)⟩
  have inc (k : Bool) : J.incident (Q.openSide k) = G.incident (P.openSide k) := by
    apply congrArg Finset.card
    ext t
    induction t using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_incidentEdges]
      constructor
      · rintro ⟨e,z,hz,ht⟩
        rcases e with e|⟨hs,hs',_⟩
        · exact ⟨e,z,hz,ht⟩
        · have dis := Finset.disjoint_left.mp (cutSide P k).disjoint hz
          rcases Sym2.mem_iff.mp ht with eq|eq
          · exact (dis (eq ▸ hs)).elim
          · exact (dis (eq ▸ hs')).elim
      · rintro ⟨e,z,hz,ht⟩
        exact ⟨.inl e,z,hz,ht⟩
  have ec := edge_count Q b
  rw [inc,inc,roots] at ec
  have count := erasePair_count (⊤ : SimpleGraph (Fin 5)) (show (⊤ : SimpleGraph (Fin 5)).Adj i j from ne)
  have top : edgeCount (⊤ : SimpleGraph (Fin 5)) = 10 := by
    rw [countEdges,SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide
  have restricted := restriction_count (G := J) (P.openSide (!b))
  change (replacement P b i j).edges + J.incident (Q.openSide (!b)) = J.edges at restricted
  rw [inc] at restricted
  omega


/-- Internal five-connectivity is transported through the restriction bijection.
A surviving route between the two omitted roots supplies the remaining
hypothesis of the cut connectivity criterion. -/
theorem replacement_five (P : FiveCut G) (b : Bool) {i j : Fin 5}
    (five : KConnected 5 G) (proper : ∀ k, (P.openSide k).Nonempty)
    (ne : i ≠ j) (route : RoutedPair G (P.openSide b) (P.roots i) (P.roots j)) :
    KConnected 5 (replacement P b i j) := by
  classical
  let J := replacement P b i j
  let U := (P.openSide (!b))ᶜ
  let f : Fin J.n ↪ Fin G.n := retainedLabel P b
  let S := rootSet P.roots
  let B := P.openSide b
  have rS (k : Fin 5) : P.roots k ∈ S := (mem_roots _ _).mpr ⟨k,rfl⟩
  have su : S ⊆ U := fun w h => (inRetained P b w).mpr (.inl h)
  have bu : B ⊆ U := fun w h => (inRetained P b w).mpr (.inr h)
  let g (w : Fin G.n) : Fin J.n := (label U).symm (if h : w ∈ U then ⟨w,h⟩ else ⟨_,su (rS i)⟩)
  have fg (w : Fin G.n) (hw : w ∈ U) : f (g w) = w := by
    change ((label U) ((label U).symm _)).val = _
    simp [hw]
  have gf (v : Fin J.n) : g (f v) = v := f.injective (fg _ (label U v).property)
  let T := S.image g
  have memT (v : Fin J.n) : v ∈ T ↔ f v ∈ S := by
    constructor
    · intro h; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      rwa [fg _ (su hw)]
    · exact fun h => Finset.mem_image.mpr ⟨_,h,gf _⟩
  have keep {u v : Fin G.n} (hu : u ∈ U) (hv : v ∈ U) (e : G.graph.Adj u v) :
      J.graph.Adj (g u) (g v) := by
    apply (replacement_adj P b i j _ _).mpr
    left; change G.graph.Adj (f (g u)) (f (g v)); rwa [fg u hu,fg v hv]
  have internal : InternalFive J T := by
    intro X sub nx
    let Y := X.image f
    have yb : Y ⊆ B := by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      have cases' := (inRetained P b (f a)).mp (label U a).property
      exact cases'.resolve_left fun hy => Finset.mem_compl.mp (sub ha) ((memT a).mpr hy)
    have sep := opposite_separated P b
    have lb := five.2 Y _ (nx.image _) (proper (!b))
      ⟨sep.1.mono_left yb,fun y hy => sep.2 y (yb hy)⟩
    have bound : G.boundary Y ⊆ (J.boundary X).image f := by
      intro w hw
      obtain ⟨out,u,hu,e⟩ := (mem_vertexBoundary _ _ _).mp hw
      have wu : w ∈ U := by
        by_cases wb : w ∈ B
        · exact bu wb
        · exact su ((cutSide P b).boundary ((mem_vertexBoundary _ _ _).mpr ⟨wb,u,yb hu,e⟩))
      obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp hu
      have gu : g u = a := eq ▸ gf a
      refine Finset.mem_image.mpr ⟨g w,(mem_vertexBoundary _ _ _).mpr ⟨?_,a,ha,?_⟩,fg w wu⟩
      · exact fun h => out (Finset.mem_image.mpr ⟨_,h,fg w wu⟩)
      · exact gu ▸ keep (bu (yb hu)) wu e
    exact lb.trans ((Finset.card_le_card bound).trans_eq (Finset.card_image_of_injective _ f.injective))
  have sizeT : T.card = 5 := by
    change (S.image g).card = 5
    apply (Finset.card_image_of_injOn _).trans (roots_card P.roots)
    intro u hu v hv eq
    exact (fg u (su hu)).symm.trans ((congrArg f eq).trans (fg v (su hv)))
  have order := replacement_order P b i j
  have nonempty := Finset.card_pos.mpr (proper b)
  have xi := fg _ (su (rS i))
  have yj := fg _ (su (rS j))
  apply cutFiveMinusEdge T sizeT (by change 5 < (replacement P b i j).n; omega) internal
    ((memT _).mpr (xi.symm ▸ rS i)) ((memT _).mpr (yj.symm ▸ rS j))
    (fun eq => ne (P.roots.injective (xi.symm.trans ((congrArg f eq).trans yj))))
  · intro a ha c hc diff pair
    apply (replacement_adj P b i j a c).mpr
    refine .inr ⟨(memT _).mp ha,(memT _).mp hc,f.injective.ne diff,?_⟩
    intro eq
    apply pair
    apply Sym2.map.injective f.injective
    change s(f a,f c) = s(f (g (P.roots i)),f (g (P.roots j)))
    rwa [xi,yj]
  · intro Z _ small
    let W := Z.image f
    have sw : W.card ≤ 1 := (Finset.card_image_le).trans small
    obtain ⟨u,hu,v,hv,au,cv,p⟩ := route W sw
    let good (t : Fin J.n) := t = g (P.roots i) ∨ t = g (P.roots j) ∨ t ∉ T ∧ t ∉ Z
    have ok (z : Fin G.n) (hz : z ∈ B \ W) : good (g z) := by
      obtain ⟨zb,zw⟩ := Finset.mem_sdiff.mp hz
      refine .inr (.inr ⟨?_,fun q => zw (Finset.mem_image.mpr ⟨_,q,fg z (bu zb)⟩)⟩)
      intro t
      have s := (memT _).mp t
      rw [fg z (bu zb)] at s
      exact Finset.disjoint_left.mp (cutSide P b).disjoint zb s
    have lift {a c : Fin G.n} (q : Within G.graph (· ∈ B \ W) a c) : Within J.graph good (g a) (g c) := by
      induction q with
      | refl h => exact .refl (ok _ h)
      | step w e h ih => exact ih.step (keep (bu (Finset.mem_sdiff.mp w.finish).1)
          (bu (Finset.mem_sdiff.mp h).1) e) (ok _ h)
    have start : Within J.graph good (g (P.roots i)) (g u) :=
      (Within.refl (G := J.graph) (B := good) (.inl rfl)).step
        (keep (su (rS i)) (bu (Finset.mem_sdiff.mp hu).1) au) (ok u hu)
    exact (start.trans (lift p)).step (keep (bu (Finset.mem_sdiff.mp hv).1) (su (rS j)) cv.symm) (.inr (.inl rfl))

end C21.Graph.FiveConn
