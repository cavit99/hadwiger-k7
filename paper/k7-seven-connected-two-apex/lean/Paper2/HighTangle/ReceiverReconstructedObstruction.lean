module

public import Paper2.HighTangle.ReceiverMatchedReplay
public import Paper2.HighTangle.ReceiverReplayOrder
public import Paper2.HighTangle.ReceiverTemplateCylinder

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM09 GraphMinor.HP25 GraphMinor.Surface Topology

/-- The compact inward forest and its reference cylinder have a
registered drawing on the catalogue labels. Joining them to the
actual exterior gives a nested society with the replayed obstruction. -/
theorem receiver_reconstruct_obstruction {V : Type} [Finite V] {G : SimpleGraph V}
    {S : Society V (Sym2 V)} (D : ReceiverObstructionPaths S)
    (C₀ : ReceiverWitnessChains D.P D.a D.b (fun i => D.labels ∩ (D.P i).vertexSet))
    (W : ∀ i, G.Walk (C₀.first i) (C₀.last i))
    (labelled : ∀ i, walkVertices (W i) ∩ D.labels = {C₀.first i, C₀.last i})
    (meet : ∀ i j, i ≠ j → walkVertices (W i) ∩ walkVertices (W j) ⊆
      {C₀.first i, C₀.last i} ∩ {C₀.first j, C₀.last j})
    {out inside : G.Subgraph} {ports : Set V} (C : ReceiverCutPieces W out inside ports)
    (common : out.verts ∩ inside.verts = ports)
    {n : ℕ} {H : SimpleGraph (Fin n)} (c : Fin n ↪ V) (inward : ∀ x, c x ∈ inside.verts)
    (p : ports ↪ Fin n) (portLabel : ∀ x, c (p x) = x.val)
    (coverage : D.labels ⊆ out.verts ∪ range c)
    (walks : ∀ j : {j : C.index // (C.walk j).toSubgraph ≤ inside}, ∃ x y, ∃ P : H.Walk x y,
      c x = C.first j.val ∧ c y = C.last j.val ∧ P.IsPath ∧
      ∀ z, z ∈ P.support ↔ c z ∈ (C.walk j.val).support)
    (unique : ∀ x : ports, ∃ y, ∀ z, inside.Adj x.val z ↔ z = y)
    (compactUnique : ∀ x : ports, ∃ y ∉ range p, ∀ z, H.Adj (p x) z ↔ z = y)
    {depth k : ℕ} (t : Fin (k + 3) ↪ V) (toeLabel : Fin (k + 3) ↪ Fin n)
    (toeLabels : ∀ i, c (toeLabel i) = t i)
    (toeOutside : ∀ i, t i ∉ out.verts)
    (toes : range t = S.Ω.bar ∩ D.labels)
    (order : ∀ i j k, i < j → j < k → S.Ω.IsClockwise3 (t i) (t j) (t k))
    (d : PlaneEmbedding H univ) {A B : Set ℂ} (cap : IsClosedDisc B) (capInside : B ⊆ interior A)
    (confined : d.U ⊆ interior A ∪ d.pt '' range p)
    (onCap : ∀ i, d.pt (toeLabel i) ∈ discBd B)
    (alternates : ∀ i j l, 0 < i → i < j → j < l →
      PairsCrossOn (discBd B) (d.pt (toeLabel 0)) (d.pt (toeLabel j)) (d.pt (toeLabel i)) (d.pt (toeLabel l)))
    (offCap : Disjoint d.U (interior B))
    (portOffCap : ∀ x, d.pt (p x) ∉ B) :
    let l : ports ↪ out.verts :=
      ⟨fun x => ⟨x.val, (common.symm ▸ x.property : x.val ∈ out.verts ∩ inside.verts).1⟩,
        fun _ _ h => Subtype.ext (congrArg (fun u : out.verts => u.val) h)⟩
    ∃ (m : ℕ) (_ : m ≤ n + (2 * (depth + 1) + 2 * (k + 3) + 4) * (2 * (depth + 1) + 4))
      (R : SimpleGraph (Fin m)) (r : ports ↪ Fin m) (plane : PlaneEmbedding R univ)
      (U : Society (out.verts ⊕ Fin m) (Sym2 (out.verts ⊕ Fin m))),
      (∀ x, plane.pt (r x) = d.pt (p x)) ∧
      plane.U ⊆ interior A ∪ plane.pt '' range r ∧
      (∀ x, ∃ y ∉ range r, ∀ z, R.Adj (r x) z ↔ z = y) ∧
      U.G = Graph.ofSimpleGraph (receiverMatchedSum out.coe R l r) ∧
      IsNestedSociety U depth ∧ HasSocietyObstruction U := by
  classical
  intro l
  let q := k + 3
  let s := depth + 1
  obtain ⟨T, dT, P, N, Q, graph, inner, ⟨cycles, nest⟩, near, far, ptT, traceT, apart, rails, φ, hφ⟩ :=
    receiver_registered_reference_cylinder_neighborhood depth q
  have toesPresent (i : Fin q) : receiverCylinderToe s i ∈ T.verts := by
    have h := N.bar₀_subset (near.symm ▸ mem_range_self i)
    have h' : receiverCylinderToe s i ∈ ((Graph.ofSimpleGraph T.spanningCoe).induce T.verts).vertexSet := graph ▸ h
    exact h'
  have chartPoints (i : Fin q) : dT.pt (receiverCylinderToe s i) = receiverCylinderToePoint s i := ptT _
  have chartTrace : dT.U ⊆ interior (receiverCylinderOuter s q) ∪
      range (receiverCylinderToePoint s (q := q)) := by
    change dT.U ⊆ interior (receiverCylinderOuter s q) ∪
      range (fun i => dT.pt (receiverCylinderToe s i)) at traceT
    rw [funext chartPoints] at traceT
    exact traceT
  let B₀ := ReceiverTemplateVertex (Fin n) s q
  let i₀ : Fin n ↪ B₀ := Function.Embedding.inl
  let j₀ : ReceiverCylinderVertex s q ↪ B₀ := receiverTemplateCylinderLabel toeLabel
  let R₀ := H.map i₀ ⊔ T.spanningCoe.map j₀
  obtain ⟨d₀, points₀, conf₀, adj₀⟩ := receiver_template_glue_cylinder d toeLabel (range p) cap capInside
    confined onCap alternates offCap T dT toesPresent chartPoints chartTrace
  let : Nonempty B₀ := ⟨i₀ (toeLabel 0)⟩
  let m := Nat.card B₀
  obtain ⟨g, plane, planePt, planeTrace⟩ := receiver_fin_plane_drawing (G := R₀) d₀
  let e : Fin n ↪ Fin m := i₀.trans g.toEmbedding
  let j : ReceiverCylinderVertex s q ↪ Fin m := j₀.trans g.toEmbedding
  let cyl : ReceiverCylinderVertex s q ↪ (out.verts ⊕ Fin m) := j.trans Function.Embedding.inr
  let R : SimpleGraph (Fin m) := R₀.map g.toEmbedding
  let r : ports ↪ Fin m := p.trans e
  let H' := H.map e
  let J := receiverMatchedSum out.coe H' l r
  have graphR : R = H' ⊔ T.spanningCoe.map j := by
    ext x y
    obtain ⟨x, rfl⟩ := g.surjective x
    obtain ⟨y, rfl⟩ := g.surjective y
    change (R₀.map g.toEmbedding).Adj (g.toEmbedding x) (g.toEmbedding y) ↔ _
    rw [map_adj_apply]
    change ((H.map i₀ ⊔ T.spanningCoe.map j₀).Adj x y) ↔ _
    rw [sup_adj, sup_adj]
    have left : H'.Adj (g x) (g y) ↔ (H.map i₀).Adj x y := by
      change (H.map (g.toEmbedding ∘ i₀)).Adj (g.toEmbedding x) (g.toEmbedding y) ↔ _
      rw [← map_map, map_adj_apply]
    have right : (T.spanningCoe.map j).Adj (g x) (g y) ↔ (T.spanningCoe.map j₀).Adj x y := by
      change (T.spanningCoe.map (g.toEmbedding ∘ j₀)).Adj (g.toEmbedding x) (g.toEmbedding y) ↔ _
      rw [← map_map, map_adj_apply]
    exact or_congr left.symm right.symm
  have pt (x : Fin n) : plane.pt (e x) = d.pt x := (planePt (i₀ x)).trans (points₀ x)
  have drawing : plane.U ⊆ interior A ∪ plane.pt '' range r := by
    intro z hz
    rcases conf₀ (planeTrace ▸ hz) with h | ⟨v, hv, eq⟩
    · exact Or.inl h
    · obtain ⟨x, hx, rfl⟩ := hv
      obtain ⟨u, rfl⟩ := hx
      exact Or.inr ⟨r u, mem_range_self u, (planePt _).trans eq⟩
  have rightUnique (x : ports) : ∃ y ∉ range r, ∀ z, R.Adj (r x) z ↔ z = y := by
    obtain ⟨y, outside, hy⟩ := compactUnique x
    refine ⟨e y, ?_, ?_⟩
    · rintro ⟨u, hu⟩
      exact outside ⟨u, e.injective hu⟩
    · intro z
      obtain ⟨w, rfl⟩ := g.surjective z
      change (R₀.map g.toEmbedding).Adj (g.toEmbedding (i₀ (p x))) (g.toEmbedding w) ↔
        g.toEmbedding w = g.toEmbedding (i₀ y)
      rw [map_adj_apply, g.toEmbedding.injective.eq_iff, adj₀ (p x) (portOffCap x)]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact congrArg i₀ ((hy u).1 hu)
      · rintro rfl
        exact ⟨y, (hy y).2 rfl, rfl⟩
  let hom : H →g H' := ⟨e, fun adj => map_adj_apply.2 adj⟩
  obtain ⟨f, inj, _, fRight, _, paths, hPaths, registered, supportedPaths, pathMeet⟩ :=
    C.replay_matched common H' (e (toeLabel 0)) c inward p portLabel hom e.injective walks unique
  have atToe (i : Fin q) : f (t i) = cyl (receiverCylinderToe s i) := by
    have off : c (toeLabel i) ∉ out.verts := (toeLabels i).symm ▸ toeOutside i
    rw [← toeLabels i, fRight (toeLabel i) off]
    change Sum.inr (g (i₀ (toeLabel i))) = Sum.inr (g (j₀ (receiverCylinderToe s i)))
    rw [receiver_template_cylinder_label_toe toeLabel i]
    rfl
  obtain ⟨Ψ, perm, sorted⟩ := receiver_obstruction_order_of_enumeration (n := k + 2) (inj.mono coverage) t toes order
  have bar : range (cyl ∘ receiverCylinderToe s (q := q)) = Ψ.bar := by
    rw [perm.bar, ← toes, ← range_comp]
    exact congrArg range (funext fun i => (atToe i).symm)
  let core := receiverCylinderCoreCarrier cyl T.verts
  obtain ⟨full, shared⟩ := receiver_cylinder_core_carrier_split cyl T.verts toesPresent
  have shared' : core ∩ cyl '' T.verts = Ψ.bar := shared.trans bar
  have leftCore (x : out.verts) : Sum.inl x ∈ core := by
    rintro ⟨⟨v, _, hv⟩, _⟩
    exact Sum.inr_ne_inl hv
  have rightCore (x : Fin n) : Sum.inr (e x) ∈ core :=
    receiver_template_inl_mem_cylinder_core toeLabel T.verts (g.toEmbedding.trans Function.Embedding.inr) x
  have coreSupport : IsSupportedOn J core := by
    intro x y adj
    rcases x with x | x
    · exact leftCore x
    · rcases y with y | y
      · obtain ⟨u, _, rfl⟩ := adj
        exact rightCore (p u)
      · obtain ⟨u, v, _, hu, _⟩ := (map_adj _ _ _ _).1 adj
        exact hu ▸ rightCore u
  let K := (Graph.ofSimpleGraph J).induce core
  have barSub : Ψ.bar ⊆ K.vertexSet := by
    rw [← shared']
    exact inter_subset_left
  let U₀ : Society (out.verts ⊕ Fin m) (Sym2 (out.verts ⊕ Fin m)) :=
    ⟨K, Ψ, Set.toFinite _, Set.toFinite _, barSub⟩
  have inCore (i : C₀.index) {x : out.verts ⊕ Fin m} (hx : x ∈ (paths i).support) : x ∈ core := by
    rcases supportedPaths i hx with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact leftCore v
    · exact rightCore v
  choose Z isPath ZV _ using fun i => receiver_path_of_walk (K := K) (paths i) (hPaths i)
    (fun _ h => inCore i h)
    (fun {_ _} h adj => ⟨⟨rfl, J.mem_edgeSet.2 adj⟩,
      inCore i (Walk.mem_support_of_mem_edges h (Sym2.mem_mk_left _ _)),
      inCore i (Walk.mem_support_of_mem_edges h (Sym2.mem_mk_right _ _))⟩)
  have meets (i j : C₀.index) (ne : i ≠ j) :
      (Z i).vertexSet ∩ (Z j).vertexSet ⊆
        {f (C₀.first i), f (C₀.last i)} ∩ {f (C₀.first j), f (C₀.last j)} := by
    intro x hx
    have hp : x ∈ walkVertices (paths i) ∩ walkVertices (paths j) := by
      simpa only [ZV i, ZV j, walkVertices] using hx
    obtain ⟨v, hv, rfl⟩ : x ∈ f '' (walkVertices (W i) ∩ walkVertices (W j)) := pathMeet i j ne ▸ hp
    have found := meet i j ne hv
    exact ⟨found.1.imp (congrArg f) (congrArg f), found.2.imp (congrArg f) (congrArg f)⟩
  have labels (i : C₀.index) : (Z i).vertexSet ∩ f '' D.labels ⊆ {f (C₀.first i), f (C₀.last i)} := by
    rintro _ ⟨hx, ⟨x, hX, rfl⟩⟩
    have on : f x ∈ {w | w ∈ (paths i).support} := ZV i ▸ hx
    have old := (registered i x (coverage hX)).1 on
    have found : x ∈ ({C₀.first i, C₀.last i} : Set V) := labelled i ▸ ⟨old, hX⟩
    exact found.imp (congrArg f) (congrArg f)
  obtain ⟨replayed, pathReplayed, _, _, exactLabels, exactMeet⟩ :=
    C₀.replay_incidence D.ends K f (inj.mono coverage) Z isPath meets labels
  have obstruction : HasSocietyObstruction U₀ := D.replay U₀ f perm replayed pathReplayed exactLabels exactMeet
  obtain ⟨M, P₀, F, rail, cylGraph, _, farOrder, inner₀, nest₀, nearBar, _, rims, apart₀, data⟩ :=
    receiver_label_cylinder_neighborhood cyl T P Q cycles graph inner nest near far apart rails
  have source₀ (i j : Fin q) (hi : 0 < i) (hj : i < j) :
      Ψ.IsClockwise3 (cyl (receiverCylinderToe s 0)) (cyl (receiverCylinderToe s i))
        (cyl (receiverCylinderToe s j)) := by
    rw [← atToe 0, ← atToe i, ← atToe j]
    exact sorted 0 i j hi hj
  have target := receiver_cylinder_finish_index_order depth k far dT.pt ptT φ hφ
  have alignment := receiver_cylinder_relabelled_orientation depth k cyl Ψ N.Ω source₀ target
  have alignment' :
      let a := cyl ∘ receiverCylinderToe s (q := q)
      let b := cyl ∘ receiverCylinderFinish s (q := q)
      (∀ i j k, Ψ.IsClockwise3 (a i) (a j) (a k) → M.Ω.IsClockwise3 (b i) (b j) (b k)) ∨
      (∀ i j k, Ψ.IsClockwise3 (a i) (a j) (a k) → M.Ω.reverse.IsClockwise3 (b i) (b j) (b k)) := by
    simpa only [farOrder] using alignment
  obtain ⟨U, graphU, nested, obs⟩ := receiver_join_compact_cylinder J core coreSupport cyl T
    (S := U₀) rfl cylGraph full shared' P₀ inner₀ F nest₀ rims nearBar bar rail
    (fun i => (data i).1) (fun i => (data i).2.1) (fun i => (data i).2.2) apart₀ alignment' obstruction
  have joined : receiverMatchedSum out.coe R l r = J ⊔ T.spanningCoe.map cyl := by
    rw [graphR, receiver_matched_sum_sup_right, map_map]
    rfl
  exact ⟨m, receiver_template_vertex_card n s q, R, r, plane, U, fun x => pt (p x), drawing, rightUnique,
    joined.symm ▸ graphU, nested, obs⟩

end Paper2.HighTangle
