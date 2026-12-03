module

public import Paper2.HighTangle.PocketConnectivity
public import Paper2.HighTangle.AnnularPocket

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private theorem planar_subdrawing {W : Type} {H : SimpleGraph W} (h : IsPlanar G)
    (e : W ↪ V) (hedge : ∀ ⦃u v⦄, H.Adj u v → G.Adj (e u) (e v)) : IsPlanar H := by
  let K := G.comap e
  let f : K ↪g G := ⟨e, Iff.rfl⟩
  obtain ⟨d⟩ := h.ofEmbedding f
  exact ⟨{
    pt := d.pt
    line := d.line
    finite := d.finite
    injOn := d.injOn
    line_comm := d.line_comm
    isLine := fun u hu v hv huv => d.isLine u hu v hv (hedge huv)
    inter := fun a ha b hb c hc w hw hab hcw hn z hz =>
      d.inter a ha b hb c hc w hw (hedge hab) (hedge hcw) hn hz
    avoid := fun u hu v hv huv w hw h => d.avoid u hu v hv (hedge huv) w hw h }⟩

/-- Splitting the pockets in Yu's planar completion into their connected
components preserves planarity and the three-contact bound. -/
theorem connected_pockets_of_no_cross [Finite V] (yu : Yu2003_2_4) (x : Fin 4 ↪ V)
    (hn : ¬ ∃ (P : G.Walk (x 0) (x 2)) (Q : G.Walk (x 1) (x 3)),
      P.IsPath ∧ Q.IsPath ∧ Disjoint {v | v ∈ P.support} {v | v ∈ Q.support}) :
    ∃ (I : Type) (D : I → Set V), Nonempty (Fintype I) ∧
      (∀ i, (G.induce (D i)).Connected) ∧
      (∀ i, Disjoint (D i) (range x)) ∧ (∀ i, (boundary G (D i)).ncard ≤ 3) ∧
      Pairwise (fun i j => Disjoint (D i) (D j) ∧ Disjoint (boundary G (D i)) (D j)) ∧
      IsPlanar (pocketCompletion G D) := by
  classical
  obtain ⟨m, D, hdx, hcard, hD, hplanar⟩ := yu G x hn
  let J (i : Fin m) := G.induce (D i)
  let I := Σ i : Fin m, (J i).ConnectedComponent
  let _ (i : Fin m) : Finite (J i).ConnectedComponent :=
    Finite.of_surjective (J i).connectedComponentMk (fun K => K.exists_rep)
  let E (a : I) : Set V := Subtype.val '' a.2.supp
  have inside (a : I) : E a ⊆ D a.1 := fun _ ⟨q, _, he⟩ => he ▸ q.2
  have cover : ⋃ a, E a = ⋃ i, D i := by
    ext v
    constructor
    · intro hv
      obtain ⟨a, ha⟩ := mem_iUnion.1 hv
      exact mem_iUnion.2 ⟨a.1, inside a ha⟩
    · intro hv
      obtain ⟨i, hi⟩ := mem_iUnion.1 hv
      let q : D i := ⟨v, hi⟩
      exact mem_iUnion.2 ⟨⟨i, (J i).connectedComponentMk q⟩, q, rfl, rfl⟩
  have hEconn (a : I) : (G.induce (E a)).Connected := by
    let f : a.2.toSimpleGraph →g G.induce (E a) :=
      ⟨fun q => ⟨q.val.val, q.val, q.2, rfl⟩, fun h => h⟩
    apply a.2.connected_toSimpleGraph.map f
    rintro ⟨v, q, hq, rfl⟩
    exact ⟨⟨q, hq⟩, rfl⟩
  have hbound (a : I) : boundary G (E a) ⊆ boundary G (D a.1) := by
    rintro v ⟨hv, u, ⟨q, hq, rfl⟩, e⟩
    refine ⟨fun h => hv ?_, q.val, q.2, e⟩
    have hm : ⟨v, h⟩ ∈ a.2.supp := a.2.mem_supp_of_adj_mem_supp hq e.symm
    exact ⟨⟨v, h⟩, hm, rfl⟩
  have hApart : Pairwise fun a b : I => Disjoint (E a) (E b) := by
    rintro ⟨i, A⟩ ⟨j, B⟩ hne
    by_cases hij : i = j
    · subst j
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, he⟩
      have hpq : p = q := Subtype.ext he
      subst p
      exact hne (congrArg (fun K : (J i).ConnectedComponent => (⟨i, K⟩ : I)) (hq.symm.trans hp))
    · exact (hD hij).1.mono (inside ⟨i, A⟩) (inside ⟨j, B⟩)
  have hNonadj : Pairwise fun a b : I => Disjoint (boundary G (E a)) (E b) := by
    intro a b _
    by_cases he : a.1 = b.1
    · exact (Set.disjoint_left.2 fun _ hw hv => hw.1 hv).mono (hbound a) (he ▸ inside b)
    · exact (hD he).2.mono (hbound a) (inside b)
  let f : ↥((⋃ a, E a)ᶜ) ↪ ↥((⋃ i, D i)ᶜ) :=
    ⟨fun u => ⟨u.val, cover ▸ u.2⟩, fun _ _ he => Subtype.ext (congrArg (fun v : ↥((⋃ i, D i)ᶜ) => v.val) he)⟩
  have hplanarE : IsPlanar (pocketCompletion G E) := by
    apply planar_subdrawing hplanar f
    rintro u v ⟨hne, h | ⟨a, hu, hv⟩⟩
    · exact ⟨fun he => hne (f.injective he), Or.inl h⟩
    · exact ⟨fun he => hne (f.injective he), Or.inr ⟨a.1, hbound a hu, hbound a hv⟩⟩
  exact ⟨I, E, ⟨Fintype.ofFinite I⟩, hEconn, fun a => (hdx a.1).mono_left (inside a),
    fun a => (ncard_le_ncard (hbound a)).trans (hcard a.1),
    fun _ _ he => ⟨hApart he, hNonadj he⟩, hplanarE⟩

/-- A connected pocket meeting the inner rim lies strictly inside the fourth
intervening ring. Its completion edges can reach that ring, so the outer
collar keeps all its original edges and vertices. -/
theorem pocket_confined_inside_fourth_ring [Finite V] (P : Set V)
    (hp : (G.induce P).Connected) (hsize : (boundary G P).ncard ≤ 3)
    (rings rails inside : Fin 4 → Set V) (rim : Set V) (fourth : Fin 4)
    (hRconn : ∀ i, (G.induce (rings i)).Connected) (hPconn : ∀ i, (G.induce (rails i)).Connected)
    (hRdis : Pairwise fun i j => Disjoint (rings i) (rings j))
    (hPdis : Pairwise fun i j => Disjoint (rails i) (rails j))
    (hmet : ∀ i j, (rings i ∩ rails j).Nonempty) (hstarts : ∀ i, (rails i \ P).Nonempty)
    (hPr : (P ∩ rim).Nonempty) (hr : ∀ i, rim ⊆ inside i)
    (hinside : ∀ i, inside i ⊆ inside fourth)
    (hboundary : ∀ i, boundary G (inside i) ⊆ rings i) :
    P ⊆ inside fourth ∧ boundary G P ⊆ inside fourth ∪ rings fourth := by
  obtain ⟨n, hn⟩ := pocket_misses_some_ring P hsize rings rails hRconn hPconn hRdis hPdis hmet hstarts
  have hi : P ⊆ inside fourth := by
    intro v hv
    by_contra hv'
    obtain ⟨z, hz, hzr⟩ := hPr
    obtain ⟨u, hu, hur⟩ := boundary_meets_connected_set hp (D := inside n) ⟨z, hz, hr n hzr⟩
      ⟨v, hv, fun h => hv' (hinside n h)⟩
    exact Set.disjoint_left.1 hn (hboundary n hur) hu
  refine ⟨hi, ?_⟩
  rintro v ⟨_, w, hw, e⟩
  by_cases hv : v ∈ inside fourth
  · exact Or.inl hv
  · exact Or.inr (hboundary fourth ⟨hv, w, hi hw, e⟩)


/-- The planar completion in the no-cross case of Lemma 4.1 can be taken
with all connected pockets and their added edges confined by the fourth
intervening ring. This uses graph separators for the nested rings. -/
theorem annular_completion_of_no_cross [Finite V] (yu : Yu2003_2_4) (hG : IsKConnected 4 G)
    {S : Set V} (x : Fin 4 ↪ S) (rings rails inside : Fin 4 → Set S) (rim : Set S) (fourth : Fin 4)
    (hxrim : range x ⊆ rim) (hxrail : ∀ i, x i ∈ rails i)
    (hsep : ∀ u ∈ S \ Subtype.val '' rim, ∀ v ∉ S, ¬ G.Adj u v)
    (hn : ¬ ∃ (P : (G.induce S).Walk (x 0) (x 2)) (Q : (G.induce S).Walk (x 1) (x 3)),
      P.IsPath ∧ Q.IsPath ∧ Disjoint {v | v ∈ P.support} {v | v ∈ Q.support})
    (hRconn : ∀ i, ((G.induce S).induce (rings i)).Connected)
    (hPconn : ∀ i, ((G.induce S).induce (rails i)).Connected)
    (hRdis : Pairwise fun i j => Disjoint (rings i) (rings j))
    (hPdis : Pairwise fun i j => Disjoint (rails i) (rails j))
    (hmet : ∀ i j, (rings i ∩ rails j).Nonempty) (hr : ∀ i, rim ⊆ inside i)
    (hinside : ∀ i, inside i ⊆ inside fourth)
    (hboundary : ∀ i, boundary (G.induce S) (inside i) ⊆ rings i) :
    ∃ (I : Type) (D : I → Set S), Nonempty (Fintype I) ∧
      (∀ i, ((G.induce S).induce (D i)).Connected) ∧
      (∀ i, D i ⊆ inside fourth ∧ boundary (G.induce S) (D i) ⊆ inside fourth ∪ rings fourth) ∧
      Pairwise (fun i j => Disjoint (D i) (D j) ∧ Disjoint (boundary (G.induce S) (D i)) (D j)) ∧
      IsPlanar (pocketCompletion (G.induce S) D) := by
  obtain ⟨I, D, hI, hconn, hx, hcard, hdd, hplanar⟩ := connected_pockets_of_no_cross yu x hn
  have hRsize : 4 ≤ (Subtype.val '' rim).ncard := by
    rw [ncard_image_of_injective _ Subtype.val_injective]
    have hl := ncard_le_ncard hxrim
    rwa [ncard_range_of_injective x.injective, Nat.card_fin] at hl
  refine ⟨I, D, hI, hconn, ?_, hdd, hplanar⟩
  intro i
  have hp := pocket_meets_inner_rim hG hRsize hsep (D i) (Set.nonempty_coe_sort.1 (hconn i).nonempty) (hcard i)
  obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, he⟩ := hp
  exact pocket_confined_inside_fourth_ring (D i) (hconn i) (hcard i) rings rails inside rim fourth
    hRconn hPconn hRdis hPdis hmet
    (fun j => ⟨x j, hxrail j, fun h => Set.disjoint_left.1 (hx i) h ⟨j, rfl⟩⟩)
    ⟨u, hu, (Subtype.ext he : v = u) ▸ hv⟩ hr hinside hboundary


/-- Completing pockets strictly inside a bridge preserves the bridge's
attachment set. -/
theorem pocketCompletion_boundary_of_enclosing_set {I : Type} (D : I → Set V) (B : Set V)
    (hD : ∀ i, D i ⊆ B) (hN : ∀ i, boundary G (D i) ⊆ B) :
    Subtype.val '' boundary (pocketCompletion G D) (Subtype.val ⁻¹' B) = boundary G B := by
  ext v
  constructor
  · rintro ⟨v, ⟨hv, u, hu, ⟨_, he | ⟨i, hi, _⟩⟩⟩, rfl⟩
    · exact ⟨hv, u.val, hu, he⟩
    · exact (hv (hN i hi)).elim
  · rintro ⟨hv, u, hu, he⟩
    have hv' : v ∉ ⋃ i, D i := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hv (hD i hi)
    have hu' : u ∉ ⋃ i, D i := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hv (hN i ⟨fun h => hv (hD i h), u, hi, he⟩)
    let v' : ↥((⋃ i, D i)ᶜ) := ⟨v, hv'⟩
    let u' : ↥((⋃ i, D i)ᶜ) := ⟨u, hu'⟩
    exact ⟨v', ⟨hv, u', hu, ⟨fun h => he.ne (congrArg Subtype.val h), Or.inl he⟩⟩, rfl⟩


end Paper2.HighTangle
