import PaperFour.BagModel
import PaperFour.SideDegrees

namespace PaperFour.CliqueDiskEulerChargeFromCone
open C21 C21.Graph Finset
open scoped Classical
private theorem clique_disk_degree_partition (G : Graph)
    (E C L : Finset (Fin G.n)) (hEC : Disjoint E C) (hL : L ⊆ E) :
    (∑ x ∈ E \ L, ((E ∪ C) ∩ G.neighbours x).card) +
        (∑ x ∈ L, ((E ∪ C) ∩ G.neighbours x).card) =
      (∑ x ∈ E, (E ∩ G.neighbours x).card) +
        (∑ t ∈ C, (E ∩ G.neighbours t).card) := by
  classical
  have hcount (S : Finset (Fin G.n)) (v : Fin G.n) :
      (S ∩ G.neighbours v).card =
        ∑ w ∈ S, if G.graph.Adj v w then (1 : ℕ) else 0 := by
    have hf : S.filter (fun w => G.graph.Adj v w) = S ∩ G.neighbours v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighbours]
    rw [← Finset.sum_filter, hf] <;> simp
  have hcross :
      (∑ x ∈ E, (C ∩ G.neighbours x).card) =
        ∑ t ∈ C, (E ∩ G.neighbours t).card := by
    simp_rw [hcount]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : G.graph.Adj x t
    · have hs : G.graph.Adj t x := h.symm
      simp [h, hs]
    · have hs : ¬ G.graph.Adj t x := fun e => h e.symm
      simp [h, hs]
  have hsplit (x : Fin G.n) :
      ((E ∪ C) ∩ G.neighbours x).card =
        (E ∩ G.neighbours x).card + (C ∩ G.neighbours x).card := by
    have he : (E ∪ C) ∩ G.neighbours x =
        (E ∩ G.neighbours x) ∪ (C ∩ G.neighbours x) := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    have hd : Disjoint (E ∩ G.neighbours x) (C ∩ G.neighbours x) := by
      apply Finset.disjoint_left.mpr
      intro v hv hw
      exact Finset.disjoint_left.mp hEC (Finset.mem_inter.mp hv).1
        (Finset.mem_inter.mp hw).1
    rw [he, Finset.card_union_of_disjoint hd]
  have hd : Disjoint (E \ L) L := by
    apply Finset.disjoint_left.mpr
    intro x hx hl
    exact (Finset.mem_sdiff.mp hx).2 hl
  have hu : (E \ L) ∪ L = E := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hL hx
    · intro hx
      by_cases hl : x ∈ L
      · exact Or.inr hl
      · exact Or.inl ⟨hx, hl⟩
  rw [← Finset.sum_union hd, hu]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, hcross]
private def clique_disk_base (G : Graph) (E C : Finset (Fin G.n)) :
    SimpleGraph (Fin G.n) :=
  SimpleGraph.fromRel (fun u v =>
    u ∈ E ∪ C ∧ v ∈ E ∪ C ∧
      (((u ∈ E ∨ v ∈ E) ∧ G.graph.Adj u v) ∨
        (u ∈ C ∧ v ∈ C ∧ u ≠ v)))

private def clique_disk_cone {V : Type*} (J : SimpleGraph V) (A : Finset V) :
    SimpleGraph (Option V) :=
  SimpleGraph.fromRel (fun u v =>
    (∃ x y, u = some x ∧ v = some y ∧ J.Adj x y) ∨
      (u = none ∧ ∃ x ∈ A, v = some x))

private theorem clique_disk_fromRel_adj {V : Type*} (r : V → V → Prop) (u v : V) :
    (SimpleGraph.fromRel r).Adj u v ↔ u ≠ v ∧ (r u v ∨ r v u) := by
  simp [SimpleGraph.fromRel] <;> tauto

private theorem clique_disk_base_adj (G : Graph) (E C : Finset (Fin G.n))
    (u v : Fin G.n) :
    (clique_disk_base G E C).Adj u v ↔
      u ∈ E ∪ C ∧ v ∈ E ∪ C ∧
        (((u ∈ E ∨ v ∈ E) ∧ G.graph.Adj u v) ∨
          (u ∈ C ∧ v ∈ C ∧ u ≠ v)) := by
  simp only [clique_disk_base, clique_disk_fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rcases h with ⟨hv, hu, h | h⟩
      · exact ⟨hu, hv, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
      · exact ⟨hu, hv, Or.inr ⟨h.2.1, h.1, Ne.symm h.2.2⟩⟩
  · intro h
    refine ⟨?_, Or.inl h⟩
    rcases h.2.2 with h' | h'
    · exact h'.2.ne
    · exact h'.2.2

private theorem clique_disk_cone_adj_some {V : Type*} (J : SimpleGraph V)
    (A : Finset V) (u v : V) :
    (clique_disk_cone J A).Adj (some u) (some v) ↔ J.Adj u v := by
  have hmatch (x y : V) :
      (∃ p q, some x = some p ∧ some y = some q ∧ J.Adj p q) ↔ J.Adj x y := by
    constructor
    · rintro ⟨p, q, hp, hq, h⟩
      have ep : p = x := (Option.some.inj hp).symm
      have eq : q = y := (Option.some.inj hq).symm
      simpa only [ep, eq] using h
    · intro h
      exact ⟨x, y, rfl, rfl, h⟩
  have hs : J.Adj v u ↔ J.Adj u v := ⟨fun h => h.symm, fun h => h.symm⟩
  have hn : J.Adj u v → u ≠ v := fun h => h.ne
  simp [clique_disk_cone, clique_disk_fromRel_adj, hmatch, hs] <;> tauto

private theorem clique_disk_cone_adj_none {V : Type*} (J : SimpleGraph V)
    (A : Finset V) (v : V) :
    (clique_disk_cone J A).Adj none (some v) ↔ v ∈ A := by
  have hmatch : (∃ x ∈ A, some v = some x) ↔ v ∈ A := by
    constructor
    · rintro ⟨x, hx, he⟩
      have e : x = v := (Option.some.inj he).symm
      simpa only [e] using hx
    · intro hv
      exact ⟨v, hv, rfl⟩
  simp [clique_disk_cone, clique_disk_fromRel_adj, hmatch]
private def clique_disk_restrict {V : Type*} (J : SimpleGraph V)
    (A U : Finset V) : SimpleGraph (Option (↥U)) :=
  (clique_disk_cone J A).comap (Option.map (fun x : ↥U => x.val))

private theorem clique_disk_restrict_degrees {V : Type*} (J : SimpleGraph V)
    (A U : Finset V) (hA : A ⊆ U) :
    let K := clique_disk_restrict J A U
    K.degree none = A.card ∧
      ∀ x : ↥U, K.degree (some x) =
        (U.filter (fun v => J.Adj x.val v)).card + (if x.val ∈ A then 1 else 0) := by
  classical
  let K := clique_disk_restrict J A U
  change K.degree none = A.card ∧
    ∀ x : ↥U, K.degree (some x) =
      (U.filter (fun v => J.Adj x.val v)).card + (if x.val ∈ A then 1 else 0)
  have ha (x : ↥U) : K.Adj none (some x) ↔ x.val ∈ A :=
    clique_disk_cone_adj_none J A x.val
  have hj (x y : ↥U) : K.Adj (some x) (some y) ↔ J.Adj x.val y.val :=
    clique_disk_cone_adj_some J A x.val y.val
  let liftSet (S : Finset V) (hS : S ⊆ U) : Finset (Option (↥U)) :=
    S.attach.map
      ⟨fun x => some ⟨x.val, hS x.property⟩, by
        intro x y h
        change some (⟨x.val, hS x.property⟩ : ↥U) =
          some (⟨y.val, hS y.property⟩ : ↥U) at h
        have e : (⟨x.val, hS x.property⟩ : ↥U) = ⟨y.val, hS y.property⟩ :=
          Option.some.inj h
        apply Subtype.ext
        exact congrArg (fun z : ↥U => z.val) e⟩
  have hcard (S : Finset V) (hS : S ⊆ U) : (liftSet S hS).card = S.card := by
    simp [liftSet]
  have hnone (S : Finset V) (hS : S ⊆ U) : none ∉ liftSet S hS := by
    intro h
    change none ∈ S.attach.map _ at h
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp h
    change some (⟨y.val, hS y.property⟩ : ↥U) = none at hy
    simp at hy
  have hsome (S : Finset V) (hS : S ⊆ U) (x : ↥U) :
      some x ∈ liftSet S hS ↔ x.val ∈ S := by
    change some x ∈ S.attach.map _ ↔ x.val ∈ S
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, _, hy⟩
      change some (⟨y.val, hS y.property⟩ : ↥U) = some x at hy
      have e : (⟨y.val, hS y.property⟩ : ↥U) = x := Option.some.inj hy
      have ev : y.val = x.val := congrArg (fun z : ↥U => z.val) e
      rw [← ev]
      exact y.property
    · intro hx
      refine ⟨⟨x.val, hx⟩, by simp, ?_⟩
      change some (⟨x.val, hS hx⟩ : ↥U) = some x
      exact congrArg some (Subtype.ext rfl)
  constructor
  · have he : K.neighborFinset none = liftSet A hA := by
      ext y
      rw [SimpleGraph.mem_neighborFinset]
      cases y with
      | none => simp [hnone]
      | some x => rw [ha, hsome]
    change (K.neighborFinset none).card = A.card
    rw [he, hcard]
  · intro x
    let S := U.filter (fun v => J.Adj x.val v)
    have hS : S ⊆ U := fun _ hy => (Finset.mem_filter.mp hy).1
    let T : Finset (Option (↥U)) := if x.val ∈ A then {none} else ∅
    have ht (y : ↥U) : some y ∉ T := by
      by_cases hx : x.val ∈ A <;> simp [T, hx]
    have hxa : K.Adj (some x) none ↔ x.val ∈ A :=
      ⟨fun h => (ha x).mp h.symm, fun h => ((ha x).mpr h).symm⟩
    have he : K.neighborFinset (some x) = liftSet S hS ∪ T := by
      ext y
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_union]
      cases y with
      | none =>
        rw [hxa]
        by_cases hx : x.val ∈ A <;> simp [T, hx, hnone]
      | some y =>
        rw [hj, hsome]
        simp [S, y.property, ht]
    have hd : Disjoint (liftSet S hS) T := by
      apply Finset.disjoint_left.mpr
      intro y hy hz
      cases y with
      | none => exact hnone S hS hy
      | some y => exact ht y hz
    change (K.neighborFinset (some x)).card = S.card + (if x.val ∈ A then 1 else 0)
    rw [he, Finset.card_union_of_disjoint hd, hcard]
    by_cases hx : x.val ∈ A <;> simp [T, hx]
private theorem clique_disk_restrict_twice_edges {V : Type*} (J : SimpleGraph V)
    (A U : Finset V) (hA : A ⊆ U) :
    2 * (clique_disk_restrict J A U).edgeFinset.card =
      (∑ x ∈ U, (U.filter (fun y => J.Adj x y)).card) + 2 * A.card := by
  classical
  let K := clique_disk_restrict J A U
  change 2 * K.edgeFinset.card = _
  have hdegrees := clique_disk_restrict_degrees J A U hA
  have hzero : K.degree none = A.card := hdegrees.1
  have hsum (f : V → ℕ) : (∑ x : ↥U, f x.val) = ∑ x ∈ U, f x := by
    have hu : (Finset.univ : Finset (↥U)) = U.attach := by
      ext x
      simp
    rw [hu, Finset.sum_attach]
  have hindicator : (∑ x ∈ U, if x ∈ A then (1 : ℕ) else 0) = A.card := by
    have hf : U.filter (fun x => x ∈ A) = A := by
      ext x
      exact Finset.mem_filter.trans ⟨And.right, fun hx => ⟨hA hx, hx⟩⟩
    rw [← Finset.sum_filter, hf] <;> simp
  have hsomeSum :
      (∑ x : ↥U, K.degree (some x)) =
        (∑ x ∈ U, (U.filter (fun y => J.Adj x y)).card) + A.card := by
    calc
      (∑ x : ↥U, K.degree (some x)) =
          ∑ x : ↥U, ((U.filter (fun y => J.Adj x.val y)).card +
            (if x.val ∈ A then (1 : ℕ) else 0)) := by
        exact Finset.sum_congr rfl (fun x _ => hdegrees.2 x)
      _ = _ := by
        rw [Finset.sum_add_distrib,
          hsum (fun x => (U.filter (fun y => J.Adj x y)).card),
          hsum (fun x => if x ∈ A then (1 : ℕ) else 0), hindicator]
  calc
    2 * K.edgeFinset.card = ∑ x, K.degree x := by
      symm
      exact K.sum_degrees_eq_twice_card_edges
    _ = K.degree none + (∑ x : ↥U, K.degree (some x)) := by
      first
      | exact Fintype.sum_option (fun x => K.degree x)
      | simpa only [Nat.add_comm, Function.comp_apply] using
          (Fintype.sum_option (fun x => K.degree x))
    _ = _ := by
      rw [hzero, hsomeSum]
      omega
private theorem clique_disk_twice_edges (G : Graph) (E C A : Finset (Fin G.n))
    (hEC : Disjoint E C) (hC : C.card = 3) (hA : A ⊆ E ∪ C) :
    let U := E ∪ C
    let K := clique_disk_restrict (clique_disk_base G E C) A U
    2 * K.edgeFinset.card =
      (∑ x ∈ E, (U ∩ G.neighbours x).card) +
        (∑ t ∈ C, (E ∩ G.neighbours t).card) + 6 + 2 * A.card := by
  classical
  let U := E ∪ C
  let J := clique_disk_base G E C
  have hE (x : Fin G.n) (hx : x ∈ E) :
      (U.filter (fun y => J.Adj x y)).card = (U ∩ G.neighbours x).card := by
    have hxC : x ∉ C := fun h => Finset.disjoint_left.mp hEC hx h
    have he : U.filter (fun y => J.Adj x y) = U ∩ G.neighbours x := by
      ext y
      simp only [J, U, Finset.mem_filter, Finset.mem_inter, Finset.mem_union,
        clique_disk_base_adj, G.mem_neighbours]
      tauto
    rw [he]
  have ht (x : Fin G.n) (hx : x ∈ C) :
      (U.filter (fun y => J.Adj x y)).card = (E ∩ G.neighbours x).card + 2 := by
    have hxE : x ∉ E := fun h => Finset.disjoint_left.mp hEC h hx
    have he : U.filter (fun y => J.Adj x y) = (E ∩ G.neighbours x) ∪ C.erase x := by
      ext y
      have hn : x ≠ y ↔ y ≠ x := ⟨Ne.symm, Ne.symm⟩
      simp only [J, U, Finset.mem_filter, Finset.mem_union, Finset.mem_inter,
        Finset.mem_erase, clique_disk_base_adj, G.mem_neighbours]
      tauto
    have hd : Disjoint (E ∩ G.neighbours x) (C.erase x) := by
      apply Finset.disjoint_left.mpr
      intro v hv hw
      exact Finset.disjoint_left.mp hEC (Finset.mem_inter.mp hv).1
        (Finset.mem_erase.mp hw).2
    rw [he, Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hx, hC]
  change 2 * (clique_disk_restrict J A U).edgeFinset.card = _
  rw [clique_disk_restrict_twice_edges J A U hA]
  change (∑ x ∈ E ∪ C, (U.filter (fun y => J.Adj x y)).card) + 2 * A.card = _
  rw [Finset.sum_union hEC, Finset.sum_congr rfl hE, Finset.sum_congr rfl ht,
    Finset.sum_add_distrib]
  simp [U, hC] <;> omega
private theorem clique_disk_restrict_minor {V W : Type} [Fintype V] [Fintype W]
    (J : SimpleGraph V) (A U : Finset V) (F : SimpleGraph W)
    (h : C21.IsMinor F (clique_disk_restrict J A U)) :
    C21.IsMinor F (clique_disk_cone J A) := by
  classical
  let f : Option (↥U) → Option V := Option.map (fun x => x.val)
  have hf : Function.Injective f := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => simp [f] at hxy
    | some x =>
      cases y with
      | none => simp [f] at hxy
      | some y =>
        change some x.val = some y.val at hxy
        exact congrArg some (Subtype.ext (Option.some.inj hxy))
  have he : C21.IsMinor (clique_disk_restrict J A U) (clique_disk_cone J A) := by
    apply C21.modelOfCliqueBags (B := fun x => {f x})
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      exact ⟨f i, by simp⟩
    · intro i j x hx hy
      have ex : x = f i := Finset.mem_singleton.mp hx
      have ey : x = f j := Finset.mem_singleton.mp hy
      exact hf (ex.symm.trans ey)
    · intro i x y hx hy hxy
      have ex : x = f i := Finset.mem_singleton.mp hx
      have ey : y = f i := Finset.mem_singleton.mp hy
      exact (hxy (ex.trans ey.symm)).elim
    · intro i j hij
      exact ⟨f i, by simp, f j, by simp, hij⟩
  first
  | exact h.trans he
  | exact?
  | obtain ⟨hm⟩ := h
    obtain ⟨em⟩ := he
    exact ⟨hm.trans em⟩
theorem clique_disk_euler_charge_from_cone : ∀ (G : Graph) (E L : Finset (Fin G.n)) (a b c : Fin G.n), [a,b,c].Nodup → let C : Finset (Fin G.n) := {a,b,c}; let U := E ∪ C; Disjoint E C → L ⊆ E → (∀ t ∈ C, 2 ≤ (E ∩ G.neighbours t).card) → let J : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun u v => u ∈ U ∧ v ∈ U ∧ (((u ∈ E ∨ v ∈ E) ∧ G.graph.Adj u v) ∨ (u ∈ C ∧ v ∈ C ∧ u ≠ v))); let H : SimpleGraph (Option (Fin G.n)) := SimpleGraph.fromRel (fun u v => (∃ x y, u = some x ∧ v = some y ∧ J.Adj x y) ∨ (u = none ∧ ∃ x ∈ insert a (insert b L), v = some x)); let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (X : Type) (K : SimpleGraph X) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) K ∧ ¬ C21.IsMinor K33 K; planar (Option (Fin G.n)) H → (∀ (V : Finset (Fin G.n)) (K : SimpleGraph (Option (↥V))), 3 ≤ V.card + 1 → planar (Option (↥V)) K → K.edgeFinset.card + 6 ≤ 3 * (V.card + 1)) → let I := E \ L; let p := fun x => (U ∩ G.neighbours x).card; let k := ∑ x ∈ C, (E ∩ G.neighbours x).card; 6 ≤ k ∧ 6 + (∑ x ∈ I, p x) + (∑ x ∈ L, p x) + k ≤ 6 * I.card + 4 * L.card + 8 := by
  classical
  intro G E L a b c hnodup C U hEC hL ht J H K33 planar hplan heuler I p k
  have hn : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    have ha := (List.nodup_cons.mp hnodup).1
    have hb := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
    refine ⟨?_, ?_, ?_⟩
    · intro e
      exact ha (by simp [e])
    · intro e
      exact ha (by simp [e])
    · intro e
      exact hb (by simp [e])
  obtain ⟨hab, hac, hbc⟩ := hn
  have hinsert (x : Fin G.n) (S : Finset (Fin G.n)) (hx : x ∉ S) :
      (insert x S).card = S.card + 1 := by
    first
    | exact Finset.card_insert_of_notMem hx
    | exact Finset.card_insert_of_not_mem hx
  have hC : C.card = 3 := by
    have ha : a ∉ ({b, c} : Finset (Fin G.n)) := by simp [hab, hac]
    have hb : b ∉ ({c} : Finset (Fin G.n)) := by simp [hbc]
    change (insert a (insert b ({c} : Finset (Fin G.n)))).card = 3
    rw [hinsert a _ ha, hinsert b _ hb, Finset.card_singleton]
  have haC : a ∈ C := by simp [C]
  have hbC : b ∈ C := by simp [C]
  let A := insert a (insert b L)
  have hA : A ⊆ U := by
    intro x hx
    change x ∈ insert a (insert b L) at hx
    change x ∈ E ∪ C
    rcases Finset.mem_insert.mp hx with e | hx
    · exact Finset.mem_union.mpr (Or.inr (e.symm ▸ haC))
    · rcases Finset.mem_insert.mp hx with e | hx
      · exact Finset.mem_union.mpr (Or.inr (e.symm ▸ hbC))
      · exact Finset.mem_union.mpr (Or.inl (hL hx))
  have hAcard : A.card = L.card + 2 := by
    have haL : a ∉ L := fun hx => Finset.disjoint_left.mp hEC (hL hx) haC
    have hbL : b ∉ L := fun hx => Finset.disjoint_left.mp hEC (hL hx) hbC
    have ha : a ∉ insert b L := by simp [hab, haL]
    change (insert a (insert b L)).card = L.card + 2
    rw [hinsert a _ ha, hinsert b _ hbL]
  have hUcard : U.card = E.card + 3 := by
    change (E ∪ C).card = E.card + 3
    rw [Finset.card_union_of_disjoint hEC, hC]
  have hd : Disjoint I L := by
    apply Finset.disjoint_left.mpr
    intro x hx hl
    exact (Finset.mem_sdiff.mp hx).2 hl
  have hu : I ∪ L = E := by
    ext x
    change x ∈ (E \ L) ∪ L ↔ x ∈ E
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hs : x ∈ L → x ∈ E := fun hx => hL hx
    tauto
  have hEcard : E.card = I.card + L.card := by
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hp : (∑ x ∈ E, p x) = (∑ x ∈ I, p x) + (∑ x ∈ L, p x) := by
    rw [← Finset.sum_union hd, hu]
  let K := clique_disk_restrict J A U
  have hpl : planar (Option (↥U)) K := by
    constructor
    · intro hm
      exact hplan.1 (clique_disk_restrict_minor J A U (⊤ : SimpleGraph (Fin 5)) hm)
    · intro hm
      exact hplan.2 (clique_disk_restrict_minor J A U K33 hm)
  have horder : 3 ≤ U.card + 1 := by omega
  have hEuler : K.edgeFinset.card + 6 ≤ 3 * (U.card + 1) :=
    heuler U K horder hpl
  have hEdges : 2 * K.edgeFinset.card = (∑ x ∈ E, p x) + k + 6 + 2 * A.card :=
    clique_disk_twice_edges G E C A hEC hC hA
  rw [hp] at hEdges
  constructor
  · calc
      6 = ∑ t ∈ C, (2 : ℕ) := by simp [hC]
      _ ≤ k := Finset.sum_le_sum (fun t htc => ht t htc)
  · omega

end PaperFour.CliqueDiskEulerChargeFromCone

#print axioms PaperFour.CliqueDiskEulerChargeFromCone.clique_disk_euler_charge_from_cone
