import C21.Reduction
import C21.SharpExample
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! The sharp five-connected lower example is the join of a triangle
and the standard cycle on `k+3` vertices. -/

namespace C21.CycleJoin

open Finset

abbrev Rim (k : ℕ) := Fin (k+3)
abbrev Vertex (k : ℕ) := Fin 3 ⊕ Rim k

def graph (k : ℕ) : SimpleGraph (Vertex k) where
  Adj
    | .inl a, .inl b => a ≠ b
    | .inl _, .inr _ | .inr _, .inl _ => True
    | .inr a, .inr b => (SimpleGraph.cycleGraph (k+3)).Adj a b
  symm := by rintro (a|a) (b|b) h <;> first | exact h.symm | trivial
  loopless := by rintro (a|a) h; exact h rfl; exact (SimpleGraph.cycleGraph _).loopless _ h

instance (k : ℕ) : DecidableRel (graph k).Adj
  | .inl a,.inl b => inferInstanceAs (Decidable (a ≠ b))
  | .inl _,.inr _ | .inr _,.inl _ => isTrue trivial
  | .inr a,.inr b => inferInstanceAs (Decidable ((SimpleGraph.cycleGraph _).Adj a b))

private theorem rim_degree (k : ℕ) (a : Rim k) : (graph k).degree (.inr a) = 5 := by
  have eq : (graph k).neighborFinset (.inr a) = (univ : Finset (Fin 3)).disjSum
      ((SimpleGraph.cycleGraph (k+3)).neighborFinset a) := by
    ext x
    cases x with
    | inl x => simp only [SimpleGraph.mem_neighborFinset, inl_mem_disjSum, mem_univ, iff_true]; trivial
    | inr x => simp only [SimpleGraph.mem_neighborFinset, inr_mem_disjSum]; rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, card_disjSum,
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.cycleGraph_degree_three_le]
  simp

private theorem hub_degree (k : ℕ) (a : Fin 3) : (graph k).degree (.inl a) = k+5 := by
  have eq : (graph k).neighborFinset (.inl a) =
      ((univ : Finset (Fin 3)).erase a).disjSum (univ : Finset (Rim k)) := by
    ext x
    cases x with
    | inl x =>
      simp only [SimpleGraph.mem_neighborFinset, inl_mem_disjSum, mem_erase, mem_univ, and_true]
      exact ne_comm
    | inr x => simp only [SimpleGraph.mem_neighborFinset, inr_mem_disjSum, mem_univ, iff_true]; trivial
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, card_disjSum, card_erase_of_mem (mem_univ _)]
  simp [Rim]
  omega

theorem edge_count (k : ℕ) : (graph k).edgeFinset.card + 9 = 4*(k+6) := by
  have degrees := (graph k).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at degrees
  simp only [hub_degree, rim_degree, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at degrees
  change 3*(k+5) + (k+3)*5 = 2*(graph k).edgeFinset.card at degrees
  omega

private theorem rotate_edge {k : ℕ} (b : Rim k) {i j : Rim k}
    (h : (SimpleGraph.cycleGraph _).Adj i j) : (SimpleGraph.cycleGraph _).Adj (b+i) (b+j) := by
  rw [SimpleGraph.cycleGraph_adj] at h ⊢
  simpa only [add_sub_add_left_eq_sub] using h

private theorem hub_adj {k : ℕ} (a : Fin 3) (v : Vertex k) (h : v ≠ .inl a) :
    (graph k).Adj (.inl a) v := by
  cases v with
  | inl v => exact fun e => h (congrArg Sum.inl e.symm)
  | inr v => trivial

/-- From a vertex of the opposite shore, order the cycle cyclically. The
predecessor of the first and the successor of the last vertex of A give
two distinct external neighbours in addition to the three triangle vertices. -/
theorem boundary_five {k : ℕ} (A B : Finset (Vertex k)) (ha : A.Nonempty) (hb : B.Nonempty)
    (sep : anticompletePair (graph k) A B) : 5 ≤ (vertexBoundary (graph k) A).card := by
  classical
  have ah (i : Fin 3) : Sum.inl i ∉ A := by
    intro h
    obtain ⟨v,hv⟩ := hb
    exact sep.2 _ h _ hv (hub_adj i v (fun e => (disjoint_left.mp sep.1 h) (e ▸ hv)))
  have bh (i : Fin 3) : Sum.inl i ∉ B := by
    intro h
    obtain ⟨v,hv⟩ := ha
    exact sep.2 _ hv _ h (hub_adj i v (fun e => (disjoint_left.mp sep.1 (e ▸ hv)) h)).symm
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  cases a with
  | inl a => exact (ah a ha).elim
  | inr a =>
    cases b with
    | inl b => exact (bh b hb).elim
    | inr b =>
      let I := univ.filter (fun i : Rim k => Sum.inr (b+i) ∈ A)
      have inside (i : Rim k) : i ∈ I ↔ Sum.inr (b+i) ∈ A := by simp [I]
      have hn : I.Nonempty := ⟨a-b, (inside _).mpr (by simpa using ha)⟩
      let l := I.min' hn
      let u := I.max' hn
      have hl : l ∈ I := min'_mem _ _
      have hu : u ∈ I := max'_mem _ _
      have zero : (0 : Rim k) ∉ I := by
        intro h
        have mem : Sum.inr b ∈ A := by simpa using (inside _).mp h
        exact (disjoint_left.mp sep.1 mem) hb
      have last : Fin.last (k+2) ∉ I := by
        intro h
        have step : (SimpleGraph.cycleGraph (k+3)).Adj 0 (Fin.last (k+2)) := by
          simp [SimpleGraph.cycleGraph_adj]
        have e := rotate_edge b step
        exact sep.2 _ ((inside _).mp h) _ hb (by simpa using e.symm)
      have pos : 0 < l.val := by
        by_contra low
        have eq : l = 0 := Fin.ext (by simpa using (show l.val = 0 by omega))
        exact zero (eq ▸ hl)
      have high : u.val < k+2 := by
        by_contra outside
        have eq : u = Fin.last (k+2) := Fin.ext (by have := u.isLt; change u.val = k+2; omega)
        exact last (eq ▸ hu)
      let left : Rim k := ⟨l.val-1, by have := l.isLt; omega⟩
      let right : Rim k := ⟨u.val+1, by omega⟩
      have hleft : left ∉ I := by
        intro h
        have ord := min'_le I left h
        change l.val ≤ l.val-1 at ord
        omega
      have hright : right ∉ I := by
        intro h
        have ord := le_max' I right h
        change u.val+1 ≤ u.val at ord
        omega
      have lr : b+left ≠ b+right := by
        intro eq
        have same := congrArg Fin.val (add_left_cancel eq)
        have ord := min'_le I u hu
        change l.val ≤ u.val at ord
        change l.val-1 = u.val+1 at same
        omega
      have make (i j : Rim k) (hi : i ∈ I) (hj : j ∉ I)
          (e : (SimpleGraph.pathGraph _).Adj i j) : Sum.inr (b+j) ∈ vertexBoundary (graph k) A :=
        (mem_vertexBoundary _ _ _).mpr ⟨fun m => hj ((inside _).mpr m),_,(inside _).mp hi,
          rotate_edge b (SimpleGraph.pathGraph_le_cycleGraph e)⟩
      have le := make l left hl hleft (SimpleGraph.pathGraph_adj.mpr (Or.inr (by change l.val-1+1=l.val; omega)))
      have re := make u right hu hright (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
      have inc : (univ : Finset (Fin 3)).disjSum {b+left,b+right} ⊆ vertexBoundary (graph k) A := by
        intro v hv
        cases v with
        | inl i => exact (mem_vertexBoundary _ _ _).mpr ⟨ah i,_,ha,trivial⟩
        | inr z =>
          simp only [inr_mem_disjSum, mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption
      have count := card_le_card inc
      simpa [card_disjSum,lr] using count

private theorem first_exit {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {x y : V} (walk : Within G P x y) (X : Finset V) (hx : x ∈ X) (hy : y ∉ X) :
    ∃ a ∈ X, ∃ z, P z ∧ z ∉ X ∧ G.Adj a z := by
  classical
  induction walk with
  | refl _ => exact (hy hx).elim
  | @step u v previous e hv ih =>
    by_cases hu : u ∈ X
    · exact ⟨u,hu,v,hv,hy,e⟩
    · exact ih hu

/-- A new rim vertex reached from the old set consumes one boundary vertex
and introduces at most one. The three triangle vertices were already neighbours. -/
private theorem extend_boundary {k : ℕ} {X : Finset (Vertex k)} {a z : Rim k}
    (ha : Sum.inr a ∈ X) (hz : Sum.inr z ∉ X) (az : (SimpleGraph.cycleGraph _).Adj a z) :
    (vertexBoundary (graph k) (insert (.inr z) X)).card ≤ (vertexBoundary (graph k) X).card := by
  classical
  have two (y : Rim k) (e : (SimpleGraph.cycleGraph _).Adj z y) : y=z-1 ∨ y=z+1 := by
    have m := (SimpleGraph.mem_neighborFinset _ _ _).mpr e
    simpa only [SimpleGraph.cycleGraph_neighborFinset, mem_insert, mem_singleton] using m
  have other : ∃ t : Rim k, ∀ y, (SimpleGraph.cycleGraph _).Adj z y → y ≠ a → y=t := by
    rcases two a az.symm with first | second
    · exact ⟨z+1,fun y e ne => (two y e).resolve_left (fun h => ne (h.trans first.symm))⟩
    · exact ⟨z-1,fun y e ne => (two y e).resolve_right (fun h => ne (h.trans second.symm))⟩
  obtain ⟨t,ht⟩ := other
  let bd := vertexBoundary (graph k) X
  have zbd : Sum.inr z ∈ bd := (mem_vertexBoundary _ _ _).mpr ⟨hz,_,ha,az⟩
  have inc : vertexBoundary (graph k) (insert (.inr z) X) ⊆ insert (.inr t) (bd.erase (.inr z)) := by
    intro v hv
    obtain ⟨out,b,hb,edge⟩ := (mem_vertexBoundary _ _ _).mp hv
    have old : v ∉ X := fun h => out (mem_insert_of_mem h)
    have vz : v ≠ Sum.inr z := fun h => out (h ▸ mem_insert_self _ _)
    have keep (h : v ∈ bd) : v ∈ insert (.inr t) (bd.erase (.inr z)) :=
      mem_insert_of_mem (mem_erase.mpr ⟨vz,h⟩)
    rcases mem_insert.mp hb with rfl|inside
    · cases v with
      | inl v => exact keep ((mem_vertexBoundary _ _ _).mpr ⟨old,_,ha,trivial⟩)
      | inr v =>
        have ne : v ≠ a := fun h => old (h ▸ ha)
        exact mem_insert.mpr (Or.inl (congrArg Sum.inr (ht v edge ne)))
    · exact keep ((mem_vertexBoundary _ _ _).mpr ⟨old,b,inside,edge⟩)
  have le := (card_le_card inc).trans (card_insert_le _ _)
  rw [card_erase_of_mem zbd] at le
  have pos := card_pos.mpr (show bd.Nonempty from ⟨_,zbd⟩)
  change (vertexBoundary _ _).card ≤ bd.card
  omega

/-- A connected rim-only bag has at most five external neighbours in the join. -/
private theorem rim_bag_boundary {k : ℕ} (A : Finset (Vertex k)) (ha : A.Nonempty)
    (rim : ∀ a : Fin 3, Sum.inl a ∉ A)
    (connected : ∀ x ∈ A, ∀ y ∈ A, Within (graph k) (fun z => z ∈ A) x y) :
    (vertexBoundary (graph k) A).card ≤ 5 := by
  classical
  let candidates := A.powerset.filter (fun X => X.Nonempty ∧ (vertexBoundary (graph k) X).card ≤ 5)
  have good (X : Finset (Vertex k)) : X ∈ candidates ↔
      X ⊆ A ∧ X.Nonempty ∧ (vertexBoundary (graph k) X).card ≤ 5 := by simp [candidates]
  obtain ⟨v,hv⟩ := ha
  cases v with
  | inl a => exact (rim a hv).elim
  | inr v =>
    have singleton : vertexBoundary (graph k) {Sum.inr v} = (graph k).neighborFinset (.inr v) := by
      ext w
      simp only [mem_vertexBoundary, mem_singleton, exists_eq_left, SimpleGraph.mem_neighborFinset]
      constructor
      · exact And.right
      · exact fun e => ⟨e.ne.symm,e⟩
    have initial : {Sum.inr v} ∈ candidates := (good _).mpr
      ⟨singleton_subset_iff.mpr hv, singleton_nonempty _, by
        rw [singleton, SimpleGraph.card_neighborFinset_eq_degree,rim_degree]⟩
    obtain ⟨X,hX,maximal⟩ := exists_max_image candidates Finset.card ⟨_, initial⟩
    obtain ⟨xa,nonempty,small⟩ := (good X).mp hX
    by_contra bad
    have ne : X ≠ A := fun h => bad (h ▸ small)
    obtain ⟨y,hy,yn⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨xa,ne⟩)
    obtain ⟨u,hu⟩ := nonempty
    obtain ⟨a,ha,z,hz,zout,e⟩ := first_exit (connected u (xa hu) y hy) X hu yn
    cases a with
    | inl a => exact rim a (xa ha)
    | inr a =>
      cases z with
      | inl z => exact rim z hz
      | inr z =>
        have newGood : insert (.inr z) X ∈ candidates := (good _).mpr
          ⟨insert_subset hz xa, insert_nonempty _ _, (extend_boundary ha zout e).trans small⟩
        have grows := maximal _ newGood
        rw [card_insert_of_not_mem zout] at grows
        omega

/-- Five target vertices have degree six. At least one of their bags misses
all three triangle vertices, where its six contacts violate the rim-bag bound. -/
theorem excludes (k : ℕ) : ¬IsMinor k7minus (graph k) := by
  classical
  rintro ⟨M⟩
  obtain ⟨i,rim⟩ : ∃ i : Fin 5, ∀ a : Fin 3, ¬M.bag i.succ.succ (.inl a) := by
    by_contra h
    push_neg at h
    choose f hf using h
    have inj : Function.Injective f := by
      intro i j eq
      have same := M.exclusive (hf i) (eq ▸ hf j)
      exact Fin.succ_inj.mp (Fin.succ_inj.mp same)
    have count := Fintype.card_le_of_injective f inj
    simp at count
  let center := i.succ.succ
  let A := univ.filter (M.bag center)
  have mem (v : Vertex k) : v ∈ A ↔ M.bag center v := by simp [A]
  obtain ⟨a,ha⟩ := M.inhabited center
  have small := rim_bag_boundary A ⟨a,(mem _).mpr ha⟩
    (fun t h => rim t ((mem _).mp h)) (fun x hx y hy =>
      (M.connected ((mem _).mp hx) ((mem _).mp hy)).mono (fun z h => (mem z).mpr h))
  have full (j : Fin 6) : k7minus.Adj center (center.succAbove j) := by
    have z : center ≠ 0 := by intro eq; have := congrArg Fin.val eq; simp [center] at this
    have o : center ≠ 1 := by intro eq; have := congrArg Fin.val eq; simp [center] at this
    exact ⟨(Fin.succAbove_ne _ _).symm, by tauto⟩
  choose inBag outBag hIn hOut edges using fun j => M.contact (full j)
  have inj : Function.Injective outBag := by
    intro r s eq
    exact Fin.succAbove_right_injective (M.exclusive (hOut r) (eq ▸ hOut s))
  have bound := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin 6)))
      (t := vertexBoundary (graph k) A) outBag (fun j _ =>
        (mem_vertexBoundary _ _ _).mpr
          ⟨fun h => Fin.succAbove_ne center j (M.exclusive (hOut j) ((mem _).mp h)),
           _, (mem _).mpr (hIn j), edges j⟩) inj.injOn
  simp only [card_univ, Fintype.card_fin] at bound
  omega

/-- Canonical finite graph labels used in the extremal statement. -/
def host (k : ℕ) : Graph :=
  ⟨3+(k+3), (graph k).comap (finSumFinEquiv (m := 3) (n := k+3)).symm⟩

private def hostIso (k : ℕ) : (host k).graph ≃g graph k :=
  SimpleGraph.Iso.comap (finSumFinEquiv (m := 3) (n := k+3)).symm _

private theorem map_boundary {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (A : Finset V) :
    (vertexBoundary G A).map f.toEquiv.toEmbedding = vertexBoundary H (A.map f.toEquiv.toEmbedding) := by
  classical
  have mem (S : Finset V) (z : V) : f z ∈ S.map f.toEquiv.toEmbedding ↔ z ∈ S := by
    constructor
    · rintro h
      obtain ⟨w,hw,eq⟩ := mem_map.mp h
      exact f.injective eq ▸ hw
    · exact fun h => mem_map.mpr ⟨z,h,rfl⟩
  ext y
  obtain ⟨x,rfl⟩ := f.surjective y
  rw [mem,mem_vertexBoundary,mem_vertexBoundary,mem]
  constructor
  · rintro ⟨out,z,hz,e⟩
    exact ⟨out,f z,(mem A z).mpr hz,f.map_rel_iff.mpr e⟩
  · rintro ⟨out,z,hz,e⟩
    obtain ⟨w,rfl⟩ := f.surjective z
    exact ⟨out,w,(mem A w).mp hz,f.map_rel_iff.mp e⟩

theorem five_connected (k : ℕ) : Graph.KConnected 5 (host k) := by
  classical
  constructor
  · change 5 < 3+(k+3)
    omega
  intro A B ha hb hsep
  let f := hostIso k
  let e := f.toEquiv.toEmbedding
  have sep : anticompletePair (graph k) (A.map e) (B.map e) := by
    constructor
    · apply disjoint_left.mpr
      intro z hzA hzB
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hzA
      obtain ⟨b,hb,eq⟩ := mem_map.mp hzB
      exact disjoint_left.mp hsep.1 ha (e.injective eq ▸ hb)
    · rintro a ha b hb edge
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
      exact hsep.2 x hx y hy (f.map_rel_iff.mp edge)
  have h := boundary_five (A.map e) (B.map e) ha.map hb.map sep
  rw [← map_boundary f A, card_map] at h
  exact h

/-- For every order `k+6`, the graph formed by joining `K₃` to `C_(k+3)`
is five-connected, has exactly `4(k+6)−9` edges, excludes `K₇⁻`, and is
distinct up to isomorphism from the exceptional `K_{2,2,2,2}`. -/
theorem sharpWitness (k : ℕ) : (host k).n = k+6 ∧ (host k).edges + 9 = 4*(host k).n ∧
    Graph.KConnected 5 (host k) ∧ ¬IsMinor k7minus (host k).graph ∧
      ¬Nonempty ((host k).graph ≃g crossPolytope) := by
  classical
  have order : (host k).n = k+6 := by change 3+(k+3)=k+6; omega
  have count : (host k).edges = (graph k).edgeFinset.card := by
    change (host k).graph.edgeFinset.card = _
    rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
    exact Fintype.card_congr (hostIso k).mapEdgeSet
  have targetCount : (host k).edges + 9 = 4*(host k).n := by
    rw [count,order]
    exact edge_count k
  refine ⟨order,targetCount,five_connected k,?_,?_⟩
  · intro minor
    let f := hostIso k
    exact excludes k (minor.trans ⟨Model.ofInjectiveHom f f.injective (fun h => f.map_rel_iff.mpr h)⟩)
  · rintro ⟨f⟩
    have eq : (host k).edges = crossPolytope.edgeFinset.card := by
      change (host k).graph.edgeFinset.card = _
      rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
      exact Fintype.card_congr f.mapEdgeSet
    rw [crossPolytopeEdgeCount] at eq
    omega

end C21.CycleJoin
