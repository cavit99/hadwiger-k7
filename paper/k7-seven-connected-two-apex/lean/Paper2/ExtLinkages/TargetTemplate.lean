module

public import Paper2.ExtLinkages.TargetRerouting
import GraphMinor.GM09.Section3c

/-! Fixed boundary leaves and movable trivalent centres for the target
rerouting argument. A leaf can coincide with its neighbour, represented
by a singleton pendant path. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor.GM09

/-- The finite pattern of a subcubic target with prescribed leaves. -/
structure TargetTemplate (n r : ℕ) where
  a : Fin r → Fin n
  b : Fin r → Fin n
  leaves : Set (Fin n)
  noLoop : ∀ e, a e ≠ b e
  edgesInjective : Function.Injective fun e => s(a e, b e)
  leafEdge : ∀ v ∈ leaves, ∃! e, a e = v ∨ b e = v
  star : ∀ v ∉ leaves, ∃ f : Fin 3 ↪ Fin r, range f = {e | a e = v ∨ b e = v}
  forest : (SimpleGraph.fromEdgeSet (range fun e => s(a e, b e))).IsAcyclic

namespace TargetTemplate

variable {n r : ℕ} (T : TargetTemplate n r)

/-- The path with index `e` has the two indicated endpoints, in either orientation. -/
def Joins (e : Fin r) (u v : Fin n) : Prop :=
  (T.a e = u ∧ T.b e = v) ∨ (T.a e = v ∧ T.b e = u)

/-- A placement fixes the boundary leaves and allows coincidence only
for a leaf and its neighbouring junction. -/
def Placement {V : Type} (fixed c : Fin n → V) : Prop :=
  (∀ v ∈ T.leaves, c v = fixed v) ∧
  ∀ u v, u ≠ v → c u = c v →
    (u ∈ T.leaves ∧ v ∉ T.leaves ∨ v ∈ T.leaves ∧ u ∉ T.leaves) ∧ ∃ e, T.Joins e u v

theorem Placement.update_at_junction {V : Type} {fixed c : Fin n → V}
    (hc : T.Placement fixed c) {w : Fin n} (hw : w ∉ T.leaves) {z : V} (hz : z ∉ range c) :
    T.Placement fixed (Function.update c w z) := by
  refine ⟨fun v hv => ?_, fun u v huv he => ?_⟩
  · have h : v ≠ w := fun h => hw (h ▸ hv)
    rw [Function.update_of_ne h]
    exact hc.1 v hv
  · by_cases hu : u = w
    · subst u
      rw [Function.update_self, Function.update_of_ne huv.symm] at he
      exact (hz ⟨v, he.symm⟩).elim
    · by_cases hv : v = w
      · subst v
        rw [Function.update_of_ne hu, Function.update_self] at he
        exact (hz ⟨u, he⟩).elim
      · rw [Function.update_of_ne hu, Function.update_of_ne hv] at he
        exact hc.2 u v huv he

theorem Joins.incident_left {e : Fin r} {u v : Fin n} (h : T.Joins e u v) :
    T.a e = u ∨ T.b e = u := h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)

theorem Joins.incident_right {e : Fin r} {u v : Fin n} (h : T.Joins e u v) :
    T.a e = v ∨ T.b e = v := h.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)

private theorem leaf_forces_edge {e f : Fin r} {v : Fin n} (hv : v ∈ T.leaves)
    (he : T.a e = v ∨ T.b e = v) (hf : T.a f = v ∨ T.b f = v) : e = f := by
  obtain ⟨_, _, h⟩ := T.leafEdge v hv
  exact (h e he).trans (h f hf).symm

/-- Geometric membership of a junction in an edge path is equivalent
to the corresponding template incidence, including a collapsed leaf. -/
theorem junction_mem_path_iff {V E : Type} {G : Graph V E} {fixed c : Fin n → V}
    (hc : T.Placement fixed c) (P : SubdivisionPaths G c T.a T.b) {w : Fin n} (hw : w ∉ T.leaves)
    (e : Fin r) : c w ∈ V(P.path e) ↔ T.a e = w ∨ T.b e = w := by
  refine ⟨fun h => ?_, ?_⟩
  · have key {v : Fin n} (hv : T.a e = v ∨ T.b e = v) (he : c w = c v) := by
      by_cases h : w = v
      · exact h.symm ▸ hv
      · obtain ⟨hvw, f, hf⟩ := hc.2 w v h he
        have hvl : v ∈ T.leaves := hvw.elim (fun hw' => (hw hw'.1).elim) And.left
        have heq := T.leaf_forces_edge hvl hv (hf.incident_right T)
        exact heq.symm ▸ hf.incident_left T
    rcases (P.centres e).subset ⟨h, mem_range_self _⟩ with h | h
    · exact key (Or.inl rfl) h
    · exact key (Or.inr rfl) h
  · rintro (h | h)
    · exact h ▸ (P.ends e).left_mem
    · exact h ▸ (P.ends e).right_mem

theorem live_endpoints_distinct_indices {V : Type} {fixed c : Fin n → V}
    (hc : T.Placement fixed c) {i j : Fin r} {u v : Fin n}
    (hi : c (T.a i) ≠ c (T.b i)) (hj : c (T.a j) ≠ c (T.b j))
    (hu : T.a i = u ∨ T.b i = u) (hv : T.a j = v ∨ T.b j = v)
    (h : c u = c v) : u = v := by
  by_contra hne
  obtain ⟨hl, e, he⟩ := hc.2 u v hne h
  have heq : c (T.a e) = c (T.b e) := by
    rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> first | exact h | exact h.symm
  rcases hl with ⟨hl, _⟩ | ⟨hl, _⟩
  · exact hi (T.leaf_forces_edge hl (he.incident_left T) hu ▸ heq)
  · exact hj (T.leaf_forces_edge hl (he.incident_right T) hv ▸ heq)

/-- Distinct edge paths in the template share no edges. -/
theorem path_edges_disjoint {V E : Type} {G : Graph V E} {fixed c : Fin n → V}
    (hc : T.Placement fixed c) (P : SubdivisionPaths G c T.a T.b) :
    Pairwise fun i j => Disjoint E(P.path i) E(P.path j) := by
  intro i j hij
  have empty_of_collapsed (k : Fin r) (h : c (T.a k) = c (T.b k)) : E(P.path k) = ∅ :=
    (show IsGraphPathWithEnds G (P.path k) (c (T.a k)) (c (T.a k)) from
      h.symm ▸ P.ends k).eq_of_same_ends.2
  by_cases hi : c (T.a i) ≠ c (T.b i)
  · by_cases hj : c (T.a j) ≠ c (T.b j)
    · have hsub : (V(P.path i) ∩ V(P.path j)).Subsingleton := by
        intro u hu v hv
        by_contra hne
        have in_i (z : V) (hz : z ∈ V(P.path i) ∩ V(P.path j)) :
            z ∈ ({c (T.a i), c (T.b i)} : Set V) :=
          (P.centres i).subset ⟨hz.1, P.meet hij hz⟩
        have in_j (z : V) (hz : z ∈ V(P.path i) ∩ V(P.path j)) :
            z ∈ ({c (T.a j), c (T.b j)} : Set V) :=
          (P.centres j).subset ⟨hz.2, P.meet hij hz⟩
        have eqs : (T.a i = T.a j ∧ T.b i = T.b j) ∨ (T.a i = T.b j ∧ T.b i = T.a j) := by
          have matchEnds (u v : V) (hu : u ∈ ({c (T.a i), c (T.b i)} : Set V))
              (hv : v ∈ ({c (T.a i), c (T.b i)} : Set V)) (huv : u ≠ v) :
              (u = c (T.a i) ∧ v = c (T.b i)) ∨ (u = c (T.b i) ∧ v = c (T.a i)) := by
            rcases hu with h₁ | h₁ <;> rcases hv with h₂ | h₂
            · exact (huv (h₁.trans h₂.symm)).elim
            · exact Or.inl ⟨h₁, h₂⟩
            · exact Or.inr ⟨h₁, h₂⟩
            · exact (huv (h₁.trans h₂.symm)).elim
          obtain ⟨hua, hvb⟩ | ⟨hub, hva⟩ := matchEnds u v (in_i u hu) (in_i v hv) hne
          all_goals
            have haJ : c (T.a i) ∈ ({c (T.a j), c (T.b j)} : Set V) := by
              first | exact hua ▸ in_j u hu | exact hva ▸ in_j v hv
            have hbJ : c (T.b i) ∈ ({c (T.a j), c (T.b j)} : Set V) := by
              first | exact hvb ▸ in_j v hv | exact hub ▸ in_j u hu
            rcases haJ with ha | ha <;> rcases hbJ with hb | hb
            · exact (hi (ha.trans hb.symm)).elim
            · exact Or.inl ⟨T.live_endpoints_distinct_indices hc hi hj (Or.inl rfl) (Or.inl rfl) ha,
                T.live_endpoints_distinct_indices hc hi hj (Or.inr rfl) (Or.inr rfl) hb⟩
            · exact Or.inr ⟨T.live_endpoints_distinct_indices hc hi hj (Or.inl rfl) (Or.inr rfl) ha,
                T.live_endpoints_distinct_indices hc hi hj (Or.inr rfl) (Or.inl rfl) hb⟩
            · exact (hi (ha.trans hb.symm)).elim
        exact hij (T.edgesInjective (Sym2.eq_iff.mpr eqs))
      rcases hsub.eq_empty_or_singleton with he | ⟨z, he⟩
      · exact disjoint_edgeSet_of_inter_singleton (P.ends i) (P.ends j).le
          (he ▸ empty_subset ({c (T.a i)} : Set V))
      · exact disjoint_edgeSet_of_inter_singleton (P.ends i) (P.ends j).le he.subset
    · rw [empty_of_collapsed j (not_ne_iff.mp hj)]
      exact disjoint_empty _
  · rw [empty_of_collapsed i (not_ne_iff.mp hi)]
    exact empty_disjoint _

/-- Enumerate the arms of a junction with two nominated arms first. -/
theorem ordered_star {w : Fin n} (hw : w ∉ T.leaves) {i j : Fin r} (hij : i ≠ j)
    (hi : T.a i = w ∨ T.b i = w) (hj : T.a j = w ∨ T.b j = w) :
    ∃ e : Fin 3 ↪ Fin r, e 0 = i ∧ e 1 = j ∧ range e = {k | T.a k = w ∨ T.b k = w} := by
  classical
  obtain ⟨g, hg⟩ := T.star w hw
  obtain ⟨p, hp⟩ : i ∈ range g := hg.symm ▸ hi
  obtain ⟨q, hq⟩ : j ∈ range g := hg.symm ▸ hj
  have hpq : p ≠ q := fun h => hij (hp.symm.trans (h ▸ hq))
  obtain ⟨s, hsp, hsq⟩ : ∃ s : Fin 3, s ≠ p ∧ s ≠ q := by
    fin_cases p <;> fin_cases q <;> first | exact (hpq rfl).elim | decide
  let f : Fin 3 → Fin 3 := ![p, q, s]
  have hf : Function.Injective f := by
    intro u v h
    fin_cases u <;> fin_cases v <;>
      first | rfl | exact (hpq h).elim | exact (hpq h.symm).elim |
        exact (hsp h).elim | exact (hsp h.symm).elim | exact (hsq h).elim | exact (hsq h.symm).elim
  let e := (⟨f, hf⟩ : Fin 3 ↪ Fin 3).trans g
  refine ⟨e, hp, hq, ?_⟩
  change range (g ∘ f) = _
  rw [range_comp, (Finite.injective_iff_surjective.mp hf).range_eq, image_univ, hg]

/-- The local shortcut rule for two named template arms. The third arm
and the fixed leaf which may lie at the old junction are both retained. -/
theorem ring_shortcut_across_junction_blocked {V E : Type} {G : Graph V E} {fixed c : Fin n → V}
    (hc : T.Placement fixed c) (P : SubdivisionPaths G c T.a T.b) (rings : Set E) (hG : E(G).Finite)
    {w : Fin n} (hw : w ∉ T.leaves) {i j : Fin r} (hij : i ≠ j)
    (hi : T.a i = w ∨ T.b i = w) (hj : T.a j = w ∨ T.b j = w)
    {x y : V} {Q I : Graph V E}
    (hmin : ∀ P' : SubdivisionPaths G (Function.update c w y) T.a T.b,
      (P.offRingEdges rings).ncard ≤ (P'.offRingEdges rings).ncard)
    (hI : IsGraphPathWithEnds (P.path i) I (c w) x) (hy : y ∈ V(P.path j))
    (hQ : IsGraphPathWithEnds G Q x y) (hQr : E(Q) ⊆ rings)
    (hQc : Disjoint V(Q) (range c)) (hE : (E(I) \ rings).Nonempty) :
    ∃ z ∈ V(Q) \ {x, y}, z ∈ ⋃ j, V(P.path j) := by
  classical
  obtain ⟨e, he₀, he₁, he⟩ := T.ordered_star hw hij hi hj
  let t (k : Fin 3) := if T.a (e k) = w then T.b (e k) else T.a (e k)
  have hstar (k : Fin 3) : T.Joins (e k) w (t k) := by
    have hk : e k ∈ {i | T.a i = w ∨ T.b i = w} := he ▸ mem_range_self k
    by_cases ha : T.a (e k) = w
    · exact Or.inl ⟨ha, (ite_eq_left ha).symm⟩
    · exact Or.inr ⟨(ite_eq_right ha).symm, hk.resolve_left ha⟩
  have ht (k : Fin 3) : t k ≠ w := by
    intro h
    have hjoin := hstar k
    rw [h] at hjoin
    rcases hjoin with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact T.noLoop _ (ha.trans hb.symm)
  have hfar (u : Fin n) (hu : u ≠ w) (h : c u = c w) : c w ∈ range (c ∘ t) := by
    obtain ⟨_, f, hf⟩ := hc.2 u w hu h
    obtain ⟨k, hk⟩ : f ∈ range e := he.symm ▸ hf.incident_right T
    have h' : t k = u := by
      dsimp only [t]
      rw [hk]
      rcases hf with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, ite_eq_right hu]
      · rw [ha, ite_eq_left rfl, hb]
    exact ⟨k, by change c (t k) = c w; rwa [h']⟩
  have hout (f : Fin r) (hf : f ∉ range e) : c w ∉ V(P.path f) := by
    rw [he] at hf
    exact fun h => hf ((T.junction_mem_path_iff hc P hw f).mp h)
  have hmeet : Pairwise fun k l : Fin 3 => V(P.path (e k)) ∩ V(P.path (e l)) = {c w} := by
    intro k l hkl
    have hcw (k : Fin 3) : c w ∈ V(P.path (e k)) :=
      (T.junction_mem_path_iff hc P hw _).mpr ((hstar k).incident_left T)
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hcw k, hcw l⟩)
    rintro z ⟨hzk, hzl⟩
    change z = c w
    by_contra hz
    have equal (k : Fin 3) (hp : z ∈ V(P.path (e k))) (hc : z ∈ range c) : z = c (t k) := by
      have hz' := (P.centres (e k)).subset ⟨hp, hc⟩
      rcases hstar k with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb] at hz'
        exact hz'.resolve_left hz
      · rw [ha, hb] at hz'
        exact hz'.resolve_right hz
    have hzc := P.meet (e.injective.ne hkl) ⟨hzk, hzl⟩
    have hzk' := equal k hzk hzc
    have hzl' := equal l hzl hzc
    have live (k : Fin 3) (h : z = c (t k)) : c (T.a (e k)) ≠ c (T.b (e k)) := by
      rcases hstar k with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb, ← h]
        exact Ne.symm hz
      · rw [ha, hb, ← h]
        exact hz
    have htkl := T.live_endpoints_distinct_indices hc (live k hzk') (live l hzl')
      ((hstar k).incident_right T) ((hstar l).incident_right T) (hzk'.symm.trans hzl')
    have labels (k : Fin 3) : s(T.a (e k), T.b (e k)) = s(w, t k) := by
      rcases hstar k with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> apply Sym2.eq_iff.mpr
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
    exact hkl (e.injective (T.edgesInjective ((labels k).trans (htkl.symm ▸ (labels l).symm))))
  exact P.ring_shortcut_across_centre_blocked rings hG w e t
    (fun k => (hstar k).elim Or.inl (fun h => Or.inr h.symm)) ht hout hfar hmeet
    (T.path_edges_disjoint hc P) hmin (he₀.symm ▸ hI) (he₁.symm ▸ hy) hQ hQr hQc hE

/-- If at most one arm is blocked, two distinct arms remain. -/
theorem two_arms_unblocked {w : Fin n} (hw : w ∉ T.leaves) (blocked : Fin r → Prop)
    (hone : ∀ i j, (T.a i = w ∨ T.b i = w) → (T.a j = w ∨ T.b j = w) →
      blocked i → blocked j → i = j) :
    ∃ i j u v, i ≠ j ∧ T.Joins i w u ∧ T.Joins j w v ∧ ¬ blocked i ∧ ¬ blocked j := by
  classical
  obtain ⟨e, he⟩ := T.star w hw
  have hinc (i : Fin 3) : e i ∈ {j | T.a j = w ∨ T.b j = w} := he ▸ mem_range_self i
  have hfar (i : Fin 3) : ∃ u, T.Joins (e i) w u := by
    rcases hinc i with he | he
    · exact ⟨T.b (e i), Or.inl ⟨he, rfl⟩⟩
    · exact ⟨T.a (e i), Or.inr ⟨rfl, he⟩⟩
  have disallow {i j : Fin 3} (hij : i ≠ j) (hi : blocked (e i)) : ¬ blocked (e j) :=
    fun hj => hij (e.injective (hone _ _ (hinc i) (hinc j) hi hj))
  have build {i j : Fin 3} (hij : i ≠ j) (hi : ¬ blocked (e i)) (hj : ¬ blocked (e j)) :
      ∃ i j u v, i ≠ j ∧ T.Joins i w u ∧ T.Joins j w v ∧ ¬ blocked i ∧ ¬ blocked j := by
    obtain ⟨u, hu⟩ := hfar i
    obtain ⟨v, hv⟩ := hfar j
    exact ⟨e i, e j, u, v, e.injective.ne hij, hu, hv, hi, hj⟩
  by_cases h₀ : blocked (e 0)
  · exact build (show (1 : Fin 3) ≠ 2 by decide) (disallow (by decide) h₀) (disallow (by decide) h₀)
  by_cases h₁ : blocked (e 1)
  · exact build (show (0 : Fin 3) ≠ 2 by decide) h₀ (disallow (by decide) h₁)
  · exact build (show (0 : Fin 3) ≠ 1 by decide) h₀ h₁

/-- The graph on the indices of the template centres. -/
def graph : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (range fun e => s(T.a e, T.b e))

theorem adj_iff {u v : Fin n} : T.graph.Adj u v ↔ ∃ i, T.Joins i u v := by
  rw [graph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨i, hi⟩, _⟩
    exact ⟨i, Sym2.eq_iff.mp hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨⟨i, Sym2.eq_iff.mpr hi⟩, ?_⟩
    intro h
    subst v
    rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact T.noLoop i (ha.trans hb.symm)

theorem Joins.ne {i : Fin r} {u v : Fin n} (h : T.Joins i u v) : u ≠ v :=
  (T.adj_iff.mpr ⟨i, h⟩).ne

theorem Joins.label {i : Fin r} {u v : Fin n} (h : T.Joins i u v) :
    s(T.a i, T.b i) = s(u, v) := Sym2.eq_iff.mpr h

theorem Joins.path {V E : Type} {G : Graph V E} {c : Fin n → V}
    (P : SubdivisionPaths G c T.a T.b) {i : Fin r} {u v : Fin n} (h : T.Joins i u v) :
    IsGraphPathWithEnds G (P.path i) (c u) (c v) := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simpa only [ha, hb] using P.ends i
  · simpa only [ha, hb] using (P.ends i).symm

end TargetTemplate
end Paper2.ExtLinkages
