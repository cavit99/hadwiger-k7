module

public import Paper2.ExtKNTW18Leaps.AugmentingLinkage
import GraphMinor.GM09.Section6
import Mathlib.Data.List.Chain

@[expose] public section

namespace Paper2.ExtKNTW18Leaps.OrderedLinkage

open Set Graph GraphMinor.GM09

variable {V E : Type} {G : Graph V E} {A B : Set V} {n : ℕ}
variable {R : OrderedLinkage G A B n}

/-- A backward step from an arrival on a linkage path to an earlier
departure on that same path. -/
def Back (R : OrderedLinkage G A B n) (v w : V) : Prop :=
  ∃ (i : Fin n) (p q : Fin (R.length i + 1)),
    p < q ∧ v = R.vertex i q ∧ w = R.vertex i p

private theorem back_trans {u v w : V}
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2)
    (huv : R.Back u v) (hvw : R.Back v w) : R.Back u w := by
  obtain ⟨i, p, q, hpq, rfl, rfl⟩ := huv
  obtain ⟨j, p', q', hpq', hq, rfl⟩ := hvw
  have he : (⟨i, p⟩ : (i : Fin n) × Fin (R.length i + 1)) = ⟨j, q'⟩ := hinj hq
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp he
  exact ⟨i, p', q, hpq'.trans hpq, rfl, rfl⟩

/-- The graph paths of an augmentation, represented by their ordered
endpoint pairs. The gaps between paths are backward steps. -/
structure BridgeChain (R : OrderedLinkage G A B n) (x y : V) (l : List (V × V)) : Prop where
  first : l.head?.map Prod.fst = some x
  last : l.getLast?.map Prod.snd = some y
  paths : ∀ p ∈ l, R.Bridge p.1 p.2
  backwards : l.IsChain (fun p q => R.Back p.2 q.1)

private theorem exists_chain {x z y : V} (h : Relation.ReflTransGen R.BridgeBack x z)
    (hy : R.Bridge z y) :
    ∃ l, R.BridgeChain x y l := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[(z, y)], rfl, rfl, by simpa, .singleton _⟩
  | head hstep _ ih =>
    obtain ⟨i, p, q, hpq, hpath, rfl⟩ := hstep
    obtain ⟨l, hchain⟩ := ih
    rcases l with _ | ⟨⟨a, b⟩, l⟩
    · have hnil := hchain.first
      simp at hnil
    · have ha : a = R.vertex i p := by simpa using hchain.first
      refine ⟨(_, R.vertex i q) :: (a, b) :: l, rfl, ?_, ?_, ?_⟩
      · simpa only [List.getLast?_cons_cons] using hchain.last
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hpath
        · exact hchain.paths _ hs
      · exact .cons_cons ⟨i, p, q, hpq, rfl, ha⟩ hchain.backwards

private theorem paths_of_chain_shortcut {x y : V} {l m r : List (V × V)} {a b : V × V}
    (h : R.BridgeChain x y (l ++ (a :: m) ++ (b :: r)))
    (hbridge : R.Bridge a.1 b.2) :
    R.BridgeChain x y (l ++ ((a.1, b.2) :: r)) := by
  have hlast : (b :: r).getLast?.map Prod.snd = some y := by
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using h.last
  have h' := h
  rw [List.append_assoc, List.cons_append] at h'
  have hchain := List.isChain_append.mp h'.backwards
  have htail : (b :: r).IsChain (fun p q => R.Back p.2 q.1) :=
    (List.isChain_append.mp (List.isChain_cons.mp hchain.2.1).2).2.1
  refine ⟨?_, ?_, ?_, hchain.1.append
    ((List.isChain_cons.mp htail).2.cons (List.isChain_cons.mp htail).1) ?_⟩
  · cases l <;> simpa using h'.first
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    cases r <;> simpa using hlast
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h'.paths p (List.mem_append_left _ hp)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hbridge
    · exact h'.paths p (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ hp))))
  · intro p hp q hq
    have he : (a.1, b.2) = q := by simpa using hq
    subst q
    exact hchain.2.2 p hp a rfl

private theorem paths_of_chain_back_shortcut {x y : V} {l m r : List (V × V)} {a b : V × V}
    (h : R.BridgeChain x y (l ++ (a :: m) ++ (b :: r)))
    (hback : R.Back a.2 b.1) :
    R.BridgeChain x y (l ++ (a :: b :: r)) := by
  have hlast : (b :: r).getLast?.map Prod.snd = some y := by
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using h.last
  have h' := h
  rw [List.append_assoc, List.cons_append] at h'
  have hchain := List.isChain_append.mp h'.backwards
  have htail : (b :: r).IsChain (fun p q => R.Back p.2 q.1) :=
    (List.isChain_append.mp (List.isChain_cons.mp hchain.2.1).2).2.1
  refine ⟨?_, ?_, ?_, hchain.1.append (.cons_cons hback htail) hchain.2.2⟩
  · simpa using h'.first
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons]
    exact hlast
  · simp only [List.mem_append, List.mem_cons]
    rintro p (hp | rfl | rfl | hp)
    · exact h'.paths p (List.mem_append_left _ hp)
    · exact h'.paths _ (by simp)
    · exact h'.paths _ (by simp)
    · exact h'.paths p (by simp [hp])

/-- A shortest chain has no path that can replace two or more of its
successive paths. It also has no backward step that skips an
intervening path. -/
theorem exists_chain_without_shortcuts {x z y : V}
    (h : Relation.ReflTransGen R.BridgeBack x z) (hy : R.Bridge z y) :
    ∃ l, R.BridgeChain x y l ∧
      ∀ l₁ l₂ l₃ a b, l = l₁ ++ (a :: l₂) ++ (b :: l₃) →
        (¬ R.Bridge a.1 b.2) ∧ (l₂ ≠ [] → ¬ R.Back a.2 b.1) := by
  let eligible (k : ℕ) := ∃ l : List (V × V), R.BridgeChain x y l ∧ l.length = k
  have hne : ∃ k, eligible k := by
    obtain ⟨l, hl⟩ := exists_chain h hy
    exact ⟨l.length, l, hl, rfl⟩
  classical
  obtain ⟨l, hl, hlen⟩ := Nat.find_spec hne
  refine ⟨l, hl, fun l₁ l₂ l₃ a b he => ⟨?_, ?_⟩⟩
  · intro hbridge
    have hshort := paths_of_chain_shortcut (he ▸ hl) hbridge
    have hbound := Nat.find_min' hne ⟨_, hshort, rfl⟩
    rw [← hlen, he] at hbound
    simp only [List.length_append, List.length_cons] at hbound
    omega
  · intro hnonempty hback
    have hshort := paths_of_chain_back_shortcut (he ▸ hl) hback
    have hbound := Nat.find_min' hne ⟨_, hshort, rfl⟩
    have hpos := List.length_pos_iff.mpr hnonempty
    rw [← hlen, he] at hbound
    simp only [List.length_append, List.length_cons] at hbound
    omega

/-- The paths in a shortest chain between unused terminals have
distinct ends. An internal trivial path would join two consecutive
backward steps on the same linkage path. -/
theorem ne_ends_of_chain_without_shortcuts {x y : V} {l : List (V × V)}
    (hchain : R.BridgeChain x y l) (hxy : x ≠ y)
    (hfx : ∀ i j, R.vertex i j ≠ x) (hfy : ∀ i j, R.vertex i j ≠ y)
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2)
    (hno : ∀ l₁ l₂ l₃ a b, l = l₁ ++ (a :: l₂) ++ (b :: l₃) →
      l₂ ≠ [] → ¬ R.Back a.2 b.1)
    {a : V × V} (ha : a ∈ l) : a.1 ≠ a.2 := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  obtain ⟨v, w⟩ := a
  intro he
  change v = w at he
  subst w
  induction l₁ using List.reverseRecOn with
  | nil =>
    have hx : v = x := by simpa using hchain.first
    cases l₂ with
    | nil =>
      have hy : v = y := by simpa using hchain.last
      exact hxy (hx.symm.trans hy)
    | cons b l₂ =>
      obtain ⟨i, p, q, _, hv, _⟩ := (List.isChain_cons_cons.mp hchain.backwards).1
      exact hfx i q (hv.symm.trans hx)
  | append_singleton l₁ a _ =>
    have hl := hchain.backwards
    rw [List.append_assoc, List.singleton_append] at hl
    have hb := (List.isChain_cons_cons.mp hl.right_of_append).1
    cases l₂ with
    | nil =>
      have hy : v = y := by simpa using hchain.last
      obtain ⟨i, p, q, _, _, hv⟩ := hb
      exact hfy i p (hv.symm.trans hy)
    | cons b l₂ =>
      have hc := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hl.right_of_append).2).1
      exact hno l₁ [(v, v)] l₂ a b (by simp [List.append_assoc]) (by simp)
        (back_trans hinj hb hc)

/-- An off-frame intersection between two paths lets the earlier start
reach the later end by a single path whose interior avoids the frame. -/
theorem bridge_of_intersecting_interiors {P Q : Graph V E} {a b c d v : V}
    (hP : IsGraphPathWithEnds G P a b) (hQ : IsGraphPathWithEnds G Q c d)
    (hvP : v ∈ V(P)) (hvQ : v ∈ V(Q)) (hv : v ∉ R.frame)
    (hb : b ∈ R.frame) (hc : c ∈ R.frame)
    (hPframe : ∀ w ∈ V(P), w ≠ a → w ≠ b → w ∉ R.frame)
    (hQframe : ∀ w ∈ V(Q), w ≠ c → w ≠ d → w ∉ R.frame) :
    R.Bridge a d := by
  obtain ⟨P₁, P₂, hP₁, _, hP₁path, hP₂path, _, hPmeet, _⟩ := hP.exists_split_at hvP
  obtain ⟨Q₁, Q₂, _, hQ₂, hQ₁path, hQ₂path, _, hQmeet, _⟩ := hQ.exists_split_at hvQ
  have hb₁ : b ∉ V(P₁) := fun hm => hv
    ((show b ∈ ({v} : Set V) from hPmeet ▸ ⟨hm, hP₂path.right_mem⟩) ▸ hb)
  have hc₂ : c ∉ V(Q₂) := fun hm => hv
    ((show c ∈ ({v} : Set V) from hQmeet ▸ ⟨hQ₁path.left_mem, hm⟩) ▸ hc)
  obtain ⟨T, hT, hsub⟩ := Society.exists_path_subset_union_of_paths
    (hP₁path.mono hP.le) (hQ₂path.mono hQ.le)
  refine ⟨T, hT, fun w hw hwa hwd => ?_⟩
  rcases hsub hw with hw₁ | hw₂
  · exact hPframe w (hP₁.vertexSet_mono hw₁) hwa (fun he => hb₁ (he ▸ hw₁))
  · exact hQframe w (hQ₂.vertexSet_mono hw₂) (fun he => hc₂ (he ▸ hw₂)) hwd

/-- In a chain with no shortcut between an earlier start and a later
end, the forward paths chosen for two distinct positions have disjoint
interiors off the frame. -/
theorem disjoint_off_frame_of_no_shortcut {x y : V} {l m r : List (V × V)}
    {a b : V × V} {P Q : Graph V E}
    (hchain : R.BridgeChain x y (l ++ (a :: m) ++ (b :: r)))
    (hno : ¬ R.Bridge a.1 b.2)
    (hP : IsGraphPathWithEnds G P a.1 a.2) (hQ : IsGraphPathWithEnds G Q b.1 b.2)
    (hPframe : ∀ w ∈ V(P), w ≠ a.1 → w ≠ a.2 → w ∉ R.frame)
    (hQframe : ∀ w ∈ V(Q), w ≠ b.1 → w ≠ b.2 → w ∉ R.frame) :
    Disjoint (V(P) \ R.frame) (V(Q) \ R.frame) := by
  have on_frame {v w} (h : R.Back v w) : v ∈ R.frame ∧ w ∈ R.frame := by
    obtain ⟨i, p, q, _, rfl, rfl⟩ := h
    exact ⟨Or.inr (mem_iUnion.mpr ⟨i, mem_range_self q⟩),
      Or.inr (mem_iUnion.mpr ⟨i, mem_range_self p⟩)⟩
  have ha : a.2 ∈ R.frame := by
    have hchain' := hchain.backwards
    rw [List.append_assoc, List.cons_append] at hchain'
    have hs := (List.isChain_cons.mp hchain'.right_of_append).1
    cases m with
    | nil => exact (on_frame (hs b rfl)).1
    | cons c m => exact (on_frame (hs c rfl)).1
  have hb : b.1 ∈ R.frame := by
    have hleft : l ++ a :: m ≠ [] := by simp
    have hs := hchain.backwards.rel_getLast_head_of_append hleft (List.cons_ne_nil _ _)
    exact (on_frame hs).2
  exact Set.disjoint_left.mpr fun v hv₁ hv₂ =>
    hno (bridge_of_intersecting_interiors hP hQ hv₁.1 hv₂.1 hv₁.2 ha hb hPframe hQframe)

end Paper2.ExtKNTW18Leaps.OrderedLinkage

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 OrderedLinkage

/-- When the common terminals already belong to the prescribed linkage,
a shortest residual augmentation starts and ends at distinct unused
terminals. This permits trivial spokes at common terminals while keeping
all the forward paths nontrivial. -/
theorem nontrivial_augmentation_or_separation {V E : Type} {G : Graph V E} {A B : Set V} {n : ℕ}
    {P : Fin n → Graph V E} {a b : Fin n → V}
    (hP : ∀ i, IsFromToPathWithEnds G (P i) A B (a i) (b i))
    (hdis : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hA : A ⊆ V(G)) (hB : B ⊆ V(G)) (hcommon : A ∩ B ⊆ ⋃ i, V(P i)) :
    (∃ R : OrderedLinkage G A B n, (∀ i, range (R.vertex i) = V(P i)) ∧
      (∀ i, ∃ W : GraphWalk (P i) (a i) (b i), W.IsSimple ∧ List.ofFn (R.vertex i) = W.support) ∧
      Function.Injective (fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2) ∧
      ∃ x ∈ A \ B, ∃ y ∈ B \ A, (∀ i j, R.vertex i j ≠ x) ∧ (∀ i j, R.vertex i j ≠ y) ∧
        ∃ l, R.BridgeChain x y l ∧ (∀ p ∈ l, p.1 ≠ p.2) ∧
          ∀ l₁ l₂ l₃ u v, l = l₁ ++ (u :: l₂) ++ (v :: l₃) →
            (¬ R.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ R.Back u.2 v.1)) ∨
    ∃ L M, IsGraphSeparation G L M ∧ A ⊆ V(L) ∧ B ⊆ V(M) ∧
      (V(L) ∩ V(M)).ncard ≤ n := by
  rcases bridge_augmentation_or_separation hP hdis hA hB with
    ⟨R, hrange, horder, hinj, x, hx, y, hy, hfx, hfy, z, hz, hzy⟩ | hsep
  · have separate {v : V} (hv : v ∈ A ∩ B) (hf : ∀ i j, R.vertex i j ≠ v) : False := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcommon hv)
      obtain ⟨j, hj⟩ := (hrange i).symm ▸ hi
      exact hf i j hj
    have hxB : x ∉ B := fun h => separate ⟨hx, h⟩ hfx
    have hyA : y ∉ A := fun h => separate ⟨h, hy⟩ hfy
    obtain ⟨l, hl, hshort⟩ := exists_chain_without_shortcuts hz hzy
    exact Or.inl ⟨R, hrange, horder, hinj, x, ⟨hx, hxB⟩, y, ⟨hy, hyA⟩,
      hfx, hfy, l, hl, fun p hp => ne_ends_of_chain_without_shortcuts hl
        (fun e => hxB (e.symm ▸ hy)) hfx hfy hinj
        (fun l₁ l₂ l₃ u v he => (hshort l₁ l₂ l₃ u v he).2) hp, hshort⟩
  · exact Or.inr hsep

end Paper2.ExtKNTW18Leaps
