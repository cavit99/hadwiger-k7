module

public import Paper2.PathBlockMarks

/-! The drawn extreme rails are arcs with explicit interval coordinates. -/

@[expose] public section

namespace Paper2

open Set Topology SimpleGraph GraphMinor

private theorem join_lines {A B : Set ℂ} {u v w : ℂ}
    (hA : Surface.IsLineWithEnds A u v) (hB : Surface.IsLineWithEnds B v w)
    (hAB : A ∩ B ⊆ {v}) : Surface.IsLineWithEnds (A ∪ B) u w := by
  obtain ⟨a, ha₀, ha₁⟩ := hA
  obtain ⟨b, hb₀, hb₁⟩ := hB
  let α : Path u v := ⟨⟨fun t => (a t).val, continuous_subtype_val.comp a.continuous⟩, ha₀, ha₁⟩
  let β : Path v w := ⟨⟨fun t => (b t).val, continuous_subtype_val.comp b.continuous⟩, hb₀, hb₁⟩
  let γ := α.trans β
  have hg : range γ = A ∪ B := by
    rw [Path.trans_range]
    have range_a : range α = A := by
      ext x
      exact ⟨fun ⟨t, h⟩ => h ▸ (a t).property, fun hx => ⟨a.symm ⟨x, hx⟩,
        congrArg Subtype.val (a.apply_symm_apply ⟨x, hx⟩)⟩⟩
    have range_b : range β = B := by
      ext x
      exact ⟨fun ⟨t, h⟩ => h ▸ (b t).property, fun hx => ⟨b.symm ⟨x, hx⟩,
        congrArg Subtype.val (b.apply_symm_apply ⟨x, hx⟩)⟩⟩
    rw [range_a, range_b]
  have hinj : Function.Injective γ := by
    have same (s t : unitInterval) (h : γ s = γ t) (hs : (s : ℝ) ≤ 1 / 2) : s = t := by
      change (α.trans β) s = (α.trans β) t at h
      rw [Path.trans_apply, Path.trans_apply, dite_eq_left hs] at h
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [dite_eq_left ht] at h
        have h' := a.injective (Subtype.ext h)
        have eq := congrArg (fun x : unitInterval => x.val) h'
        apply Subtype.ext
        linarith
      · rw [dite_eq_right ht] at h
        let a₀ : unitInterval := ⟨2 * (s : ℝ), by constructor <;> linarith [s.property.1]⟩
        let b₀ : unitInterval := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.property.2]⟩
        change (a a₀).val = (b b₀).val at h
        have hv : (a a₀).val = v := hAB ⟨(a a₀).property, h.symm ▸ (b b₀).property⟩
        have e := b.injective (Subtype.ext (h.symm.trans (hv.trans hb₀.symm)))
        have eq := congrArg (fun x : unitInterval => x.val) e
        change 2 * (t : ℝ) - 1 = 0 at eq
        exact (ht (by linarith)).elim
    intro s t he
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · exact same s t he hs
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · exact (same t s he.symm ht).symm
    change (α.trans β) s = (α.trans β) t at he
    rw [Path.trans_apply, Path.trans_apply, dite_eq_right hs, dite_eq_right ht] at he
    have h' := b.injective (Subtype.ext he)
    have eq := congrArg (fun x : unitInterval => x.val) h'
    apply Subtype.ext
    linarith
  let H := (γ.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hg)
  exact ⟨H, γ.source, γ.target⟩

variable {V : Type} {G : SimpleGraph V} {X : Set V}

namespace DrawnPath

def lines (E : HP25.PlaneEmbedding G X) {x y : V} (p : G.Walk x y) (m : ℕ) : Set ℂ :=
  ⋃ i : Fin m, E.line (p.getVert i.val) (p.getVert (i.val + 1))

private theorem lines_succ (E : HP25.PlaneEmbedding G X) {x y : V} (p : G.Walk x y) (m : ℕ) :
    lines E p (m + 1) = lines E p m ∪ E.line (p.getVert m) (p.getVert (m + 1)) := by
  ext a
  simp only [lines, mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    rcases (Nat.lt_succ_iff.mp i.isLt).eq_or_lt with h | h
    · exact Or.inr (by simpa only [h] using hi)
    · exact Or.inl ⟨⟨i, h⟩, hi⟩
  · rintro (⟨i, hi⟩ | hi)
    · exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last m, hi⟩

private theorem end_mem {A : Set ℂ} {u v : ℂ} (h : Surface.IsLineWithEnds A u v) : v ∈ A := by
  obtain ⟨f, _, e⟩ := h
  exact e ▸ (f 1).property

private theorem start_mem {A : Set ℂ} {u v : ℂ} (h : Surface.IsLineWithEnds A u v) : u ∈ A := by
  obtain ⟨f, e, _⟩ := h
  exact e ▸ (f 0).property

theorem isLine_lines (E : HP25.PlaneEmbedding G X) {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (hX : walkVertices p ⊆ X) {m : ℕ} (hm : 0 < m) (hlen : m ≤ p.length) :
    Surface.IsLineWithEnds (lines E p m) (E.pt x) (E.pt (p.getVert m)) := by
  have atVert (i : ℕ) : p.getVert i ∈ X := hX (p.getVert_mem_support i)
  have edge (i : ℕ) (hi : i < p.length) :
      Surface.IsLineWithEnds (E.line (p.getVert i) (p.getVert (i + 1)))
        (E.pt (p.getVert i)) (E.pt (p.getVert (i + 1))) :=
    E.isLine _ (atVert i) _ (atVert (i + 1)) (p.adj_getVert_succ hi)
  induction m with
  | zero => omega
  | succ m ih =>
    rw [lines_succ]
    have he := edge m (by omega)
    by_cases hm₀ : m = 0
    · subst m
      simpa [lines] using he
    refine join_lines (ih (by omega) (by omega)) he ?_
    rintro a ⟨ha, hb⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp ha
    have hi₁ : i.val + 1 ≤ m := i.isLt
    have ha' := p.adj_getVert_succ (show i.val < p.length by omega)
    have hb' := p.adj_getVert_succ (show m < p.length by omega)
    have distinct : p.getVert (m + 1) ≠ p.getVert i.val ∧
        p.getVert (m + 1) ≠ p.getVert (i.val + 1) := by
      constructor <;> intro h
      · have he := hp.getVert_injOn hlen (show i.val ≤ p.length by omega) h
        omega
      · have he := hp.getVert_injOn hlen (show i.val + 1 ≤ p.length by omega) h
        omega
    have hne : s(p.getVert i.val, p.getVert (i.val + 1)) ≠ s(p.getVert m, p.getVert (m + 1)) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
      · exact distinct.2 h.symm
      · exact distinct.1 h.symm
    obtain ⟨v, ⟨hv, hw⟩, rfl⟩ := E.inter _ (atVert _) _ (atVert _) _ (atVert _) _ (atVert _)
      ha' hb' hne ⟨hi, hb⟩
    rcases hw with rfl | ht
    · rfl
    · obtain rfl := mem_singleton_iff.mp ht
      rcases hv with h | h
      · exact (distinct.1 h).elim
      · exact (distinct.2 (mem_singleton_iff.mp h)).elim

theorem pt_mem_lines (E : HP25.PlaneEmbedding G X) {x y : V} (p : G.Walk x y)
    (hlen : 0 < p.length) (hX : walkVertices p ⊆ X) {v : V} (hv : v ∈ p.support) :
    E.pt v ∈ lines E p p.length := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have edge (i : ℕ) (hi : i < p.length) :
      Surface.IsLineWithEnds (E.line (p.getVert i) (p.getVert (i + 1)))
        (E.pt (p.getVert i)) (E.pt (p.getVert (i + 1))) :=
    E.isLine _ (hX (p.getVert_mem_support _)) _ (hX (p.getVert_mem_support _))
      (p.adj_getVert_succ hi)
  rcases hi.eq_or_lt with he | h
  · let j := p.length - 1
    have hj : j < p.length := by dsimp [j]; omega
    have hji : j + 1 = i := by dsimp [j]; omega
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hji ▸ end_mem (edge _ hj)⟩
  · exact mem_iUnion.mpr ⟨⟨i, h⟩, start_mem (edge _ h)⟩

theorem vertex_on_lines (E : HP25.PlaneEmbedding G X) {x y : V} (p : G.Walk x y)
    (hX : walkVertices p ⊆ X) {v : V} (hv : v ∈ X) (h : E.pt v ∈ lines E p p.length) :
    v ∈ p.support := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  rcases E.avoid _ (hX (p.getVert_mem_support _)) _ (hX (p.getVert_mem_support _))
    (p.adj_getVert_succ i.isLt) v hv hi with rfl | rfl
  all_goals exact p.getVert_mem_support _

theorem lines_disjoint (E : HP25.PlaneEmbedding G X) {x y u v : V}
    (p : G.Walk x y) (q : G.Walk u v) (hp : walkVertices p ⊆ X) (hq : walkVertices q ⊆ X)
    (hdisj : Disjoint (walkVertices p) (walkVertices q)) :
    Disjoint (lines E p p.length) (lines E q q.length) := by
  apply Set.disjoint_left.mpr
  rintro z h₁ h₂
  obtain ⟨i, h₁⟩ := mem_iUnion.mp h₁
  obtain ⟨j, h₂⟩ := mem_iUnion.mp h₂
  have hne : s(p.getVert i.val, p.getVert (i.val + 1)) ≠ s(q.getVert j.val, q.getVert (j.val + 1)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
    all_goals exact Set.disjoint_left.mp hdisj (p.getVert_mem_support _) (h.symm ▸ q.getVert_mem_support _)
  have Hadj₁ := p.adj_getVert_succ i.isLt
  have Hadj₂ := q.adj_getVert_succ j.isLt
  obtain ⟨a, ⟨ha, hb⟩, _⟩ := E.inter _ (hp (p.getVert_mem_support _)) _ (hp (p.getVert_mem_support _))
    _ (hq (q.getVert_mem_support _)) _ (hq (q.getVert_mem_support _)) Hadj₁ Hadj₂ hne ⟨h₁, h₂⟩
  have inPath {x y : V} (p : G.Walk x y) {j : ℕ} (h : a ∈ ({p.getVert j, p.getVert (j + 1)} : Set V)) :
      a ∈ walkVertices p := by
    rcases h with rfl | h
    · exact p.getVert_mem_support _
    · exact (mem_singleton_iff.mp h).symm ▸ p.getVert_mem_support _
  exact Set.disjoint_left.mp hdisj (inPath p ha) (inPath q hb)

end DrawnPath

end Paper2
