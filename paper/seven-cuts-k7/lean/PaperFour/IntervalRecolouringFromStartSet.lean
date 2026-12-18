import PaperFour.IntervalMandatoryTwoPaths
import PaperFour.IntervalProtectedContactBound
import PaperFour.IntervalProtectedPaletteAssembly

namespace PaperFour.IntervalRecolouringFromStartSet
open C21 C21.Graph Finset
open scoped Classical
theorem interval_recolouring_from_start_set : ∀ (G : Graph) (D Q Q₀ Z : Finset (Fin G.n)) (q : Fin G.n) (S C : Fin 3 → Finset (Fin G.n)) (u : Fin 3 → Fin G.n) (f : Fin G.n → Fin 6) (a b c : Fin 6), let J : Finset (Fin 6) := {a,b,c}; let H := D \ (Q ∪ (univ : Finset (Fin 3)).biUnion S); let F := H.filter (fun v => ¬ ∃ s ∈ Z, Within G.graph (fun w => w ∈ H.erase v) s q); [a,b,c].Nodup → Q ∪ Q₀ ⊆ D → (∀ x ∈ Q, f x ∉ J) → (∀ x ∈ Q₀, f x ≠ b ∧ f x ≠ c) → (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y) → (∀ i, u i ∈ S i ∧ f (u i) = c ∧ S i ⊆ C i ∧ C i ⊆ D \ Q₀ ∧ S i ⊆ D \ Q ∧ (∀ x ∈ S i, Within G.graph (fun w => w ∈ S i) (u i) x ∧ (f x ∈ J → f x = c)) ∧ ∀ x ∈ C i, ∀ y ∈ D \ Q₀, G.graph.Adj x y → y ∈ C i) → (∀ i j, i ≠ j → Disjoint (C i) (C j)) → Z ⊆ H → q ∈ H → (∃ s ∈ Z, Within G.graph (fun w => w ∈ H) s q) → (∀ (s : Fin G.n), s ∈ Z → ∀ l : G.graph.Walk s q, l.IsPath → l.support.toFinset ⊆ H → ∀ i j : Fin 3, i ≠ j → ¬ Within G.graph (fun w => w ∈ D \ (Q ∪ l.support.toFinset)) (u i) (u j)) → (∀ v ∈ F, f v ∉ J) → ∀ ξ : Fin 3 → Fin 6, Function.Injective ξ → (∀ i, ξ i ∈ J) → ∃ d : Fin G.n → Fin 6, (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → d x ≠ d y) ∧ (∀ x ∈ D, ∀ h : Fin 6, h ∉ J → (d x = h ↔ f x = h)) ∧ ∀ i, d (u i) = ξ i := by
  classical
  intro G D Q Q₀ Z q S C u f a b c J H F
  intro hnodup hD hQ hQ₀ hproper hS hdisj hZH hq hreach hsep hF ξ hξ hξJ
  obtain ⟨s, hs, t, ht, l, r, hl, hr, hlH, hrH, hlr⟩ :=
    PaperFour.IntervalMandatoryTwoPaths.interval_mandatory_two_paths G H Z q hZH hq hreach
  have hFmem : ∀ v ∈ F, v ∈ H ∧
      ¬ ∃ z ∈ Z, Within G.graph (fun w => w ∈ H.erase v) z q := by
    intro v hv
    exact Finset.mem_filter.mp hv
  have hmandatory : ∀ v ∈ F,
      (¬ Within G.graph (fun w => w ∈ H.erase v) s q) ∧
      (¬ Within G.graph (fun w => w ∈ H.erase v) t q) := by
    intro v hv
    exact ⟨fun p => (hFmem v hv).2 ⟨s, hs, p⟩,
      fun p => (hFmem v hv).2 ⟨t, ht, p⟩⟩
  have hpathSep : ∀ P ∈ [l.support.toFinset, r.support.toFinset], ∀ i j : Fin 3,
      i ≠ j → ¬ Within G.graph (fun w => w ∈ D \ (Q ∪ P)) (u i) (u j) := by
    intro P hP
    have hcases : P = l.support.toFinset ∨ P = r.support.toFinset := by
      simpa using hP
    rcases hcases with he | he
    · rw [he]
      exact hsep s hs l hl hlH
    · rw [he]
      exact hsep t ht r hr hrH
  have hSwithin : ∀ i, u i ∈ S i ∧ S i ⊆ D \ Q ∧
      ∀ x ∈ S i, Within G.graph (fun w => w ∈ S i) (u i) x := by
    intro i
    obtain ⟨hui, _, _, _, hSD, hinternal, _⟩ := hS i
    exact ⟨hui, hSD, fun x hx => (hinternal x hx).1⟩
  let R := D \ (Q ∪ F ∪ (univ : Finset (Fin 3)).biUnion S)
  let K : Fin G.n → Finset (Fin G.n) :=
    fun x => R.filter (fun y => Within G.graph (fun w => w ∈ R) x y)
  have hR : R = H \ F := by
    ext w
    simp only [R, H, Finset.mem_sdiff, Finset.mem_union, not_or]
    exact ⟨fun ⟨hwD, ⟨hwQ, hwF⟩, hwS⟩ => ⟨⟨hwD, hwQ, hwS⟩, hwF⟩,
      fun ⟨⟨hwD, hwQ, hwS⟩, hwF⟩ => ⟨hwD, ⟨hwQ, hwF⟩, hwS⟩⟩
  have hlift (x y : Fin G.n) (p : Within G.graph (fun w => w ∈ R) x y) :
      Within G.graph (fun w => w ∈ K x) x y := by
    induction p with
    | refl hx =>
        exact .refl (Finset.mem_filter.mpr ⟨hx, .refl hx⟩)
    | step p e hz ih =>
        exact .step ih e (Finset.mem_filter.mpr ⟨hz, .step p e hz⟩)
  have hcontact : ∀ x ∈ R, ((univ : Finset (Fin 3)).filter
      (fun i => ∃ y ∈ S i, ∃ z ∈ K x, G.graph.Adj y z)).card ≤ 2 := by
    intro x hx
    refine PaperFour.IntervalProtectedContactBound.interval_protected_contact_bound
      G D Q F S u s t q l r hSwithin hl hr hlH hrH hlr hmandatory hpathSep (K x)
      ?_ ?_ ?_
    · intro y hy
      rw [← hR]
      exact (Finset.mem_filter.mp hy).1
    · intro y hy z hz
      exact (hlift x y (Finset.mem_filter.mp hy).2).reverse.trans
        (hlift x z (Finset.mem_filter.mp hz).2)
    · intro y hy z hz hyz
      have hzR : z ∈ R := by
        rw [hR]
        exact hz
      exact Finset.mem_filter.mpr ⟨hzR, .step (Finset.mem_filter.mp hy).2 hyz hzR⟩
  have hDF : Q ∪ Q₀ ∪ F ⊆ D := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvQQ₀ | hvF
    · exact hD hvQQ₀
    · have hvH := (hFmem v hvF).1
      change v ∈ D \ (Q ∪ (univ : Finset (Fin 3)).biUnion S) at hvH
      exact (Finset.mem_sdiff.mp hvH).1
  have hQF : ∀ x ∈ Q ∪ F, f x ∉ J := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxQ | hxF
    · exact hQ x hxQ
    · exact hF x hxF
  have hpalette : ∀ i, S i ⊆ C i ∧ C i ⊆ D \ Q₀ ∧
      (∀ x ∈ S i, x ∉ Q ∪ F ∧ (f x ∈ J → f x = c)) ∧
      ∀ x ∈ C i, ∀ y ∈ D \ Q₀, G.graph.Adj x y → y ∈ C i := by
    intro i
    obtain ⟨_, _, hSC, hCD, hSD, hinternal, hclosed⟩ := hS i
    refine ⟨hSC, hCD, ?_, hclosed⟩
    intro x hx
    refine ⟨?_, (hinternal x hx).2⟩
    intro hxQF
    rcases Finset.mem_union.mp hxQF with hxQ | hxF
    · exact (Finset.mem_sdiff.mp (hSD hx)).2 hxQ
    · have hxH := (hFmem x hxF).1
      change x ∈ D \ (Q ∪ (univ : Finset (Fin 3)).biUnion S) at hxH
      have hxS : x ∈ (univ : Finset (Fin 3)).biUnion S :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
      exact (Finset.mem_sdiff.mp hxH).2 (Finset.mem_union.mpr (Or.inr hxS))
  obtain ⟨d, hdproper, hdoutside, hdprotected⟩ :=
    PaperFour.IntervalProtectedPaletteAssembly.interval_protected_palette_assembly
      G D Q Q₀ F S C f a b c ξ hnodup hDF hQF hQ₀ hproper hpalette hdisj hξ hξJ hcontact
  exact ⟨d, hdproper, hdoutside, fun i => hdprotected i (u i) (hS i).1 (hS i).2.1⟩

end PaperFour.IntervalRecolouringFromStartSet

#print axioms PaperFour.IntervalRecolouringFromStartSet.interval_recolouring_from_start_set
