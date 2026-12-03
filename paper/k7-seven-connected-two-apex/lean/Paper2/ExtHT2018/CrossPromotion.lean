module

public import Paper2.ExtHT2018.Jump
public import Paper2.ExtHT2018.SegmentCuts

/-! Allocate matched cross feet to disjoint subdivision bags by cutting
an edge of each segment. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V I : Type} {F : SimpleGraph U} {G : SimpleGraph V}

private theorem ordered_pair_eq [LinearOrder U] {a b c d : U}
    (hab : a < b) (hcd : c < d) (h : ({a,b} : Set U) = {c,d}) : a = c ∧ b = d := by
  have ha : a ∈ ({c,d} : Set U) := h ▸ (show a ∈ ({a,b} : Set U) from Or.inl rfl)
  have hb : b ∈ ({c,d} : Set U) := h ▸ (show b ∈ ({a,b} : Set U) from Or.inr rfl)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hab.ne (ha.trans hb.symm)).elim
  · exact ⟨ha,hb⟩
  · have hba : b < a := by rw [hb,ha]; exact hcd
    exact (lt_asymm hab hba).elim
  · exact (hab.ne (ha.trans hb.symm)).elim

private noncomputable def position (M : Subdivision F G) {a b : U} (e : F.Adj a b) (x : V) : ℕ := by
  classical
  exact (M.path e).support.idxOf x

private theorem position_spec (M : Subdivision F G) {a b : U} (e : F.Adj a b) {x : V}
    (hx : x ∈ (M.path e).support) :
    position M e x ≤ (M.path e).length ∧ (M.path e).getVert (position M e x) = x := by
  classical
  have h := List.idxOf_lt_length_of_mem hx
  refine ⟨Nat.le_of_lt_succ (by simpa only [position,Walk.length_support] using h),?_⟩
  exact ((M.path e).support_getElem_eq_getVert h).symm.trans (List.getElem_idxOf h)

private theorem carrier_on_path (M : Subdivision F G) {x : V} {A : Set U} {a b : U}
    (e : F.Adj a b) (h : M.Carrier x A) (he : A = {a,b}) :
    x ∈ (M.path e).support ∧ x ≠ M.branch a ∧ x ≠ M.branch b := by
  cases h with
  | branch u hu =>
    have ha : a ∈ ({u} : Set U) := he.symm ▸ (show a ∈ ({a,b} : Set U) from Or.inl rfl)
    have hb : b ∈ ({u} : Set U) := he.symm ▸ (show b ∈ ({a,b} : Set U) from Or.inr rfl)
    exact (e.ne (ha.trans hb.symm)).elim
  | @segment u v huv hx hu hv =>
    have ha : u ∈ ({a,b} : Set U) := he ▸ (show u ∈ ({u,v} : Set U) from Or.inl rfl)
    have hb : v ∈ ({a,b} : Set U) := he ▸ (show v ∈ ({u,v} : Set U) from Or.inr rfl)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (huv.ne rfl).elim
    · exact ⟨hx,hu,hv⟩
    · exact ⟨by simpa only [M.reverse e,Walk.support_reverse,List.mem_reverse] using hx,hv,hu⟩
    · exact (huv.ne rfl).elim

private theorem other_owner {a b x y z : U} (hx : x ∈ ({a,b} : Set U))
    (hy : y ∈ ({a,b} : Set U)) (hz : z ∈ ({a,b} : Set U)) (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  rcases hx with rfl | rfl
  · exact (hy.resolve_left (Ne.symm hxy)).trans (hz.resolve_left (Ne.symm hxz)).symm
  · exact (hy.resolve_right (Ne.symm hxy)).trans (hz.resolve_right (Ne.symm hxz)).symm

private theorem order_matching [LinearOrder U] (M : Subdivision F G)
    (f : I ↪ V) (A : I → Set U) (g : I ↪ U) (hg : ∀ i, g i ∈ A i) :
    ∃ g' : I ↪ U, (∀ i, g' i ∈ A i) ∧
      ∀ ⦃a b : U⦄ (e : F.Adj a b), a < b → ∀ ⦃i j : I⦄,
        A i = {a,b} → A j = {a,b} → g' i = a → g' j = b →
        position M e (f i) ≤ position M e (f j) := by
  classical
  let bad (i j : I) : Prop := i ≠ j ∧ ∃ a b : U, ∃ e : F.Adj a b, a < b ∧
    A i = {a,b} ∧ A j = {a,b} ∧
    ((g i = a ∧ g j = b ∧ position M e (f j) < position M e (f i)) ∨
     (g j = a ∧ g i = b ∧ position M e (f i) < position M e (f j)))
  have bSym {i j} (h : bad i j) : bad j i := by
    obtain ⟨hne,a,b,e,hab,hi,hj,h⟩ := h
    exact ⟨hne.symm,a,b,e,hab,hj,hi,h.elim Or.inr Or.inl⟩
  have bCarrier {i j} (h : bad i j) : A i = A j := by
    obtain ⟨_,a,b,_,_,hi,hj,_⟩ := h
    exact hi.trans hj.symm
  have partner {i j k} {a b : U} (hab : A i = {a,b})
      (hij : A i = A j) (hik : A i = A k) (hj : i ≠ j) (hk : i ≠ k) : j = k :=
    g.injective (other_owner (hab ▸ hg i) ((hij.symm.trans hab) ▸ hg j)
      ((hik.symm.trans hab) ▸ hg k) (g.injective.ne hj) (g.injective.ne hk))
  have bUnique {i j k} (h : bad i j) (h' : bad i k) : j = k := by
    have hc := bCarrier h
    have hn := h.1
    obtain ⟨_,a,b,_,_,hi,_,_⟩ := h
    exact partner hi hc (bCarrier h') hn h'.1
  let s (i : I) : I := if h : ∃ j, bad i j then h.choose else i
  have bs {i} (h : s i ≠ i) : bad i (s i) := by
    by_cases he : ∃ j, bad i j
    · simpa only [s,dite_eq_left he] using he.choose_spec
    · exact (h (by simp only [s,dite_eq_right he])).elim
  have sb {i j} (h : bad i j) : s i = j := by
    have hex : ∃ k, bad i k := ⟨j,h⟩
    change (if h : ∃ k, bad i k then h.choose else i) = j
    rw [dite_eq_left hex]
    exact bUnique hex.choose_spec h
  have inv : Function.Involutive s := by
    intro i
    by_cases h : s i = i
    · exact (congrArg s h).trans h
    · exact sb (bSym (bs h))
  have Aeq (i : I) : A i = A (s i) := by
    by_cases h : s i = i
    · rw [h]
    · exact bCarrier (bs h)
  refine ⟨⟨g ∘ s,g.injective.comp inv.injective⟩,fun i => (Aeq i).symm ▸ hg (s i),?_⟩
  intro a b e hab i j hi hj hia hjb
  change g (s i) = a at hia
  change g (s j) = b at hjb
  have hne : i ≠ j := fun he => hab.ne (hia.symm.trans (he.symm ▸ hjb))
  by_contra! horder
  by_cases hsi : s i = i
  · have hsj : s j = j := by
      by_contra hn
      have h := partner hj (hj.trans hi.symm) (Aeq j) hne.symm (Ne.symm hn)
      exact hne ((hsi.symm.trans (congrArg s h)).trans (inv j))
    have hbad : bad i j := ⟨hne,a,b,e,hab,hi,hj,Or.inl ⟨hsi ▸ hia,hsj ▸ hjb,horder⟩⟩
    exact hne (hsi.symm.trans (sb hbad))
  · have eij : s i = j := partner hi (Aeq i) (hi.trans hj.symm) (Ne.symm hsi) hne
    have eji : s j = i := (congrArg s eij).symm.trans (inv i)
    obtain ⟨_,c,d,e',hcd,hi',_,horig⟩ := bs hsi
    obtain ⟨rfl,rfl⟩ := ordered_pair_eq hab hcd (hi.symm.trans hi')
    have hja : g j = a := eij ▸ hia
    have hib : g i = b := eji ▸ hjb
    rcases horig with ⟨h,_,_⟩ | ⟨_,_,h⟩
    · exact hab.ne (h.symm.trans hib)
    · exact lt_asymm horder (by simpa only [eij] using h)

private noncomputable def cut_at (M : Subdivision F G) {a b : U} (e : F.Adj a b)
    (n : ℕ) (hn : n < (M.path e).length) : M.SegmentCut e := by
  let p := M.path e
  change n < p.length at hn
  let h := p.adj_getVert_succ hn
  refine ⟨p.getVert n,p.getVert (n+1),p.take n,h,p.drop (n+1),?_⟩
  have he : h.toWalk.append (p.drop (n+1)) = p.drop n := by
    apply Walk.ext_support
    have hk : n < p.support.length := by simp [Walk.length_support]; omega
    simp only [Adj.toWalk,Walk.cons_append,Walk.nil_append,Walk.support_cons,Walk.drop_support_eq_support_drop_min,
      min_eq_left hn.le,min_eq_left (by omega : n+1 ≤ p.length)]
    exact ((List.drop_eq_getElem_cons hk).trans (by rw [Walk.support_getElem_eq_getVert])).symm
  rw [← Walk.append_assoc,he,Walk.append_take_drop_eq]

/-- Matching feet to distinct segment ends can be realised by a single
cut on each segment, after exchanging reversed assignments on any segment
with two matched feet. -/
theorem exists_ordered_cuts_of_matching [LinearOrder U] (M : Subdivision F G)
    (f : I ↪ V) (A : I → Set U) (g : I ↪ U)
    (hA : ∀ i, M.Carrier (f i) (A i)) (hg : ∀ i, g i ∈ A i) :
    ∃ (g' : I ↪ U) (cut : ∀ ⦃a b : U⦄ (e : F.Adj a b), a < b → M.SegmentCut e),
      (∀ i, g' i ∈ A i) ∧
      ∀ ⦃a b : U⦄ (e : F.Adj a b) (hab : a < b) (i : I), A i = {a,b} →
        (g' i = a → f i ∈ (cut e hab).front.support) ∧
        (g' i = b → f i ∈ (cut e hab).back.support) := by
  classical
  obtain ⟨g',hg',hord⟩ := order_matching M f A g hg
  have pick {a b : U} (e : F.Adj a b) (hab : a < b) : ∃ n, n < (M.path e).length ∧
      (∀ i, A i = {a,b} → g' i = a → position M e (f i) ≤ n) ∧
      (∀ i, A i = {a,b} → g' i = b → n < position M e (f i)) := by
    have hpos (i : I) (he : A i = {a,b}) :
        0 < position M e (f i) ∧ position M e (f i) < (M.path e).length := by
      have hs := carrier_on_path M e (hA i) he
      have hp := position_spec M e hs.1
      exact ⟨Nat.pos_of_ne_zero (fun h => hs.2.1 (hp.2.symm.trans (h ▸ Walk.getVert_zero _))),
        lt_of_le_of_ne hp.1 (fun h => hs.2.2 (hp.2.symm.trans (h ▸ Walk.getVert_length _)))⟩
    by_cases h : ∃ i, A i = {a,b} ∧ g' i = a
    · obtain ⟨i,hi,hia⟩ := h
      refine ⟨position M e (f i),(hpos i hi).2,fun j _ hja => ?_,fun j hj hjb => ?_⟩
      · rw [g'.injective (hja.trans hia.symm)]
      have hne : i ≠ j := fun h => hab.ne (hia.symm.trans (h.symm ▸ hjb))
      exact lt_of_le_of_ne (hord e hab hi hj hia hjb) (fun h => hne (f.injective
        ((position_spec M e (carrier_on_path M e (hA i) hi).1).2.symm.trans
        (h.symm ▸ (position_spec M e (carrier_on_path M e (hA j) hj).1).2))))
    · refine ⟨0,?_,fun i hi hia => (h ⟨i,hi,hia⟩).elim,fun i hi _ => (hpos i hi).1⟩
      exact Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (M.branch.injective.ne e.ne))
  choose n hn hleft hright using fun a b e hab => pick (a := a) (b := b) e hab
  refine ⟨g',fun {a b} e hab => cut_at M e (n a b e hab) (hn a b e hab),hg',?_⟩
  intro a b e hab i hi
  have hmem := (carrier_on_path M e (hA i) hi).1
  have hs := position_spec M e hmem
  constructor
  · intro hia
    change f i ∈ ((M.path e).take (n a b e hab)).support
    have hget := ((M.path e).take (n a b e hab)).getVert_mem_support (position M e (f i))
    simpa only [Walk.take_getVert,min_eq_right (hleft a b e hab i hi hia),hs.2] using hget
  · intro hib
    change f i ∈ ((M.path e).drop (n a b e hab+1)).support
    have hle : n a b e hab + 1 ≤ position M e (f i) := hright a b e hab i hi hib
    have hget := ((M.path e).drop (n a b e hab+1)).getVert_mem_support
      (position M e (f i) - (n a b e hab+1))
    simpa only [Walk.drop_getVert,Nat.add_sub_of_le hle,hs.2] using hget

end Paper2.Surfaces.HegdeThomas.Subdivision
