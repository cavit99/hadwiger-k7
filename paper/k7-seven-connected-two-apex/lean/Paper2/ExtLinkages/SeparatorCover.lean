module

public import Paper2.Basic

/-! Bounded deletion sets for small separations with a prescribed source
and sink. The successor argument is the vertex-separation version of
Robertson–Seymour, Graph Minors XXIII (7.2), used in Liu's Lemma 3.1
(arXiv:1505.00867). -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set SimpleGraph

/-- A vertex separation oriented from the specified source to the sink. -/
structure TerminalSeparation {V : Type} (G : SimpleGraph V) (X Y : Set V) where
  left : Set V
  right : Set V
  covers : left ∪ right = univ
  noEdge : ∀ ⦃u v⦄, u ∈ left \ right → v ∈ right \ left → ¬ G.Adj u v
  source : X ⊆ left
  sink : Y ⊆ right

namespace TerminalSeparation

variable {V : Type} [Finite V] {G : SimpleGraph V} {X Y : Set V}

local notation "Sep" => TerminalSeparation G X Y

def boundary (s : Sep) : Set V := s.left ∩ s.right

noncomputable def rank (s : Sep) : ℕ := s.boundary.ncard

def Before (s t : Sep) : Prop := s.left ⊆ t.left ∧ t.right ⊆ s.right

omit [Finite V] in
private theorem ext' {s t : Sep} (hl : s.left = t.left) (hr : s.right = t.right) : s = t := by
  cases s
  cases t
  cases hl
  cases hr
  rfl

omit [Finite V] in
private theorem extends_refl (s : Sep) : s.Before s := ⟨Subset.rfl, Subset.rfl⟩

omit [Finite V] in
private theorem extends_trans {s t u : Sep} (h : s.Before t) (h' : t.Before u) :
    s.Before u := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

private def meet (s t : Sep) : Sep where
  left := s.left ∩ t.left
  right := s.right ∪ t.right
  covers := by
    ext x
    have hs : x ∈ s.left ∪ s.right := s.covers ▸ mem_univ x
    have ht : x ∈ t.left ∪ t.right := t.covers ▸ mem_univ x
    simp only [mem_union, mem_inter_iff, mem_univ, iff_true] at hs ht ⊢
    tauto
  noEdge := by
    intro u v hu hv
    rcases hv.1 with hv' | hv'
    · by_cases hs : v ∈ s.left
      · have ht : v ∉ t.left := fun he => hv.2 ⟨hs, he⟩
        have hvt : v ∈ t.right := by
          have : v ∈ t.left ∪ t.right := t.covers ▸ mem_univ v
          exact this.resolve_left ht
        exact t.noEdge ⟨hu.1.2, fun h => hu.2 (Or.inr h)⟩ ⟨hvt, ht⟩
      · exact s.noEdge ⟨hu.1.1, fun h => hu.2 (Or.inl h)⟩ ⟨hv', hs⟩
    · by_cases ht : v ∈ t.left
      · have hs : v ∉ s.left := fun he => hv.2 ⟨he, ht⟩
        have hvs : v ∈ s.right := by
          have : v ∈ s.left ∪ s.right := s.covers ▸ mem_univ v
          exact this.resolve_left hs
        exact s.noEdge ⟨hu.1.1, fun h => hu.2 (Or.inl h)⟩ ⟨hvs, hs⟩
      · exact t.noEdge ⟨hu.1.2, fun h => hu.2 (Or.inr h)⟩ ⟨hv', ht⟩
  source := fun _ hv => ⟨s.source hv, t.source hv⟩
  sink := fun _ hv => Or.inl (s.sink hv)

private def flip (s : Sep) : TerminalSeparation G Y X where
  left := s.right
  right := s.left
  covers := (union_comm _ _).trans s.covers
  noEdge := by
    intro u v hu hv h
    exact s.noEdge hv hu h.symm
  source := s.sink
  sink := s.source

private def join (s t : Sep) : Sep := (s.flip.meet t.flip).flip

omit [Finite V] in
private theorem extends_join_left (s t : Sep) : s.Before (s.join t) :=
  ⟨subset_union_left, inter_subset_left⟩

omit [Finite V] in
private theorem extends_join_right (s t : Sep) : t.Before (s.join t) :=
  ⟨subset_union_right, inter_subset_right⟩

omit [Finite V] in
private theorem extends_meet {s t u : Sep} (ht : s.Before t) (hu : s.Before u) :
    s.Before (t.meet u) := ⟨fun _ hx => ⟨ht.1 hx, hu.1 hx⟩, union_subset ht.2 hu.2⟩

private theorem rank_add_card (s : Sep) :
    s.rank + Nat.card V = s.left.ncard + s.right.ncard := by
  classical
  have h := ncard_union_add_ncard_inter (s := s.left) (t := s.right)
  rw [s.covers, ncard_univ] at h
  exact (Nat.add_comm _ _).trans h

private theorem rank_corners (s t : Sep) : (s.meet t).rank + (s.join t).rank = s.rank + t.rank := by
  have h₁ := rank_add_card (s.meet t)
  have h₂ := rank_add_card (s.join t)
  change (s.meet t).rank + Nat.card V = (s.left ∩ t.left).ncard + (s.right ∪ t.right).ncard at h₁
  change (s.join t).rank + Nat.card V = (s.left ∪ t.left).ncard + (s.right ∩ t.right).ncard at h₂
  have h₃ := ncard_union_add_ncard_inter (s := s.left) (t := t.left)
  have h₄ := ncard_union_add_ncard_inter (s := s.right) (t := t.right)
  have h₅ := rank_add_card s
  have h₆ := rank_add_card t
  omega

private theorem sep_finite : Finite Sep :=
  Finite.of_injective (fun s : Sep => (s.left, s.right))
    (fun _ _ h => ext' (congrArg Prod.fst h) (congrArg Prod.snd h))

private theorem optimal (P : Sep → Prop) (hP : ∃ s, P s) :
    ∃ s, P s ∧ (∀ t, P t → s.rank ≤ t.rank) ∧
      ∀ t, P t → s.Before t → t.rank = s.rank → t = s := by
  classical
  let _ : Finite Sep := sep_finite
  let p (k : ℕ) := ∃ s, P s ∧ s.rank = k
  have hex : ∃ k, p k := by
    obtain ⟨s, hs⟩ := hP
    exact ⟨s.rank, s, hs, rfl⟩
  obtain ⟨s₀, hs₀, hcard⟩ := Nat.find_spec hex
  let candidates := (Set.toFinite {s : Sep | P s ∧ s.rank = s₀.rank}).toFinset
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image candidates
    (fun t => t.left.ncard + (t.rightᶜ).ncard) ⟨s₀, by simp [candidates, hs₀]⟩
  have hs' : P s ∧ s.rank = s₀.rank := by simpa [candidates] using hs
  refine ⟨s, hs'.1, ?_, ?_⟩
  · intro t ht
    rw [hs'.2, hcard]
    exact Nat.find_min' hex ⟨t, ht, rfl⟩
  · intro t ht hst hcard'
    have htle : t.left.ncard + t.rightᶜ.ncard ≤ s.left.ncard + s.rightᶜ.ncard :=
      hmax _ (by simp [candidates, ht, hcard'.trans hs'.2])
    have hL := ncard_le_ncard hst.1
    have hR := ncard_le_ncard (compl_subset_compl.mpr hst.2)
    have hLeft : s.left = t.left := eq_of_subset_of_ncard_le hst.1 (by omega)
    have hRight : s.rightᶜ = t.rightᶜ :=
      eq_of_subset_of_ncard_le (compl_subset_compl.mpr hst.2) (by omega)
    exact ext' hLeft.symm (compl_injective hRight).symm

private def Rightmost (s : Sep) : Prop :=
  ∀ t, s.Before t → t.rank = s.rank → t = s

private theorem optimal_above (s : Sep) :
    ∃ t, s.Before t ∧ (∀ u, s.Before u → t.rank ≤ u.rank) ∧ t.Rightmost := by
  obtain ⟨t, ht, hmin, hmax⟩ := optimal s.Before ⟨s, extends_refl s⟩
  exact ⟨t, ht, hmin, fun u htu h => hmax u (extends_trans ht htu) htu h⟩

private theorem optimal_successor (s : Sep) (v : V)
    (hex : ∃ t, s.Before t ∧ v ∉ t.right) :
    ∃ t, (s.Before t ∧ v ∉ t.right) ∧
      (∀ u, s.Before u → v ∉ u.right → t.rank ≤ u.rank) ∧ t.Rightmost := by
  obtain ⟨t, ht, hmin, hmax⟩ := optimal (fun t => s.Before t ∧ v ∉ t.right) hex
  exact ⟨t, ht, fun u hu hvu => hmin u ⟨hu, hvu⟩, fun u htu h =>
    hmax u ⟨extends_trans ht.1 htu, fun hv => ht.2 (htu.2 hv)⟩ htu h⟩

private theorem successor_below {s t u : Sep} {v : V}
    (hst : s.Before t) (hsu : s.Before u)
    (hmin : ∀ q, s.Before q → v ∉ q.right → u.rank ≤ q.rank)
    (ht : t.Rightmost) (htmin : ∀ q, t.Before q → t.rank ≤ q.rank)
    (hvt : v ∉ t.right) (hvu : v ∉ u.right) : u.Before t := by
  have h₁ := hmin (t.meet u) (extends_meet hst hsu) (fun h => h.elim hvt hvu)
  have h₂ := htmin (t.join u) (extends_join_left t u)
  have h₃ := rank_corners t u
  have he := ht (t.join u) (extends_join_left t u) (by omega)
  exact he ▸ extends_join_right t u

private theorem cover_above (k a : ℕ) (hminimum : ∀ s : Sep, a ≤ s.rank) :
    ∀ (n : ℕ) (s : Sep), s.Rightmost → (∀ t : Sep, s.Before t → s.rank ≤ t.rank) →
      s.rank ≤ k → k - s.rank = n →
      ∃ C : Set V, s.boundary ⊆ C ∧ C.ncard ≤ (k + 1) ^ (n + 1) ∧
        ∀ t : Sep, s.Before t → t.rank ≤ k →
          ∃ u : Sep, t.Before u ∧ (u.boundary \ C).ncard ≤ t.rank - a := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hright hsMin hsk hn
    let I : Finset V := (s.boundary.toFinite.toFinset).filter (fun v =>
      ∃ u : Sep, s.Before u ∧ v ∉ u.right ∧ u.rank ≤ k)
    have child (v : I) : ∃ u : Sep, s.Before u ∧ v.val ∉ u.right ∧
        (∀ z : Sep, s.Before z → v.val ∉ z.right → u.rank ≤ z.rank) ∧
        u.Rightmost ∧ u.rank ≤ k ∧ s.rank < u.rank := by
      have hv := Finset.mem_filter.mp v.property
      obtain ⟨t, hst, hvt, htk⟩ := hv.2
      obtain ⟨u, ⟨hsu, hvu⟩, hmin, hmax⟩ := optimal_successor s v.val ⟨t, hst, hvt⟩
      have hlt : s.rank < u.rank := by
        by_contra! h
        have hvb : v.val ∈ s.boundary := by simpa using hv.1
        -- A successor cannot have smaller rank than a minimal rightmost root.
        have hrmin := hsMin u hsu
        have hsu' := hright u hsu (by omega)
        exact hvu (hsu'.symm ▸ hvb.2)
      exact ⟨u, hsu, hvu, hmin, hmax, (hmin t hst hvt).trans htk, hlt⟩
    choose u hsU hvU huMin huRight huCap huInc using child
    have recurse (v : I) :
        ∃ C : Set V, (u v).boundary ⊆ C ∧ C.ncard ≤ (k + 1) ^ (k - (u v).rank + 1) ∧
          ∀ t : Sep, (u v).Before t → t.rank ≤ k →
            ∃ z : Sep, t.Before z ∧ (z.boundary \ C).ncard ≤ t.rank - a := by
      have hdec : k - (u v).rank < n := by have := huInc v; have := huCap v; omega
      exact ih _ hdec _ (huRight v) (fun z h => huMin v z (extends_trans (hsU v) h)
        (fun hv => hvU v (h.2 hv))) (huCap v) rfl
    choose C _hC hCcard hCcover using recurse
    let F := Finset.univ.biUnion (fun v : I => (C v).toFinite.toFinset)
    let Z := s.boundary ∪ (F : Set V)
    have hZ (v : I) : C v ⊆ Z := by
      intro x hx
      exact Or.inr (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, by simpa using hx⟩)
    refine ⟨Z, subset_union_left, ?_, ?_⟩
    · have hI : I.card ≤ k := by
        have h := Finset.card_filter_le (s.boundary.toFinite.toFinset)
          (fun v => ∃ u : Sep, s.Before u ∧ v ∉ u.right ∧ u.rank ≤ k)
        simpa [I, ← ncard_eq_toFinset_card _ s.boundary.toFinite, rank] using
          h.trans (show s.boundary.toFinite.toFinset.card ≤ k by
            rw [← ncard_eq_toFinset_card]; exact hsk)
      have hF : F.card ≤ I.card * (k + 1) ^ n := calc
        F.card ≤ ∑ v : I, (C v).toFinite.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _v : I, (k + 1) ^ n := Finset.sum_le_sum (fun v _ => by
          rw [← ncard_eq_toFinset_card]
          refine (hCcard v).trans (Nat.pow_le_pow_right (by omega) ?_)
          have := huInc v
          have := huCap v
          omega)
        _ = I.card * (k + 1) ^ n := by simp
      have hcard := ncard_union_le s.boundary (F : Set V)
      rw [ncard_coe_finset] at hcard
      change Z.ncard ≤ (k + 1) ^ (n + 1)
      change Z.ncard ≤ s.rank + F.card at hcard
      cases n with
      | zero =>
        have hi : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v hv => by
          have := huInc ⟨v, hv⟩
          have := huCap ⟨v, hv⟩
          omega)
        have hF0 : F.card ≤ 0 := by simpa only [hi, Finset.card_empty, zero_mul] using hF
        rw [Nat.zero_add, pow_one]
        omega
      | succ q =>
        have hpow : k ≤ (k + 1) ^ (q + 1) := by
          exact (Nat.le_succ k).trans (by
            simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < k + 1 by omega)
              (show 1 ≤ q + 1 by omega))
        rw [pow_succ]
        have hprod := Nat.mul_le_mul_right ((k + 1) ^ (q + 1)) hI
        nlinarith
    · intro t hst htk
      obtain ⟨t', htt', htMin, htMax⟩ := optimal_above t
      have ht' : t'.rank ≤ t.rank := htMin t (extends_refl t)
      by_cases hcontain : s.boundary ⊆ t'.boundary
      · refine ⟨t', htt', ?_⟩
        have hdiff : t'.boundary \ Z ⊆ t'.boundary \ s.boundary :=
          sdiff_subset_sdiff Subset.rfl subset_union_left
        have h₁ := ncard_le_ncard hdiff
        rw [ncard_sdiff' hcontain] at h₁
        have h₂ := hminimum s
        change (t'.boundary \ Z).ncard ≤ t'.rank - s.rank at h₁
        omega
      · obtain ⟨v, hvs, hvn⟩ := not_subset.mp hcontain
        have hst' := extends_trans hst htt'
        have hvt : v ∉ t'.right := fun hv => hvn ⟨hst'.1 hvs.1, hv⟩
        have hvI : v ∈ I := Finset.mem_filter.mpr
          ⟨by simpa using hvs, t', hst', hvt, ht'.trans htk⟩
        let j : I := ⟨v, hvI⟩
        have hu' : (u j).Before t' := successor_below hst' (hsU j) (huMin j) htMax
          (fun z he => htMin _ (extends_trans htt' he)) hvt (hvU j)
        obtain ⟨z, htz, hz⟩ := hCcover j t' hu' (ht'.trans htk)
        refine ⟨z, extends_trans htt' htz, ?_⟩
        exact ((ncard_le_ncard (sdiff_subset_sdiff Subset.rfl (hZ j))).trans hz).trans
          (Nat.sub_le_sub_right ht' _)

/-- A bounded deletion set removes at least the source order from every small
terminal separation, after moving the separation towards the sink. -/
theorem exists_cover (k : ℕ) (hk : X.ncard ≤ k)
    (hminimum : ∀ s : Sep, X.ncard ≤ s.rank) :
    ∃ C : Set V, X ⊆ C ∧ C.ncard ≤ X.ncard + (k + 1) ^ (k - X.ncard + 1) ∧
      ∀ t : Sep, t.rank ≤ k → ∃ u : Sep, t.Before u ∧ (u.boundary \ C).ncard ≤ t.rank - X.ncard := by
  let base : Sep := ⟨X, univ, union_univ _, fun _ _ h => (h.2 (mem_univ _)).elim,
    Subset.rfl, subset_univ _⟩
  -- The base separation is below every terminal separation.
  have hbr : base.rank = X.ncard := by simp [base, rank, boundary]
  obtain ⟨s, hs, hsMin, hsMax⟩ := optimal_above base
  have hsr : s.rank = X.ncard := (hsMin _ (extends_refl _)).trans_eq hbr |>.antisymm (hminimum s)
  obtain ⟨Z, _, hcard, hZ⟩ := cover_above k X.ncard hminimum (k - X.ncard) s hsMax
    (fun t ht => hsMin _ (extends_trans hs ht)) (hsr.symm ▸ hk) (by rw [hsr])
  refine ⟨X ∪ Z, subset_union_left, (ncard_union_le _ _).trans (Nat.add_le_add_left hcard _), ?_⟩
  intro t ht
  obtain ⟨t', htt', htMin, htMax⟩ := optimal_above t
  have ht' := htMin t (extends_refl _)
  have hm := hminimum (t'.meet s)
  have hj := htMin (t'.join s) (extends_trans htt' (extends_join_left _ _))
  have hall := rank_corners t' s
  have he := htMax (t'.join s) (extends_join_left _ _) (by omega)
  have hst' : s.Before t' := he ▸ extends_join_right _ _
  obtain ⟨u, htu, hu⟩ := hZ t' hst' (ht'.trans ht)
  refine ⟨u, extends_trans htt' htu, ?_⟩
  exact ((ncard_le_ncard (sdiff_subset_sdiff Subset.rfl subset_union_right)).trans hu).trans
    (Nat.sub_le_sub_right ht' _)

end TerminalSeparation

end Paper2.ExtLinkages
