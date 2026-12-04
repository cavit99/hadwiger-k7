module

public import Paper2.RailDecomp
public import Paper2.Homogenisation

@[expose] public section

namespace Paper2

open Set SimpleGraph

namespace RailDecomp

variable {V : Type} {G : SimpleGraph V} {q n : ℕ}

/-- Two rail segments share a bridge when it contains a path between
them with interior off every rail. A single inter-rail edge counts. -/
def BridgeAdjacent (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)} (hab : a ≤ b)
    (r s : Fin q) : Prop :=
  r ≠ s ∧ ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧
    x ∈ (D.route hab r).support ∧ y ∈ (D.route hab s).support ∧
    (∀ z ∈ p.support, z ∈ D.cuts.slab a b) ∧
    ∀ z ∈ p.support, z ≠ x → z ≠ y → ∀ t, z ∉ (D.route hab t).support

theorem portal_avoided_of_off_rails (D : RailDecomp G q (n + 1))
    {a b j : Fin (n + 1)} (hab : a ≤ b) (ha : a ≤ j) (hb : j ≤ b) {x : V}
    (hx : ∀ t, x ∉ (D.route hab t).support) :
    x ∉ D.cuts.decomposition.portal j := by
  intro hp
  obtain ⟨t, ht⟩ := D.covers_portal j x hp
  exact hx t (ht ▸ D.contact_mem_route ha hb t)

/-- Distinct-rail bridge adjacency in an amalgamated slab is exactly its
union over the constituent fine sections. -/
theorem bridgeAdjacent_iff_exists_fine (D : RailDecomp G q (n + 1))
    {a b : Fin (n + 1)} (hab : a < b) {r s : Fin q} :
    D.BridgeAdjacent hab.le r s ↔
      ∃ i : Fin n, a ≤ i.castSucc ∧ i.succ ≤ b ∧
        D.BridgeAdjacent (show i.castSucc ≤ i.succ from Nat.le_succ _) r s := by
  constructor
  · rintro ⟨hrs, x, y, p, hp, hx, hy, hslab, hoff⟩
    have hxy : x ≠ y := fun eq => Set.disjoint_left.1
      (D.route_disjoint hab.le hab.le hrs) hx (eq ▸ hy)
    have hlen : 0 < p.length :=
      Walk.not_nil_iff_lt_length.1 (fun hn => hxy hn.eq)
    obtain ⟨i, ha, hb, h₀, h₁⟩ := D.cuts.edge_in_fine_slab hab
      (hslab _ (p.getVert_mem_support 0)) (hslab _ (p.getVert_mem_support 1))
      (p.adj_getVert_succ (i := 0) hlen)
    have support_in : ∀ k ≤ p.length, p.getVert k ∈ D.cuts.slab i.castSucc i.succ := by
      intro k
      induction k with
      | zero => exact fun _ => h₀
      | succ k ih =>
        intro hk
        cases k with
        | zero => exact h₁
        | succ k =>
          have hs : k + 1 < p.length := by omega
          have ho := hoff _ (p.getVert_mem_support (k + 1))
            (fun eq => by have := (hp.getVert_eq_start_iff hs.le).1 eq; omega)
            (fun eq => by have := (hp.getVert_eq_end_iff hs.le).1 eq; omega)
          have ha' := D.portal_avoided_of_off_rails hab.le ha
            ((show i.castSucc ≤ i.succ from Nat.le_succ _).trans hb) ho
          have hb' := D.portal_avoided_of_off_rails hab.le
            (ha.trans (show i.castSucc ≤ i.succ from Nat.le_succ _)) hb ho
          exact D.cuts.slab_contains_neighbour (ih hs.le) ha' hb' (p.adj_getVert_succ hs)
    have hi : i.castSucc ≤ i.succ := Nat.le_succ _
    have hsub z (hz : z ∈ p.support) : z ∈ D.cuts.slab i.castSucc i.succ := by
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.1 hz
      exact support_in k hk
    refine ⟨i, ha, hb, hrs, x, y, p, hp, ?_, ?_, hsub, ?_⟩
    · change x ∈ ({z | z ∈ (D.route hi r).support} : Set V)
      rw [← D.route_support_restrict hab.le hi ha hb r]
      exact ⟨hx, hsub x p.start_mem_support⟩
    · change y ∈ ({z | z ∈ (D.route hi s).support} : Set V)
      rw [← D.route_support_restrict hab.le hi ha hb s]
      exact ⟨hy, hsub y p.end_mem_support⟩
    · intro z hz hzx hzy t hzt
      exact hoff z hz hzx hzy t (D.route_support_mono hab.le hi ha hb t hzt)
  · rintro ⟨i, ha, hb, hrs, x, y, p, hp, hx, hy, hslab, hoff⟩
    have hi : i.castSucc ≤ i.succ := Nat.le_succ _
    refine ⟨hrs, x, y, p, hp, D.route_support_mono hab.le hi ha hb r hx,
      D.route_support_mono hab.le hi ha hb s hy,
      fun z hz => D.cuts.slab_mono ha hb (hslab z hz), ?_⟩
    intro z hz hzx hzy t hzt
    apply hoff z hz hzx hzy t
    change z ∈ ({z | z ∈ (D.route hi t).support} : Set V)
    rw [← D.route_support_restrict hab.le hi ha hb t]
    exact ⟨hzt, hslab z hz⟩

theorem advancing_iff_exists_fine (D : RailDecomp G q (n + 1))
    {a b : Fin (n + 1)} (hab : a ≤ b) (r : Fin q) :
    D.contact a r ≠ D.contact b r ↔
      ∃ i : Fin n, a ≤ i.castSucc ∧ i.succ ≤ b ∧
        D.contact i.castSucc r ≠ D.contact i.succ r := by
  classical
  constructor
  · contrapose!
    intro h
    have aux (j : ℕ) (hj : j ≤ b.val) (ha : a.val ≤ j) :
        D.contact a r = D.contact ⟨j, Nat.lt_of_le_of_lt hj b.isLt⟩ r := by
      induction j with
      | zero =>
        exact congrArg (fun i => D.contact i r) (Fin.ext (show a.val = 0 by omega))
      | succ j ih =>
        by_cases he : a.val = j + 1
        · exact congrArg (fun i => D.contact i r) (Fin.ext he)
        have hi : j < n := by have := b.isLt; omega
        exact (ih (by omega) (by omega)).trans
          (h ⟨j, hi⟩ (by change a.val ≤ j; omega) (by exact hj))
    exact aux b.val le_rfl hab
  · rintro ⟨i, ha, hb, h⟩ he
    have hp : D.position r a = D.position r b := by
      change (D.rail r).walk.support.idxOf (D.contact a r) =
        (D.rail r).walk.support.idxOf (D.contact b r)
      rw [he]
    have hi : i.castSucc ≤ i.succ := Nat.le_succ _
    have h₁ : D.position r a ≤ D.position r i.castSucc := D.ordered r ha
    have h₂ : D.position r i.castSucc ≤ D.position r i.succ := D.ordered r hi
    have h₃ : D.position r i.succ ≤ D.position r b := D.ordered r hb
    have he' : D.position r i.castSucc = D.position r i.succ := by omega
    exact h ((D.getVert_position r i.castSucc).symm.trans
      ((congrArg (D.rail r).walk.getVert he').trans (D.getVert_position r i.succ)))

theorem bridgeAdjacent_symm (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (hab : a ≤ b) {r s : Fin q} :
    D.BridgeAdjacent hab r s → D.BridgeAdjacent hab s r := by
  rintro ⟨hrs, x, y, p, hp, hx, hy, hs, ho⟩
  refine ⟨Ne.symm hrs, y, x, p.reverse, hp.reverse, hy, hx, ?_, ?_⟩
  · intro z hz
    exact hs z (by simpa only [Walk.support_reverse, List.mem_reverse] using hz)
  · intro z hz hy' hx'
    exact ho z (by simpa only [Walk.support_reverse, List.mem_reverse] using hz) hx' hy'

/-- Advancing labels and unordered adjacent pairs are the records used by
Kawarabayashi–Norine–Thomas–Wollan's consecutive-block lemma. -/
abbrev Feature (q : ℕ) :=
  Fin q ⊕ ↥((Finset.univ : Finset (Fin q)).powersetCard 2)

def featureCount (q : ℕ) : ℕ := q + q.choose 2

noncomputable def featureEquiv (q : ℕ) : Feature q ≃ Fin (featureCount q) :=
  Fintype.equivFinOfCardEq (by
    simp [Feature, featureCount])

def HasFeature (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)} (hab : a ≤ b) :
    Feature q → Prop
  | .inl r => D.contact a r ≠ D.contact b r
  | .inr p => ∃ r s, ({r, s} : Finset (Fin q)) = p.val ∧ D.BridgeAdjacent hab r s

theorem hasFeature_pair (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)} (hab : a ≤ b)
    {r s : Fin q} (h : r ≠ s) :
    D.HasFeature hab (.inr ⟨{r, s}, Finset.mem_powersetCard.2
      ⟨Finset.subset_univ _, Finset.card_pair h⟩⟩) ↔ D.BridgeAdjacent hab r s := by
  refine ⟨?_, fun h' => ⟨r, s, rfl, h'⟩⟩
  rintro ⟨u, v, he, hv⟩
  change ({u, v} : Finset (Fin q)) = {r, s} at he
  have hu : u = r ∨ u = s := by
    have hm : u ∈ ({r, s} : Finset (Fin q)) := he ▸ (Finset.mem_insert_self _ _)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hw : v = r ∨ v = s := by
    have hm : v ∈ ({r, s} : Finset (Fin q)) := he ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
  · exact (hv.1 rfl).elim
  · exact hv
  · exact D.bridgeAdjacent_symm hab hv
  · exact (hv.1 rfl).elim

theorem hasFeature_iff_exists_fine (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (hab : a < b) (f : Feature q) :
    D.HasFeature hab.le f ↔ ∃ i : Fin n, a ≤ i.castSucc ∧ i.succ ≤ b ∧
      D.HasFeature (show i.castSucc ≤ i.succ from Nat.le_succ _) f := by
  cases f with
  | inl r => exact D.advancing_iff_exists_fine hab.le r
  | inr p =>
    constructor
    · rintro ⟨r, s, hp, he⟩
      obtain ⟨i, ha, hb, he'⟩ := (D.bridgeAdjacent_iff_exists_fine hab).1 he
      exact ⟨i, ha, hb, r, s, hp, he'⟩
    · rintro ⟨i, ha, hb, r, s, hp, he⟩
      exact ⟨r, s, hp, (D.bridgeAdjacent_iff_exists_fine hab).2 ⟨i, ha, hb, he⟩⟩

theorem hasFeature_select {k : ℕ} (D : RailDecomp G q (n + 1))
    (e : Fin (k + 1) → Fin (n + 1)) (he : StrictMono e)
    {a b : Fin (k + 1)} (hab : a ≤ b) (f : Feature q) :
    (D.select e he).HasFeature hab f ↔ D.HasFeature (he.monotone hab) f := by
  cases f <;> rfl

/-- Uniform advance and bridge records, on actual amalgamated sections. -/
def Homogeneous (D : RailDecomp G q (n + 1)) : Prop :=
  ∀ (i j : Fin n) (f : Feature q),
    D.HasFeature (show i.castSucc ≤ i.succ from Nat.le_succ _) f ↔
    D.HasFeature (show j.castSucc ≤ j.succ from Nat.le_succ _) f

theorem Homogeneous.bridgeAdjacent {D : RailDecomp G q (n + 1)} (h : D.Homogeneous)
    (i j : Fin n) (r s : Fin q) :
    D.BridgeAdjacent (show i.castSucc ≤ i.succ from Nat.le_succ _) r s ↔
    D.BridgeAdjacent (show j.castSucc ≤ j.succ from Nat.le_succ _) r s := by
  by_cases hne : r = s
  · subst s
    exact ⟨fun h' => (h'.1 rfl).elim, fun h' => (h'.1 rfl).elim⟩
  rw [← D.hasFeature_pair _ hne, ← D.hasFeature_pair _ hne]
  exact h i j _

theorem Homogeneous.stationary_or_advancing {D : RailDecomp G q (n + 1)} (h : D.Homogeneous)
    (r : Fin q) :
    (∀ a b, D.contact a r = D.contact b r) ∨
      (∀ i : Fin n, D.contact i.castSucc r ≠ D.contact i.succ r) := by
  by_cases hp : ∃ i : Fin n, D.contact i.castSucc r ≠ D.contact i.succ r
  · obtain ⟨i, hi⟩ := hp
    exact Or.inr fun j => (h i j (.inl r)).1 hi
  · left
    intro a b
    have same (a b : Fin (n + 1)) (hab : a ≤ b) : D.contact a r = D.contact b r :=
      by_contra fun hn => hp (by
        obtain ⟨i, _, _, hi⟩ := (D.advancing_iff_exists_fine hab r).1 hn
        exact ⟨i, hi⟩)
    exact (le_total a b).elim (same a b) (fun hab => (same b a hab).symm)

theorem Homogeneous.select {k : ℕ} {D : RailDecomp G q (n + 1)} (h : D.Homogeneous)
    (e : Fin (k + 1) → Fin (n + 1)) (he : StrictMono e) :
    (D.select e he).Homogeneous := by
  intro i j f
  have hlt (l : Fin k) : e l.castSucc < e l.succ := he (show l.castSucc < l.succ from Nat.lt_succ_self _)
  simp only [D.hasFeature_select e he, D.hasFeature_iff_exists_fine (hlt _) f]
  have transfer (a b : Fin (n + 1)) (hab : a < b) (l : Fin n)
      (hf : D.HasFeature (show l.castSucc ≤ l.succ from Nat.le_succ _) f) :
      ∃ x : Fin n, a ≤ x.castSucc ∧ x.succ ≤ b ∧
        D.HasFeature (show x.castSucc ≤ x.succ from Nat.le_succ _) f := by
    let x : Fin n := ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
    exact ⟨x, le_rfl, hab, (h l x f).1 hf⟩
  exact ⟨fun ⟨l, _, _, hf⟩ => transfer _ _ (hlt j) l hf,
    fun ⟨l, _, _, hf⟩ => transfer _ _ (hlt i) l hf⟩

noncomputable def records (D : RailDecomp G q (n + 1)) (i : Fin n) : Finset (Fin (featureCount q)) := by
  classical
  exact Finset.univ.filter (fun f =>
    D.HasFeature (show i.castSucc ≤ i.succ from Nat.le_succ _) ((featureEquiv q).symm f))

theorem hasFeature_iff_mem_sectionRecords (D : RailDecomp G q (n + 1))
    {a b : Fin (n + 1)} (hab : a < b) (f : Feature q) :
    D.HasFeature hab.le f ↔ featureEquiv q f ∈ sectionRecords D.records a b := by
  rw [D.hasFeature_iff_exists_fine hab f]
  simp only [sectionRecords, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, records, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨i, ha, hb, hf⟩
    exact ⟨i, ⟨ha, hb⟩, hf⟩
  · rintro ⟨i, ⟨ha, hb⟩, hf⟩
    exact ⟨i, ha, hb, hf⟩

/-- Apply the consecutive-block theorem to actual rail advance and bridge
records. The old end sections and unused fine sections are retained by the
selected nested cuts. -/
theorem homogenise (D : RailDecomp G q (n + 1)) (input : KNTWbdtw_3_4) {k : ℕ}
    (hk : 1 ≤ k) (hn : k ^ (featureCount q + 1) * (featureCount q).factorial ≤ n) :
    ∃ (e : Fin (k + 1) → Fin (n + 1)) (he : StrictMono e), (D.select e he).Homogeneous := by
  obtain ⟨cut, common, hcut, hlength, hrecords⟩ := input hk hn D.records
  let e := fun i => (⟨cut i, Nat.lt_succ_of_le (hlength i)⟩ : Fin (n + 1))
  have he : StrictMono e := hcut
  refine ⟨e, he, ?_⟩
  intro i j f
  have hlt (l : Fin k) : e l.castSucc < e l.succ := he (show l.castSucc < l.succ from Nat.lt_succ_self _)
  rw [D.hasFeature_select e he, D.hasFeature_select e he,
    D.hasFeature_iff_mem_sectionRecords (hlt i), D.hasFeature_iff_mem_sectionRecords (hlt j)]
  change featureEquiv q f ∈ sectionRecords D.records (cut i.castSucc) (cut i.succ) ↔
    featureEquiv q f ∈ sectionRecords D.records (cut j.castSucc) (cut j.succ)
  rw [hrecords i, hrecords j]

end RailDecomp

end Paper2
