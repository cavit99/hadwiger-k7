import PaperFour.CutExchangeDecode
import PaperFour.ExchangeDoubleCapacity
import PaperFour.ExchangeConclusion
import PaperFour.LinkedDoubleOwnedMatching
import PaperFour.Glue
import PaperFour.ExposedTripleFixedColourSwitch

namespace PaperFour.ExchangeOwnersFromSideLinkages
open C21 C21.Graph Finset
open scoped Classical
private abbrev EOEdge := Fin 7 × Fin 7

private abbrev eoEnds (e : EOEdge) : Finset (Fin 7) := {e.1, e.2}

private abbrev eoPair {G : Graph} (t : Fin 7 → Fin G.n) (e : EOEdge) :
    Finset (Fin G.n) := {t e.1, t e.2}

private abbrev eoGood (G : Graph) (t : Fin 7 → Fin G.n) (m : Finset EOEdge) : Prop :=
  m.card = 3 ∧
    (∀ e ∈ m, e.1 < e.2 ∧ ¬ G.graph.Adj (t e.1) (t e.2)) ∧
    ∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (eoEnds e) (eoEnds p)

private abbrev eoCarrier (G : Graph) (U T X P : Finset (Fin G.n)) : Prop :=
  X ⊆ U ∪ T ∧ X ∩ T = P ∧
    ∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y

private abbrev eoLink (G : Graph) (U T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (m : Finset EOEdge) : Prop :=
  ∃ L : EOEdge → Finset (Fin G.n),
    (∀ e ∈ m, eoCarrier G U T (L e) (eoPair t e)) ∧
    ∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)

private abbrev eoOwn (G : Graph) (U T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (m : Finset EOEdge) : Prop :=
  ∃ f : Fin G.n → Fin 6,
    (∀ x ∈ U ∪ T, ∀ y ∈ U ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
    ∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i, j) ∈ m)

private abbrev eoExact (G : Graph) (U T : Finset (Fin G.n))
    (M : Finset (Finset (Fin G.n))) (f : Fin G.n → Fin 6) : Prop :=
  (∀ x ∈ U ∪ T, ∀ y ∈ U ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (f x = f y ↔ {x, y} ∈ M)

private theorem eo_ordered_pair {V : Type*} [DecidableEq V]
    {t : Fin 7 → V} (ht : Function.Injective t) {i j : Fin 7} {e : EOEdge}
    (hij : i < j) (he : e.1 < e.2)
    (h : ({t i, t j} : Finset V) = {t e.1, t e.2}) : (i, j) = e := by
  have hi : t i ∈ ({t e.1, t e.2} : Finset V) := by rw [← h]; simp
  have hj : t j ∈ ({t e.1, t e.2} : Finset V) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact (hij.ne (ht (hi.trans hj.symm))).elim
  · exact Prod.ext (ht hi) (ht hj)
  · have hi' := ht hi
    have hj' := ht hj
    rw [hi', hj'] at hij
    exact (lt_asymm he hij).elim
  · exact (hij.ne (ht (hi.trans hj.symm))).elim

private theorem eo_owns_image {G : Graph} {U T : Finset (Fin G.n)}
    {t : Fin 7 → Fin G.n} {m : Finset EOEdge}
    (ht : Function.Injective t) (htT : ∀ v, v ∈ T ↔ ∃ i, t i = v)
    (hm : ∀ e ∈ m, e.1 < e.2) :
    eoOwn G U T t m ↔ ∃ f, eoExact G U T (m.image (eoPair t)) f := by
  have hmem (i j : Fin 7) (hij : i < j) :
      ({t i, t j} : Finset (Fin G.n)) ∈ m.image (eoPair t) ↔ (i, j) ∈ m := by
    constructor
    · intro h
      obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h
      rwa [eo_ordered_pair ht hij (hm e he) heq.symm]
    · intro h
      exact Finset.mem_image.mpr ⟨(i, j), h, rfl⟩
  constructor
  · rintro ⟨f, hf, hfT⟩
    refine ⟨f, hf, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, rfl⟩ := (htT x).mp hx
    obtain ⟨j, rfl⟩ := (htT y).mp hy
    rcases lt_or_gt_of_ne (fun h => hxy (congrArg t h)) with hij | hji
    · exact (hfT i j hij).trans (hmem i j hij).symm
    · calc
        f (t i) = f (t j) ↔ f (t j) = f (t i) := eq_comm
        _ ↔ ({t j, t i} : Finset (Fin G.n)) ∈ m.image (eoPair t) :=
          (hfT j i hji).trans (hmem j i hji).symm
        _ ↔ _ := by rw [Finset.pair_comm (t j) (t i)]
  · rintro ⟨f, hf, hfT⟩
    refine ⟨f, hf, ?_⟩
    intro i j hij
    have hi := (htT (t i)).mpr ⟨i, rfl⟩
    have hj := (htT (t j)).mpr ⟨j, rfl⟩
    exact (hfT _ hi _ hj (fun h => hij.ne (ht h))).trans (hmem i j hij)

private theorem eo_cross {a b c d : Fin 7}
    (h : Disjoint ({a, b} : Finset (Fin 7)) {c, d}) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have H (i j : Fin 7) (hi : i ∈ ({a, b} : Finset (Fin 7)))
      (hj : j ∈ ({c, d} : Finset (Fin 7))) : i ≠ j := by
    intro heq
    rw [heq] at hi
    exact Finset.disjoint_left.mp h hi hj
  exact ⟨H a c (by simp) (by simp), H a d (by simp) (by simp),
    H b c (by simp) (by simp), H b d (by simp) (by simp)⟩

private theorem eo_third {m : Finset EOEdge} {e p : EOEdge}
    (hm : m.card = 3) (he : e ∈ m) (hp : p ∈ m) (hep : e ≠ p) :
    ∃ r, r ≠ e ∧ r ≠ p ∧ m = {e, p, r} := by
  classical
  have hex : ∃ r ∈ m, r ∉ ({e, p} : Finset EOEdge) := by
    by_contra! h
    have hle := Finset.card_le_card (show m ⊆ {e, p} from h)
    rw [hm] at hle
    simpa [Finset.card_insert_of_notMem, hep] using hle
  obtain ⟨r, hr, hrnot⟩ := hex
  have hre : r ≠ e := fun h => hrnot (by simp [h])
  have hrp : r ≠ p := fun h => hrnot (by simp [h])
  refine ⟨r, hre, hrp, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h
    · exact h.symm ▸ he
    · exact h.symm ▸ hp
    · exact h.symm ▸ hr
  · rw [hm]
    simp [Finset.card_insert_of_notMem, hep, hre.symm, hrp.symm]

private theorem eo_three_link {G : Graph} {U T X Y Z : Finset (Fin G.n)}
    {t : Fin 7 → Fin G.n} {e p r : EOEdge}
    (hep : e ≠ p) (hre : r ≠ e) (hrp : r ≠ p)
    (hX : eoCarrier G U T X (eoPair t e))
    (hY : eoCarrier G U T Y (eoPair t p))
    (hZ : eoCarrier G U T Z (eoPair t r))
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    eoLink G U T t {e, p, r} := by
  classical
  let L (i : EOEdge) := if i = e then X else if i = p then Y else Z
  have hLe : L e = X := by simp [L]
  have hLp : L p = Y := by simp [L, hep.symm]
  have hLr : L r = Z := by simp [L, hre, hrp]
  refine ⟨L, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi | hi | hi
    · simpa only [hi, hLe] using hX
    · simpa only [hi, hLp] using hY
    · simpa only [hi, hLr] using hZ
  · intro i hi j hj hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj
    all_goals simp only [hi, hj, hLe, hLp, hLr] at hij ⊢
    all_goals
      first
      | exact (hij rfl).elim
      | exact hXY
      | exact hXZ
      | exact hYZ
      | exact hXY.symm
      | exact hXZ.symm
      | exact hYZ.symm

private theorem eo_exchange_step {G : Graph} {U T : Finset (Fin G.n)}
    {t : Fin 7 → Fin G.n} {m n : Finset EOEdge}
    (ht : Function.Injective t) (htT : ∀ v, v ∈ T ↔ ∃ i, t i = v)
    (hUT : Disjoint U T) (hm : eoGood G t m) (hn : eoGood G t n)
    (hmn : m ≠ n) (hc : (m ∩ n).card = 2)
    (hlm : ¬ eoLink G U T t m) (hln : ¬ eoLink G U T t n)
    (hom : eoOwn G U T t m) (hon : ¬ eoOwn G U T t n) :
    ∃ q ⊆ m, q.card = 2 ∧ eoOwn G U T t q ∧ q ≠ m ∩ n := by
  classical
  obtain ⟨e, p, hep, hq⟩ := Finset.card_eq_two.mp hc
  have heq : e ∈ m ∩ n := by rw [hq]; simp
  have hpq : p ∈ m ∩ n := by rw [hq]; simp
  obtain ⟨hem, hen⟩ := Finset.mem_inter.mp heq
  obtain ⟨hpm, hpn⟩ := Finset.mem_inter.mp hpq
  obtain ⟨r, hre, hrp, hm'⟩ := eo_third hm.1 hem hpm hep
  obtain ⟨s, hse, hsp, hn'⟩ := eo_third hn.1 hen hpn hep
  have hrm : r ∈ m := by rw [hm']; simp
  have hsn : s ∈ n := by rw [hn']; simp
  have hrs : r ≠ s := by
    intro h
    apply hmn
    rw [hm', hn', h]
  have he := (hm.2.1 e hem).1
  have hp := (hm.2.1 p hpm).1
  have hr := (hm.2.1 r hrm).1
  have hs := (hn.2.1 s hsn).1
  have hEP := hm.2.2 e hem p hpm hep
  have hER := hm.2.2 e hem r hrm hre.symm
  have hPR := hm.2.2 p hpm r hrm hrp.symm
  have hES := hn.2.2 e hen s hsn hse.symm
  have hPS := hn.2.2 p hpn s hsn hsp.symm
  have hcross := eo_cross hEP
  have hcommon : ∃ x ∈ eoEnds r, x ∈ eoEnds s := by
    by_contra! h
    have hRS : Disjoint (eoEnds r) (eoEnds s) := Finset.disjoint_left.mpr h
    have h₁ := eo_cross hER
    have h₂ := eo_cross hPR
    have h₃ := eo_cross hES
    have h₄ := eo_cross hPS
    have h₅ := eo_cross hRS
    let l := [e.1, e.2, p.1, p.2, r.1, r.2, s.1, s.2]
    have hl : l.Nodup := by
      have hne₁ := he.ne
      have hne₂ := hp.ne
      have hne₃ := hr.ne
      have hne₄ := hs.ne
      simp [l, List.nodup_cons, not_or] <;> tauto
    have hcard := List.toFinset_card_of_nodup hl
    change l.toFinset.card = 8 at hcard
    have hle : l.toFinset.card ≤ 7 := by
      simpa using Finset.card_le_card (Finset.subset_univ l.toFinset)
    omega
  obtain ⟨x, hxr, hxs⟩ := hcommon
  have orient (d : EOEdge) (hd : d.1 < d.2) (hx : x ∈ eoEnds d) :
      ∃ u, eoEnds d = {x, u} ∧ x ≠ u ∧
        ((x = d.1 ∧ u = d.2) ∨ (x = d.2 ∧ u = d.1)) := by
    simp only [eoEnds, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · exact ⟨d.2, by rw [hx], fun h => hd.ne (hx.symm.trans h), Or.inl ⟨hx, rfl⟩⟩
    · refine ⟨d.1, ?_, fun h => hd.ne (h.symm.trans hx), Or.inr ⟨hx, rfl⟩⟩
      rw [hx]
      exact Finset.pair_comm _ _
  obtain ⟨y, hry, hxy, _⟩ := orient r hr hxr
  obtain ⟨z, hsz, hxz, hzorder⟩ := orient s hs hxs
  have hyz : y ≠ z := by
    intro h
    apply hrs
    have hh : eoEnds r = eoEnds s := by rw [hry, hsz, h]
    exact eo_ordered_pair (t := id) (fun _ _ h => h) hr hs hh
  have h₁ := eo_cross (show Disjoint (eoEnds e) ({x, y} : Finset (Fin 7)) by
    rw [← hry]; exact hER)
  have h₂ := eo_cross (show Disjoint (eoEnds p) ({x, y} : Finset (Fin 7)) by
    rw [← hry]; exact hPR)
  have h₃ := eo_cross (show Disjoint (eoEnds e) ({x, z} : Finset (Fin 7)) by
    rw [← hsz]; exact hES)
  have h₄ := eo_cross (show Disjoint (eoEnds p) ({x, z} : Finset (Fin 7)) by
    rw [← hsz]; exact hPS)
  let l := [e.1, e.2, p.1, p.2, x, y, z]
  have hl : l.Nodup := by
    have hne₁ := he.ne
    have hne₂ := hp.ne
    simp [l, List.nodup_cons, not_or] <;> tauto
  have hlu : l.toFinset = (Finset.univ : Finset (Fin 7)) := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [List.toFinset_card_of_nodup hl]
    simp [l]
  have hlabels : [t e.1, t e.2, t p.1, t p.2, t x, t y, t z].Nodup := by
    first
    | exact List.Nodup.map ht hl
    | simpa [l, List.nodup_cons, not_or, ht.eq_iff] using hl
  have hT' : T = {t e.1, t e.2, t p.1, t p.2, t x, t y, t z} := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, rfl⟩ := (htT v).mp hv
      have hi : i ∈ l.toFinset := by rw [hlu]; simp
      simp only [l, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hi with h | h | h | h | h | h | h <;> simp [h]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      intro hv
      apply (htT v).mpr
      rcases hv with h | h | h | h | h | h | h <;> exact ⟨_, h.symm⟩
  have hnon : ¬ G.graph.Adj (t x) (t z) := by
    rcases hzorder with ⟨hx, hz⟩ | ⟨hx, hz⟩
    · simpa only [hx, hz] using (hn.2.1 s hsn).2
    · intro hadj
      exact (hn.2.1 s hsn).2 (by simpa only [hx, hz] using hadj.symm)
  have hrPair : eoPair t r = {t x, t y} := by
    simpa only [eoEnds, Finset.image_insert, Finset.image_singleton] using
      congrArg (Finset.image t) hry
  have hsPair : eoPair t s = {t x, t z} := by
    simpa only [eoEnds, Finset.image_insert, Finset.image_singleton] using
      congrArg (Finset.image t) hsz
  have him : m.image (eoPair t) = {{t e.1, t e.2}, {t p.1, t p.2}, {t x, t y}} := by
    rw [hm']
    simp only [Finset.image_insert, Finset.image_singleton, hrPair]
  have hin : n.image (eoPair t) = {{t e.1, t e.2}, {t p.1, t p.2}, {t x, t z}} := by
    rw [hn']
    simp only [Finset.image_insert, Finset.image_singleton, hsPair]
  obtain ⟨f, hf⟩ := (eo_owns_image ht htT (fun d hd => (hm.2.1 d hd).1)).mp hom
  rw [him] at hf
  have hno : ¬ ∃ g, eoExact G U T {{t e.1, t e.2}, {t p.1, t p.2}, {t x, t z}} g := by
    rw [← hin]
    exact fun h => hon ((eo_owns_image ht htT (fun d hd => (hn.2.1 d hd).1)).mpr h)
  have hnotY : ¬ ∃ X Y Z,
      eoCarrier G U T X (eoPair t e) ∧ eoCarrier G U T Y (eoPair t p) ∧
      eoCarrier G U T Z {t x, t y} ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z := by
    rintro ⟨X, Y, Z, hX, hY, hZ, hXY, hXZ, hYZ⟩
    apply hlm
    rw [hm']
    exact eo_three_link hep hre hrp hX hY (by rwa [hrPair]) hXY hXZ hYZ
  have hnotZ : ¬ ∃ X Y Z,
      eoCarrier G U T X (eoPair t e) ∧ eoCarrier G U T Y (eoPair t p) ∧
      eoCarrier G U T Z {t x, t z} ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z := by
    rintro ⟨X, Y, Z, hX, hY, hZ, hXY, hXZ, hYZ⟩
    apply hln
    rw [hn']
    exact eo_three_link hep hse hsp hX hY (by rwa [hsPair]) hXY hXZ hYZ
  obtain ⟨g, hg⟩ :=
    PaperFour.ExposedTripleFixedColourSwitch.exposed_triple_fixed_colour_switch
      G U T (t e.1) (t e.2) (t p.1) (t p.2) (t x) (t y) (t z) f
      hUT hlabels hT' hnon hf hno hnotY hnotZ
  have finish (d : EOEdge) (hd : d ∈ m) (hdr : d ≠ r)
      (hg' : eoExact G U T (({d, r} : Finset EOEdge).image (eoPair t)) g) :
      ∃ q ⊆ m, q.card = 2 ∧ eoOwn G U T t q ∧ q ≠ m ∩ n := by
    have hsub : ({d, r} : Finset EOEdge) ⊆ m := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h
      · exact h.symm ▸ hd
      · exact h.symm ▸ hrm
    refine ⟨{d, r}, hsub, by simp [Finset.card_insert_of_notMem, hdr], ?_, ?_⟩
    · exact (eo_owns_image ht htT (fun u hu => (hm.2.1 u (hsub hu)).1)).mpr ⟨g, hg'⟩
    · intro hh
      have hmem : r ∈ ({d, r} : Finset EOEdge) := by simp
      rw [hh, hq] at hmem
      simp [hre, hrp] at hmem
  rcases hg with hg | hg
  · apply finish e hem hre.symm
    simpa only [Finset.image_insert, Finset.image_singleton, hrPair] using hg
  · apply finish p hpm hrp.symm
    simpa only [Finset.image_insert, Finset.image_singleton, hrPair] using hg
private theorem eo_coverage {G : Graph} {U V T : Finset (Fin G.n)}
    {t : Fin 7 → Fin G.n} {E : Finset EOEdge} {S : Finset (Finset EOEdge)}
    (hcrit : SevenColour.CriticalAt 6 G)
    (ht : Function.Injective t) (htT : ∀ v, v ∈ T ↔ ∃ i, t i = v)
    (hE : ∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j))
    (hI : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2)
    (hS : ∀ m, m ∈ S ↔ eoGood G t m)
    (hUV : Disjoint U (V ∪ T))
    {m q : Finset EOEdge} (hm : m ∈ S) (hq : q ⊆ m) (hc : q.card = 2)
    (hl : eoLink G U T t q) :
    eoOwn G V T t q ∨ ∃ n ∈ S, q ⊆ n ∧ eoOwn G V T t n := by
  classical
  obtain ⟨e, p, hep, hqp⟩ := Finset.card_eq_two.mp hc
  subst q
  have heq : e ∈ ({e, p} : Finset EOEdge) := by simp
  have hpq : p ∈ ({e, p} : Finset EOEdge) := by simp
  have hgood := (hS m).mp hm
  have he := hgood.2.1 e (hq heq)
  have hp := hgood.2.1 p (hq hpq)
  have hcross := eo_cross (hgood.2.2 e (hq heq) p (hq hpq) hep)
  have hnd : [e.1, e.2, p.1, p.2].Nodup := by
    have hne₁ := he.1.ne
    have hne₂ := hp.1.ne
    simp [List.nodup_cons, not_or] <;> tauto
  obtain ⟨L, hL, hdL⟩ := hl
  have hLe := hL e heq
  have hLp := hL p hpq
  have hconn : ∀ W ∈ [L e, L p], ∀ u ∈ W, ∀ v ∈ W,
      Within G.graph (fun z => z ∈ W) u v := by
    intro W hW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with hW | hW
    · rw [hW]
      exact hLe.2.2
    · rw [hW]
      exact hLp.2.2
  obtain ⟨f, hf, hsub, hcard, hdis, hpart⟩ :=
    PaperFour.LinkedDoubleOwnedMatching.linked_double_owned_matching
      G T U V (L e) (L p) t E e.1 e.2 p.1 p.2 hcrit ht htT hE hI
      hnd ((hE e.1 e.2).mpr he) ((hE p.1 p.2).mpr hp) hUV
      hLe.1 hLp.1 (hdL e heq p hpq hep) hLe.2.1 hLp.2.1 hconn
  let n := E.filter (fun d => f (t d.1) = f (t d.2))
  change ({e, p} : Finset EOEdge) ⊆ n at hsub
  change n.card = 2 ∨ n.card = 3 at hcard
  have hn (d : EOEdge) (hd : d ∈ n) :
      d.1 < d.2 ∧ ¬ G.graph.Adj (t d.1) (t d.2) := by
    change d ∈ E.filter (fun a => f (t a.1) = f (t a.2)) at hd
    exact (hE d.1 d.2).mp (Finset.mem_filter.mp hd).1
  have hown : eoOwn G V T t n := by
    refine ⟨f, hf, ?_⟩
    intro i j hij
    exact (hpart i j hij.ne).trans (or_iff_left (fun h => lt_asymm hij (hn (j, i) h).1))
  rcases hcard with h₂ | h₃
  · have heq' : ({e, p} : Finset EOEdge) = n :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hc, h₂])
    left
    rwa [heq']
  · exact Or.inr ⟨n, (hS n).mpr ⟨h₃, hn, hdis⟩, hsub, hown⟩
theorem exchange_owners_from_side_linkages : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (E : List (Fin 7 × Fin 7)) (w : List (List (Fin 7 × Fin 7))), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → w ≠ [] → (w.zip w.tail).all (fun p => (p.1.filter (fun e => p.2.contains e)).length == 2) = true → w.all (fun x => decide (x.length = 3 ∧ (x.flatMap (fun e => [e.1,e.2])).Nodup) && x.all (fun e => E.contains e)) = true → E.all (fun q => E.all (fun e => E.all (fun p => !decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup || w.any (fun x => x.contains q && x.contains e && x.contains p)))) = true → let S := (w.map List.toFinset).toFinset; let linked := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) => ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ e ∈ m, L e ⊆ U ∪ T ∧ L e ∩ T = {t e.1,t e.2} ∧ (∀ x ∈ L e, ∀ y ∈ L e, Within G.graph (fun z => z ∈ L e) x y)) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)); let owns := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) => ∃ f : Fin G.n → Fin 6, (∀ x ∈ U ∪ T, ∀ y ∈ U ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i,j) ∈ m)); (∀ m ∈ S, ∀ q ⊆ m, q.card = 2 → linked A q ∧ linked B q) → (∀ m ∈ S, ¬ linked A m ∧ ¬ linked B m) → ∃ X Y : Finset (Fin G.n), ((X = A ∧ Y = B) ∨ (X = B ∧ Y = A)) ∧ (∀ m ∈ S, owns X m) ∧ (∀ q : Finset (Fin 7 × Fin 7), q.card = 2 → (∃ m ∈ S, q ⊆ m) → owns Y q ∧ ¬ owns X q) := by
  classical
  intro G A B T t E w hcrit hsep hT ht htT hI hE hw hadj hvalid hexhaust
  let S := (w.map List.toFinset).toFinset
  change (∀ m ∈ S, ∀ q ⊆ m, q.card = 2 → eoLink G A T t q ∧ eoLink G B T t q) →
    (∀ m ∈ S, ¬ eoLink G A T t m ∧ ¬ eoLink G B T t m) →
    ∃ X Y : Finset (Fin G.n), ((X = A ∧ Y = B) ∨ (X = B ∧ Y = A)) ∧
      (∀ m ∈ S, eoOwn G X T t m) ∧
      ∀ q : Finset EOEdge, q.card = 2 → (∃ m ∈ S, q ⊆ m) →
        eoOwn G Y T t q ∧ ¬ eoOwn G X T t q
  intro hdouble htriple
  obtain ⟨hSn, hSm, hwalk⟩ :=
    PaperFour.CutExchangeDecode.cut_exchange_decode G t E w hE hw hadj hvalid hexhaust
  have hS (m : Finset EOEdge) : m ∈ S ↔ eoGood G t m := hSm m
  have hEf (i j : Fin 7) : (i, j) ∈ E.toFinset ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j) := by
    simpa only [List.mem_toFinset] using hE i j
  have hAT : Disjoint A T := by
    refine Finset.disjoint_left.mpr ?_
    intro v ha hv
    exact ((hT v).mp hv).1 ha
  have hBT : Disjoint B T := by
    refine Finset.disjoint_left.mpr ?_
    intro v hb hv
    exact ((hT v).mp hv).2 hb
  have hABT : Disjoint A (B ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro v ha hv
    rcases Finset.mem_union.mp hv with hb | ht'
    · exact Finset.disjoint_left.mp hsep.1 ha hb
    · exact Finset.disjoint_left.mp hAT ha ht'
  have hBAT : Disjoint B (A ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hb hv
    rcases Finset.mem_union.mp hv with ha | ht'
    · exact Finset.disjoint_left.mp hsep.1 ha hb
    · exact Finset.disjoint_left.mp hBT hb ht'
  have hnc : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | exact hcrit.not_colorable
    | exact hcrit.noncolorable
    | unfold SevenColour.CriticalAt at hcrit
      aesop
  have hexcl (m : Finset EOEdge) : eoOwn G A T t m → ¬ eoOwn G B T t m := by
    rintro ⟨f, hf, hfT⟩ ⟨g, hg, hgT⟩
    have hleft (v : Fin G.n) (hv : v ∉ B) : v ∈ A ∪ T := by
      by_cases ha : v ∈ A
      · exact Finset.mem_union.mpr (Or.inl ha)
      · exact Finset.mem_union.mpr (Or.inr ((hT v).mpr ⟨ha, hv⟩))
    have hright (v : Fin G.n) (hv : v ∉ A) : v ∈ B ∪ T := by
      by_cases hb : v ∈ B
      · exact Finset.mem_union.mpr (Or.inl hb)
      · exact Finset.mem_union.mpr (Or.inr ((hT v).mpr ⟨hv, hb⟩))
    apply hnc
    refine PaperFour.Glue.partition_glue G 6 A B f g hsep ?_ ?_ ?_
    · intro x hx y hy hxy
      exact hf x (hleft x hx) y (hleft y hy) hxy
    · intro x hx y hy hxy
      exact hg x (hright x hx) y (hright y hy) hxy
    · intro x hxa hxb y hya hyb
      obtain ⟨i, hi⟩ := (htT x).mp ((hT x).mpr ⟨hxa, hxb⟩)
      obtain ⟨j, hj⟩ := (htT y).mp ((hT y).mpr ⟨hya, hyb⟩)
      rw [← hi, ← hj]
      rcases lt_trichotomy i j with hij | hij | hji
      · exact (hfT i j hij).trans (hgT i j hij).symm
      · simp [hij]
      · calc
          f (t i) = f (t j) ↔ f (t j) = f (t i) := eq_comm
          _ ↔ g (t j) = g (t i) := (hfT j i hji).trans (hgT j i hji).symm
          _ ↔ g (t i) = g (t j) := eq_comm
  let F : SimpleGraph (Fin 7) :=
    { Adj := fun i j => i ≠ j ∧ ¬ G.graph.Adj (t i) (t j)
      symm := by
        first
        | intro i j h
          exact ⟨h.1.symm, fun h' => h.2 h'.symm⟩
        | constructor
          intro i j h
          exact ⟨h.1.symm, fun h' => h.2 h'.symm⟩
      loopless := by
        first
        | intro i h
          exact h.1 rfl
        | constructor
          intro i h
          exact h.1 rfl }
  have hFE (i j : Fin 7) : (i, j) ∈ E.toFinset ↔ i < j ∧ F.Adj i j := by
    change (i, j) ∈ E.toFinset ↔ i < j ∧ (i ≠ j ∧ ¬ G.graph.Adj (t i) (t j))
    rw [hEf]
    exact ⟨fun h => ⟨h.1, h.1.ne, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have htri : ∀ i j k : Fin 7, F.Adj i j → F.Adj j k → ¬ F.Adj k i := by
    intro i j k hij hjk hki
    change i ≠ j ∧ ¬ G.graph.Adj (t i) (t j) at hij
    change j ≠ k ∧ ¬ G.graph.Adj (t j) (t k) at hjk
    change k ≠ i ∧ ¬ G.graph.Adj (t k) (t i) at hki
    let I : Finset (Fin G.n) := {t i, t j, t k}
    have hsub : I ⊆ T := by
      intro u hu
      apply (htT u).mpr
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h <;> exact ⟨_, h.symm⟩
    have hind : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
      intro u hu v hv huv
      change u ∈ I at hu
      change v ∈ I at hv
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
        rw [hu, hv] at huv ⊢
      all_goals
        first
        | exact (huv rfl).elim
        | exact hij.2
        | exact hjk.2
        | exact hki.2
        | exact fun h => hij.2 h.symm
        | exact fun h => hjk.2 h.symm
        | exact fun h => hki.2 h.symm
    have h₁ : t i ≠ t j := fun h => hij.1 (ht h)
    have h₂ : t j ≠ t k := fun h => hjk.1 (ht h)
    have h₃ : t i ≠ t k := fun h => hki.1 (ht h).symm
    have hcard : I.card = 3 := by
      simp [I, Finset.card_insert_of_notMem, h₁, h₂, h₃]
    have hle := hI I hsub hind
    omega
  have hset :
      {m ∈ Finset.powersetCard 3 E.toFinset |
        ∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (eoEnds e) (eoEnds p)} = S := by
    ext m
    rw [hS]
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hc⟩, hd⟩
      exact ⟨hc, fun e he => (hEf e.1 e.2).mp (hsub he), hd⟩
    · rintro ⟨hc, he, hd⟩
      exact ⟨⟨fun e hem => (hEf e.1 e.2).mpr (he e hem), hc⟩, hd⟩
  have hcap (q : Finset EOEdge) (hq : q.card = 2) :
      (S.filter (fun m => q ⊆ m)).card ≤ 2 := by
    rw [← hset]
    exact PaperFour.ExchangeDoubleCapacity.exchange_double_capacity F E.toFinset hFE htri q hq
  let L : SimpleGraph (Finset EOEdge) :=
    { Adj := fun m n => m ≠ n ∧ (m ∩ n).card = 2
      symm := by
        first
        | intro m n h
          exact ⟨h.1.symm, by simpa only [Finset.inter_comm] using h.2⟩
        | constructor
          intro m n h
          exact ⟨h.1.symm, by simpa only [Finset.inter_comm] using h.2⟩
      loopless := by
        first
        | intro m h
          exact h.1 rfl
        | constructor
          intro m h
          exact h.1 rfl }
  have hL (m : Finset EOEdge) (_ : m ∈ S) (n : Finset EOEdge) (_ : n ∈ S) :
      L.Adj m n ↔ m ≠ n ∧ (m ∩ n).card = 2 := Iff.rfl
  let interC (m n : Finset EOEdge) : Finset EOEdge :=
    letI : DecidableEq EOEdge := fun a b => Classical.propDecidable (a = b)
    m ∩ n
  have hInter (m n : Finset EOEdge) : interC m n = m ∩ n := by
    ext a
    simp only [interC, Finset.mem_inter]
  have hLC (m : Finset EOEdge) (_ : m ∈ S) (n : Finset EOEdge) (_ : n ∈ S) :
      L.Adj m n ↔ m ≠ n ∧ (interC m n).card = 2 := by
    rw [hInter m n]
  rcases PaperFour.ExchangeConclusion.exchange_conclusion EOEdge S L
      (eoOwn G A T t) (eoOwn G B T t)
      (fun m hm => ((hS m).mp hm).1) hexcl
      (fun m hm q hq hc => eo_coverage hcrit ht htT hEf hI hS hBAT hm hq hc
        (hdouble m hm q hq hc).2)
      (fun m hm q hq hc => eo_coverage hcrit ht htT hEf hI hS hABT hm hq hc
        (hdouble m hm q hq hc).1)
      hLC
      (by
        intro m hm n hn hmn hma hna
        change ∃ q ⊆ m, q.card = 2 ∧ eoOwn G A T t q ∧ q ≠ interC m n
        rw [hInter m n]
        obtain ⟨hne, hc⟩ := (hL m hm n hn).mp hmn
        exact eo_exchange_step ht htT hAT ((hS m).mp hm) ((hS n).mp hn) hne hc
          (htriple m hm).1 (htriple n hn).1 hma hna)
      (by
        intro m hm n hn hmn hmb hnb
        change ∃ q ⊆ m, q.card = 2 ∧ eoOwn G B T t q ∧ q ≠ interC m n
        rw [hInter m n]
        obtain ⟨hne, hc⟩ := (hL m hm n hn).mp hmn
        exact eo_exchange_step ht htT hBT ((hS m).mp hm) ((hS n).mp hn) hne hc
          (htriple m hm).2 (htriple n hn).2 hmb hnb)
      (by
        intro q hq
        refine le_trans (Finset.card_le_card ?_) (hcap q hq)
        intro m hm
        simp only [Finset.mem_filter] at hm ⊢
        exact hm)
      hSn (by first | exact hwalk L hL | exact hwalk L hLC) with h | h
  · exact ⟨A, B, Or.inl ⟨rfl, rfl⟩, h.1, h.2⟩
  · exact ⟨B, A, Or.inr ⟨rfl, rfl⟩, h.1, h.2⟩

end PaperFour.ExchangeOwnersFromSideLinkages

#print axioms PaperFour.ExchangeOwnersFromSideLinkages.exchange_owners_from_side_linkages
