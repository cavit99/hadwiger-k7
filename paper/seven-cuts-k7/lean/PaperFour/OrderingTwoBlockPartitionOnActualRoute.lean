import PaperFour.OrderingNormalizedOwnedActualSplit
import PaperFour.OrderingDistinctEndRisksOrSafeSplit
import PaperFour.OrderingReroutedTwoComponentProfiles
import PaperFour.OrderingSafeOwnedSplitGlue
import PaperFour.OrderingWalkSplitProtectsOneResidual
import PaperFour.IntervalSwap

namespace PaperFour.OrderingTwoBlockPartitionOnActualRoute
open C21 C21.Graph Finset
open scoped Classical
private noncomputable def orderingResidual {V : Type*} (G : SimpleGraph V)
    (N : Finset V) (u : V) : Finset V :=
  N.filter (fun w => Within G (fun v => v ∈ N) u w)

private theorem mem_orderingResidual {V : Type*} {G : SimpleGraph V}
    {N : Finset V} {u w : V} :
    w ∈ orderingResidual G N u ↔ w ∈ N ∧ Within G (fun v => v ∈ N) u w := by
  simp only [orderingResidual, Finset.mem_filter]

private theorem orderingResidual_eq_of_mem {V : Type*} {G : SimpleGraph V}
    {N : Finset V} {u v : V} (hv : v ∈ orderingResidual G N u) :
    orderingResidual G N u = orderingResidual G N v := by
  have huv := (mem_orderingResidual.mp hv).2
  ext w
  simp only [mem_orderingResidual]
  exact ⟨fun ⟨hw, huw⟩ => ⟨hw, huv.reverse.trans huw⟩,
    fun ⟨hw, hvw⟩ => ⟨hw, huv.trans hvw⟩⟩

private theorem ordering_two_block_paint (G : Graph)
    (D R L X U : Finset (Fin G.n)) (p q z t u v : Fin G.n)
    (f : Fin G.n → Fin 6) :
    let C := orderingResidual G.graph (D \ (R ∪ L))
    let E := orderingResidual G.graph (D \ (X ∪ L))
    let proper := fun g : Fin G.n → Fin 6 =>
      ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b
    let rev := ∃ e : Fin G.n → Fin 6,
      proper e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧
        ∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)
    R ∪ L ⊆ D → U ⊆ D → z ∈ D → U.card = 3 →
    (X = R ∨ (U.image C).card = 3) →
    E u ≠ E v → U ⊆ E u ∪ E v →
    proper f → f p = 1 → f q = 1 → f z = 2 → f t = 3 →
    (∀ w ∈ U, f w = 0) →
    (∀ w ∈ R, f w = 1 ∨ f w = 4) →
    (∀ w ∈ L, f w = 2 ∨ f w = 3) →
    ∃ d : Fin G.n → Fin 6,
      proper d ∧ (d p = 1 ∧ d q = 1 ∧ d z = 2 ∧ d t = 3) ∧
      (∀ w ∈ U ∩ E u, d w = 0) ∧ (∀ w ∈ U ∩ E v, d w = 5) ∧
      (rev → ∃ e : Fin G.n → Fin 6,
        proper e ∧ e p = 1 ∧ e q = 1 ∧ e z = 2 ∧ e t = 1 ∧
          ∀ w ∈ U, e w = d w) := by
  intro C E proper rev hQD hUD hzD hcard hroute hne hcover
    hf hp hq hz ht hzero hR hL
  let Q := R ∪ L
  let P := U.filter (fun w => w ∈ E v)
  let H := P.biUnion C
  have hfQ (w) (hw : w ∈ Q) : f w = 1 ∨ f w = 2 ∨ f w = 3 ∨ f w = 4 := by
    rcases Finset.mem_union.mp hw with hwR | hwL
    · rcases hR w hwR with h | h <;> simp [h]
    · rcases hL w hwL with h | h <;> simp [h]
  have hUN (w) (hw : w ∈ U) : w ∈ D \ Q := by
    refine Finset.mem_sdiff.mpr ⟨hUD hw, ?_⟩
    intro hwQ
    have h := hfQ w hwQ
    rw [hzero w hw] at h
    simp at h
  have hHsub : H ⊆ D \ Q := by
    intro w hw
    obtain ⟨x, _, hxw⟩ := Finset.mem_biUnion.mp hw
    exact (mem_orderingResidual.mp hxw).1
  have hclosed : ∀ a ∈ H, ∀ b ∈ D \ Q, G.graph.Adj a b → b ∈ H := by
    intro a ha b hb hab
    obtain ⟨x, hx, hxa⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr
      ⟨x, hx, mem_orderingResidual.mpr
        ⟨hb, Within.step (mem_orderingResidual.mp hxa).2 hab hb⟩⟩
  have hH (w) (hw : w ∈ U) : w ∈ H ↔ w ∈ E v := by
    constructor
    · intro hwH
      obtain ⟨x, hx, hxw⟩ := Finset.mem_biUnion.mp hwH
      have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
      have hxE : x ∈ E v := (Finset.mem_filter.mp hx).2
      rcases hroute with hXR | hC
      · have hCE : C = E := by
          dsimp [C, E]
          rw [hXR]
        have hEq : E v = E x := orderingResidual_eq_of_mem hxE
        rw [hCE] at hxw
        simpa only [hEq] using hxw
      · have hEq : C x = C w := orderingResidual_eq_of_mem hxw
        by_cases hxw' : x = w
        · simpa only [hxw'] using hxE
        · exfalso
          have himage : (U.erase x).image C = U.image C := by
            ext c
            constructor
            · intro hc
              obtain ⟨y, hy, hcy⟩ := Finset.mem_image.mp hc
              exact Finset.mem_image.mpr ⟨y, (Finset.mem_erase.mp hy).2, hcy⟩
            · intro hc
              obtain ⟨y, hy, hcy⟩ := Finset.mem_image.mp hc
              by_cases hyx : y = x
              · refine Finset.mem_image.mpr
                  ⟨w, Finset.mem_erase.mpr ⟨Ne.symm hxw', hw⟩, ?_⟩
                rwa [hyx, hEq] at hcy
              · exact Finset.mem_image.mpr
                  ⟨y, Finset.mem_erase.mpr ⟨hyx, hy⟩, hcy⟩
          have hle : ((U.erase x).image C).card ≤ (U.erase x).card :=
            Finset.card_image_le
          rw [himage, hC, Finset.card_erase_of_mem hxU, hcard] at hle
          omega
    · intro hwE
      have hwN := hUN w hw
      exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hwE⟩,
        mem_orderingResidual.mpr ⟨hwN, Within.refl hwN⟩⟩
  have paint (g : Fin G.n → Fin 6) (hg : proper g)
      (hgQ : ∀ w ∈ Q, g w = 1 ∨ g w = 2 ∨ g w = 3 ∨ g w = 4)
      (hgU : ∀ w ∈ U, g w = 0) :
      ∃ k : Fin G.n → Fin 6, proper k ∧
        (∀ w, g w ≠ 0 → g w ≠ 5 → k w = g w) ∧
        (∀ w ∈ U ∩ E u, k w = 0) ∧ (∀ w ∈ U ∩ E v, k w = 5) := by
    have havoid (w) (hw : w ∈ Q) : g w ≠ 0 ∧ g w ≠ 5 := by
      rcases hgQ w hw with h | h | h | h <;> rw [h] <;> decide
    obtain ⟨k, hk, hswap, hout, hkeep⟩ :=
      IntervalSwap.interval_swap G D H Q g 0 5 hHsub hclosed havoid hg
    refine ⟨k, hk, hkeep, ?_, ?_⟩
    · intro w hw
      obtain ⟨hwU, hwu⟩ := Finset.mem_inter.mp hw
      have hequ : E u = E w := orderingResidual_eq_of_mem hwu
      have hwH : w ∉ H := by
        intro hwH
        have heqv : E v = E w := orderingResidual_eq_of_mem ((hH w hwU).mp hwH)
        exact hne (hequ.trans heqv.symm)
      exact (hout w hwH).trans (hgU w hwU)
    · intro w hw
      obtain ⟨hwU, hwv⟩ := Finset.mem_inter.mp hw
      rw [hswap w ((hH w hwU).mpr hwv), hgU w hwU] <;> decide
  have keep {g k : Fin G.n → Fin 6}
      (hk : ∀ w, g w ≠ 0 → g w ≠ 5 → k w = g w)
      {w : Fin G.n} {i : Fin 6} (hi : g w = i) (hi0 : i ≠ 0) (hi5 : i ≠ 5) :
      k w = i :=
    (hk w (by simpa only [hi] using hi0) (by simpa only [hi] using hi5)).trans hi
  obtain ⟨d, hd, hdkeep, hdu, hdv⟩ := paint f hf hfQ hzero
  refine ⟨d, hd, ⟨keep hdkeep hp (by decide) (by decide),
    keep hdkeep hq (by decide) (by decide), keep hdkeep hz (by decide) (by decide),
    keep hdkeep ht (by decide) (by decide)⟩, hdu, hdv, ?_⟩
  rintro ⟨e, he, hep, heq, het, heval⟩
  have hez : e z = 2 := by
    rcases heval z hzD with h | h
    · exact h.trans hz
    · rw [h, hz] <;> decide
  have heQ (w) (hw : w ∈ Q) : e w = 1 ∨ e w = 2 ∨ e w = 3 ∨ e w = 4 := by
    rcases heval w (hQD hw) with h | h
    · simpa only [h] using hfQ w hw
    · rcases hfQ w hw with hf' | hf' | hf' | hf' <;> rw [h, hf'] <;> decide
  have heU (w) (hw : w ∈ U) : e w = 0 := by
    rcases heval w (hUD hw) with h | h
    · exact h.trans (hzero w hw)
    · rw [h, hzero w hw] <;> decide
  obtain ⟨k, hk, hkkeep, hku, hkv⟩ := paint e he heQ heU
  refine ⟨k, hk, keep hkkeep hep (by decide) (by decide),
    keep hkkeep heq (by decide) (by decide), keep hkkeep hez (by decide) (by decide),
    keep hkkeep het (by decide) (by decide), ?_⟩
  intro w hw
  rcases Finset.mem_union.mp (hcover hw) with hwu | hwv
  · have hi : w ∈ U ∩ E u := Finset.mem_inter.mpr ⟨hw, hwu⟩
    exact (hku w hi).trans (hdu w hi).symm
  · have hi : w ∈ U ∩ E v := Finset.mem_inter.mpr ⟨hw, hwv⟩
    exact (hkv w hi).trans (hdv w hi).symm
private theorem ordering_actual_route_split_profiles (G : Graph)
    (T A B U X L : Finset (Fin G.n)) (p q z t : Fin G.n)
    (f : Fin G.n → Fin 6) :
    let D := A ∪ T
    let E := orderingResidual G.graph (D \ (X ∪ L))
    let proper := fun (F : Finset (Fin G.n)) (g : Fin G.n → Fin 6) =>
      ∀ a b : Fin G.n, a ∈ F ∪ T → b ∈ F ∪ T → G.graph.Adj a b → g a ≠ g b
    let conn := fun (F : Finset (Fin G.n)) =>
      ∀ a b : Fin G.n, a ∈ F → b ∈ F → Within G.graph (fun w => w ∈ F) a b
    let touch := fun (F H : Finset (Fin G.n)) =>
      ∃ a b : Fin G.n, a ∈ F ∧ b ∈ H ∧ G.graph.Adj a b
    let rev := ∃ e : Fin G.n → Fin 6,
      proper A e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧
        ∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)
    let split := fun (J K : Finset (Fin G.n)) =>
      J ∪ K = L ∧ Disjoint J K ∧ z ∈ J ∧ t ∈ K ∧ conn J ∧ conn K ∧ touch J K
    let pres := fun (J K : Finset (Fin G.n)) (g : Fin G.n → Fin 6) =>
      proper B g ∧ g p = 1 ∧ g q = 1 ∧ g z = 2 ∧
        (g t = 3 ∨ g t = 1 ∧ rev) ∧
        (∀ u v, u ∈ U → v ∈ U → E u = E v → g u = g v) ∧
        ∀ u ∈ U, (g u = 1 → ¬touch (E u) X) ∧
          (g u = 2 → ¬touch (E u) J) ∧ (g u = g t → ¬touch (E u) K)
    SevenColour.CriticalAt 6 G → A.Nonempty → B.Nonempty → G.Separated A B →
    (∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B) →
    [p, q, z, t].Nodup → T = U ∪ {p, q, z, t} → Disjoint U {p, q, z, t} →
    U.card = 3 → proper A f → (∀ u ∈ U, f u = 0) →
    f p = 1 → f q = 1 → f z = 2 → f t = 3 →
    X ⊆ D \ L → L ⊆ D → X ∩ T = {p, q} → L ∩ T = {z, t} →
    conn X → touch {z} {p, q} → (touch {t} {p, q} ∨ rev) →
    ∀ J K : Finset (Fin G.n), split J K → ∃ g, pres J K g := by
  intro D E proper conn touch rev split pres
    hcrit hA hB hsep hT hnod hTU hUdis hcard hf hzero hp hq hz ht
    hX hL hXT hLT hconnX hzp htp J K hsplit
  obtain ⟨hJK, hdJK, hzJ, htK, hcJ, hcK, htJK⟩ := hsplit
  have hJL : J ⊆ L := by
    intro w hw
    rw [← hJK]
    exact Finset.mem_union.mpr (Or.inl hw)
  have hKL : K ⊆ L := by
    intro w hw
    rw [← hJK]
    exact Finset.mem_union.mpr (Or.inr hw)
  have owned (F : Finset (Fin G.n)) (a b : Fin G.n)
      (hends : L ∩ T = {a, b}) (hFL : F ⊆ L)
      (ha : a ∈ F) (hb : b ∉ F) : F ∩ T = {a} := by
    ext w
    constructor
    · intro hw
      obtain ⟨hwF, hwT⟩ := Finset.mem_inter.mp hw
      have hwEnds : w ∈ ({a, b} : Finset (Fin G.n)) := by
        rw [← hends]
        exact Finset.mem_inter.mpr ⟨hFL hwF, hwT⟩
      rcases (Finset.mem_insert.mp hwEnds) with h | h
      · exact Finset.mem_singleton.mpr h
      · have heq := Finset.mem_singleton.mp h
        rw [heq] at hwF
        exact (hb hwF).elim
    · intro hw
      have heq := Finset.mem_singleton.mp hw
      rw [heq]
      refine Finset.mem_inter.mpr ⟨ha, ?_⟩
      have haLT : a ∈ L ∩ T := by rw [hends]; simp
      exact (Finset.mem_inter.mp haLT).2
  have hJT : J ∩ T = {z} :=
    owned J z t hLT hJL hzJ (fun h => Finset.disjoint_left.mp hdJK h htK)
  have hLT' : L ∩ T = {t, z} := by
    rw [hLT]
    ext w
    simp [or_comm]
  have hKT : K ∩ T = {t} :=
    owned K t z hLT' hKL htK (fun h => Finset.disjoint_left.mp hdJK hzJ h)
  have hdX : Disjoint X (J ∪ K) := by
    rw [hJK]
    exact Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp (hX ha)).2 hb)
  have hsub : X ∪ J ∪ K ⊆ D := by
    rw [Finset.union_assoc, hJK]
    intro w hw
    rcases Finset.mem_union.mp hw with hwX | hwL
    · exact (Finset.mem_sdiff.mp (hX hwX)).1
    · exact hL hwL
  have h := OrderingNormalizedOwnedActualSplit.ordering_normalized_owned_actual_split
    G T A B U X J K p q z t f hcrit hA hB hsep hT hnod hTU hUdis hcard
    hf hzero hp hq hz ht hsub hXT hJT hKT hdX hdJK hconnX hcJ hcK htJK hzp htp
  simpa only [pres, proper, touch, rev, E, orderingResidual, Finset.union_assoc, hJK] using h
private theorem ordering_two_block_cover_and_cross (G : Graph)
    (T U N : Finset (Fin G.n)) (z t u v : Fin G.n) :
    let E := orderingResidual G.graph N
    let touch := fun (F H : Finset (Fin G.n)) =>
      ∃ a b : Fin G.n, a ∈ F ∧ b ∈ H ∧ G.graph.Adj a b
    U ⊆ N → U ⊆ T → U.card = 3 →
    (∀ a ∈ U, ∀ b ∈ U, ¬G.graph.Adj a b) →
    (∀ I : Finset (Fin G.n), I ⊆ T →
      G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) →
    z ∈ T → t ∈ T → z ∉ U → t ∉ U →
    u ∈ U → v ∈ U → E u ≠ E v → (U.image E).card ≤ 2 →
    ¬touch (E u) {z} → ¬touch (E v) {t} →
    U ⊆ E u ∪ E v ∧ touch (E u) {t} ∧ touch (E v) {z} := by
  intro E touch hUN hUT hcard hUind hind hzT htT hzU htU hu hv hne htwo
    huz hvt
  have hcover : U ⊆ E u ∪ E v := by
    intro w hw
    have hself : w ∈ E w :=
      mem_orderingResidual.mpr ⟨hUN hw, Within.refl (hUN hw)⟩
    by_cases hwu : E w = E u
    · exact Finset.mem_union.mpr (Or.inl (hwu ▸ hself))
    by_cases hwv : E w = E v
    · exact Finset.mem_union.mpr (Or.inr (hwv ▸ hself))
    exfalso
    have hsub : ({E u, E v, E w} : Finset (Finset (Fin G.n))) ⊆ U.image E := by
      intro F hF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with h | h | h
      · exact Finset.mem_image.mpr ⟨u, hu, h.symm⟩
      · exact Finset.mem_image.mpr ⟨v, hv, h.symm⟩
      · exact Finset.mem_image.mpr ⟨w, hw, h.symm⟩
    have hnu : E u ∉ ({E v, E w} : Finset (Finset (Fin G.n))) := by
      simp [hne, Ne.symm hwu]
    have hnv : E v ∉ ({E w} : Finset (Finset (Fin G.n))) := by
      simp [Ne.symm hwv]
    have hthree : ({E u, E v, E w} : Finset (Finset (Fin G.n))).card = 3 := by
      rw [Finset.card_insert_of_notMem hnu, Finset.card_insert_of_notMem hnv,
        Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [hthree] at hle
    omega
  have hdom (x : Fin G.n) (hxT : x ∈ T) (hxU : x ∉ U) :
      ∃ a ∈ U, G.graph.Adj a x := by
    by_contra h
    have hno (a : Fin G.n) (ha : a ∈ U) : ¬G.graph.Adj a x :=
      fun e => h ⟨a, ha, e⟩
    have hsub : insert x U ⊆ T := by
      intro a ha
      rcases Finset.mem_insert.mp ha with heq | ha
      · exact heq.symm ▸ hxT
      · exact hUT ha
    have hi : G.graph.IsIndepSet (↑(insert x U) : Set (Fin G.n)) := by
      intro a ha b hb hab e
      change a ∈ insert x U at ha
      change b ∈ insert x U at hb
      rcases Finset.mem_insert.mp ha with ha | ha
      · rcases Finset.mem_insert.mp hb with hb | hb
        · exact hab (ha.trans hb.symm)
        · rw [ha] at e
          exact hno b hb e.symm
      · rcases Finset.mem_insert.mp hb with hb | hb
        · rw [hb] at e
          exact hno a ha e
        · exact hUind a ha b hb e
    have hle := hind (insert x U) hsub hi
    rw [Finset.card_insert_of_notMem hxU, hcard] at hle
    omega
  obtain ⟨a, ha, haz⟩ := hdom z hzT hzU
  obtain ⟨b, hb, hbt⟩ := hdom t htT htU
  have haV : a ∈ E v := by
    rcases Finset.mem_union.mp (hcover ha) with haU | haV
    · exact (huz ⟨a, z, haU, Finset.mem_singleton.mpr rfl, haz⟩).elim
    · exact haV
  have hbU : b ∈ E u := by
    rcases Finset.mem_union.mp (hcover hb) with hbU | hbV
    · exact hbU
    · exact (hvt ⟨b, t, hbV, Finset.mem_singleton.mpr rfl, hbt⟩).elim
  exact ⟨hcover, ⟨b, t, hbU, Finset.mem_singleton.mpr rfl, hbt⟩,
    ⟨a, z, haV, Finset.mem_singleton.mpr rfl, haz⟩⟩
private theorem ordering_walk_within_support {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s t : V} (l : G.Walk s t) :
    ∀ w ∈ l.support.toFinset, Within G (fun a => a ∈ l.support.toFinset) s w := by
  induction l with
  | nil =>
      intro w hw
      obtain rfl : w = _ := by simpa using hw
      exact Within.refl (by simp)
  | @cons a b c e p ih =>
      have hs : (SimpleGraph.Walk.cons e p).support.toFinset =
          insert a p.support.toFinset := by simp
      have hsub : p.support.toFinset ⊆ (SimpleGraph.Walk.cons e p).support.toFinset := by
        intro w hw
        rw [hs]
        exact Finset.mem_insert.mpr (Or.inr hw)
      intro w hw
      have ha : a ∈ (SimpleGraph.Walk.cons e p).support.toFinset := by simp [hs]
      have hb : b ∈ p.support.toFinset := by simp
      rw [hs] at hw
      rcases Finset.mem_insert.mp hw with h | h
      · rw [h]
        exact Within.refl ha
      · exact (Within.step (Within.refl ha) e (hsub hb)).trans
          ((ih w h).mono (fun _ hx => hsub hx))

private def orderingPathSplit {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] (L : Finset V) (z t : V) (J K : Finset V) : Prop :=
  J ∪ K = L ∧ Disjoint J K ∧ z ∈ J ∧ t ∈ K ∧
    (∀ a b, a ∈ J → b ∈ J → Within G (fun w => w ∈ J) a b) ∧
    (∀ a b, a ∈ K → b ∈ K → Within G (fun w => w ∈ K) a b) ∧
    ∃ a b, a ∈ J ∧ b ∈ K ∧ G.Adj a b

private theorem ordering_walk_first_split {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {z t : V} (l : G.Walk z t) (hne : z ≠ t)
    (hl : l.IsPath) :
    orderingPathSplit G l.support.toFinset z t {z} (l.support.toFinset.erase z) := by
  cases l with
  | nil => exact (hne rfl).elim
  | @cons a b c e p =>
      have hnod : (SimpleGraph.Walk.cons e p).support.Nodup := by
        first
        | exact hl
        | exact hl.support_nodup
        | exact hl.nodup_support
        | simpa [SimpleGraph.Walk.IsPath] using hl
      have hnz : z ∉ p.support.toFinset := by
        have h : (z :: p.support).Nodup := hnod
        simpa using (List.nodup_cons.mp h).1
      have hs : (SimpleGraph.Walk.cons e p).support.toFinset =
          insert z p.support.toFinset := by simp
      have he : (insert z p.support.toFinset).erase z = p.support.toFinset := by
        ext w
        simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hne', hw⟩ => hw.resolve_left hne',
          fun hw => ⟨fun h => hnz (h ▸ hw), Or.inr hw⟩⟩
      rw [hs, he]
      refine ⟨?_, ?_, by simp, by simp, ?_, ?_, ⟨z, b, by simp, by simp, e⟩⟩
      · ext w
        simp
      · exact Finset.disjoint_left.mpr (fun w hw hw' => by
          rw [Finset.mem_singleton.mp hw] at hw'
          exact hnz hw')
      · intro x y hx hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        exact Within.refl (by simp)
      · intro x y hx hy
        exact (ordering_walk_within_support p x hx).reverse.trans
          (ordering_walk_within_support p y hy)
private theorem ordering_walk_extreme_splits {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {z t : V} (l : G.Walk z t) (hne : z ≠ t)
    (hl : l.IsPath) :
    let L := l.support.toFinset
    orderingPathSplit G L z t {z} (L.erase z) ∧
      orderingPathSplit G L z t (L.erase t) {t} := by
  dsimp only
  refine ⟨ordering_walk_first_split l hne hl, ?_⟩
  have hr : l.reverse.IsPath := by
    first
    | exact hl.reverse
    | exact (SimpleGraph.Walk.isPath_reverse_iff).mpr hl
    | simpa [SimpleGraph.Walk.IsPath] using hl
  have hs : l.reverse.support.toFinset = l.support.toFinset := by
    ext w
    simp [SimpleGraph.Walk.support_reverse]
  have h := ordering_walk_first_split l.reverse (Ne.symm hne) hr
  rw [hs] at h
  obtain ⟨hu, hd, ht, hz, hct, hcz, a, b, ha, hb, hab⟩ := h
  exact ⟨(Finset.union_comm _ _).trans hu, hd.symm, hz, ht, hcz, hct,
    ⟨b, a, hb, ha, hab.symm⟩⟩
private theorem ordering_repaint_residual (G : Graph)
    (D Q U : Finset (Fin G.n)) (f g : Fin G.n → Fin 6) :
    let N := D \ Q
    let E := orderingResidual G.graph N
    let proper := fun k : Fin G.n → Fin 6 =>
      ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → k x ≠ k y
    U ⊆ N → proper f → (∀ u ∈ U, f u = 0) →
    (∀ y ∈ Q, f y ≠ 0) →
    (∀ u v, u ∈ U → v ∈ U → E u = E v → g u = g v) →
    (∀ u ∈ U, ∀ x ∈ E u, ∀ y ∈ D, y ∈ Q → G.graph.Adj x y → f y ≠ g u) →
    ∃ d : Fin G.n → Fin 6,
      proper d ∧ (∀ u ∈ U, d u = g u) ∧ (∀ y ∈ Q, d y = f y) := by
  classical
  intro N E proper hU hf hzero hQ hconst hsafe
  let active := fun x => ∃ u ∈ U, x ∈ E u
  let root := fun x (h : active x) => Classical.choose h
  have hroot (x) (h : active x) : root x h ∈ U ∧ x ∈ E (root x h) :=
    Classical.choose_spec h
  let d := fun x =>
    if h : active x then Equiv.swap (0 : Fin 6) (g (root x h)) (f x) else f x
  have hon (x) (h : active x) :
      d x = Equiv.swap (0 : Fin 6) (g (root x h)) (f x) := by
    simp only [d, dif_pos h]
  have hoff (x) (h : ¬active x) : d x = f x := by
    simp only [d, dif_neg h]
  have extend (u x y) (hx : x ∈ E u) (hy : y ∈ N) (e : G.graph.Adj x y) :
      y ∈ E u :=
    mem_orderingResidual.mpr ⟨hy, Within.step (mem_orderingResidual.mp hx).2 e hy⟩
  have same (u v x) (hux : x ∈ E u) (hvx : x ∈ E v) : E u = E v := by
    have hu : E u = E x := orderingResidual_eq_of_mem hux
    have hv : E v = E x := orderingResidual_eq_of_mem hvx
    exact hu.trans hv.symm
  have mixed (x y) (hxD : x ∈ D) (hyD : y ∈ D) (e : G.graph.Adj x y)
      (hx : active x) (hy : ¬active y) : d x ≠ d y := by
    have hyQ : y ∈ Q := by
      by_contra hyQ
      have hyN : y ∈ N := Finset.mem_sdiff.mpr ⟨hyD, hyQ⟩
      exact hy ⟨root x hx, (hroot x hx).1, extend _ _ _ (hroot x hx).2 hyN e⟩
    have hfix : Equiv.swap (0 : Fin 6) (g (root x hx)) (f y) = f y :=
      Equiv.swap_apply_of_ne_of_ne (hQ y hyQ)
        (hsafe _ (hroot x hx).1 x (hroot x hx).2 y hyD hyQ e)
    rw [hon x hx, hoff y hy, ← hfix]
    exact fun h => hf x hxD y hyD e ((Equiv.swap _ _).injective h)
  refine ⟨d, ?_, ?_, ?_⟩
  · intro x hxD y hyD e
    by_cases hx : active x
    · by_cases hy : active y
      · have hyN : y ∈ N := (mem_orderingResidual.mp (hroot y hy).2).1
        have hyx := extend _ _ _ (hroot x hx).2 hyN e
        have hc := hconst _ _ (hroot x hx).1 (hroot y hy).1
          (same _ _ y hyx (hroot y hy).2)
        rw [hon x hx, hon y hy, hc]
        exact fun h => hf x hxD y hyD e ((Equiv.swap _ _).injective h)
      · exact mixed x y hxD hyD e hx hy
    · by_cases hy : active y
      · exact Ne.symm (mixed y x hyD hxD e.symm hy hx)
      · rw [hoff x hx, hoff y hy]
        exact hf x hxD y hyD e
  · intro u hu
    have hself : u ∈ E u := mem_orderingResidual.mpr ⟨hU hu, Within.refl (hU hu)⟩
    have ha : active u := ⟨u, hu, hself⟩
    have hc := hconst _ _ (hroot u ha).1 hu (same _ _ u (hroot u ha).2 hself)
    rw [hon u ha, hzero u hu, Equiv.swap_apply_left, hc]
  · intro y hy
    apply hoff
    rintro ⟨u, _, huy⟩
    exact (Finset.mem_sdiff.mp (mem_orderingResidual.mp huy).1).2 hy
private theorem ordering_safe_profile_matching (G : Graph)
    (D Q U T : Finset (Fin G.n)) (K : Finset (Fin 6)) (f g : Fin G.n → Fin 6) :
    let N := D \ Q
    let E := orderingResidual G.graph N
    let proper := fun k : Fin G.n → Fin 6 =>
      ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → k x ≠ k y
    U ⊆ N → T ⊆ U ∪ Q → proper f → (∀ u ∈ U, f u = 0) →
    (∀ y ∈ Q, f y ≠ 0 ∧ f y ≠ 5) → (0 : Fin 6) ∉ K → (5 : Fin 6) ∉ K →
    (∀ y ∈ T, y ∈ Q → f y = g y ∧ g y ∈ K) →
    (U.image g).card ≤ 2 →
    (∀ u v, u ∈ U → v ∈ U → E u = E v → g u = g v) →
    (∀ u ∈ U, ∀ x ∈ E u, ∀ y ∈ D, y ∈ Q →
      G.graph.Adj x y → g u ∈ K → f y ≠ g u) →
    ∃ d : Fin G.n → Fin 6, proper d ∧
      ∀ a ∈ T, ∀ b ∈ T, (d a = d b ↔ g a = g b) := by
  classical
  intro N E proper hU hT hf hzero hQ hK0 hK5 hanchor htwo hconst hsafe
  let H := U.image g
  let P := ∃ i ∈ H, i ∉ K
  let i : Fin 6 := if h : P then Classical.choose h else 0
  let r := fun c : Fin 6 => if c ∈ K then c else if c = i then 0 else 5
  have hfix (c) (hc : c ∈ K) : r c = c := if_pos hc
  have hr0 (c) (hc : c ∉ K) (h : c = i) : r c = 0 := by
    simp only [r, if_neg hc, if_pos h]
  have hr5 (c) (hc : c ∉ K) (h : c ≠ i) : r c = 5 := by
    simp only [r, if_neg hc, if_neg h]
  have hfresh (c) (hc : c ∉ K) : r c = 0 ∨ r c = 5 := by
    by_cases h : c = i
    · exact Or.inl (hr0 c hc h)
    · exact Or.inr (hr5 c hc h)
  have hout (c) (hc : c ∉ K) : r c ∉ K := by
    rcases hfresh c hc with h | h
    · simpa only [h] using hK0
    · simpa only [h] using hK5
  have hinj (a b) (ha : a ∈ H ∪ K) (hb : b ∈ H ∪ K) (he : r a = r b) : a = b := by
    by_cases haK : a ∈ K
    · by_cases hbK : b ∈ K
      · simpa only [hfix a haK, hfix b hbK] using he
      · have h : r b ∈ K := by
          rw [← he, hfix a haK]
          exact haK
        exact (hout b hbK h).elim
    by_cases hbK : b ∈ K
    · have h : r a ∈ K := by
        rw [he, hfix b hbK]
        exact hbK
      exact (hout a haK h).elim
    have haH : a ∈ H := (Finset.mem_union.mp ha).resolve_right haK
    have hbH : b ∈ H := (Finset.mem_union.mp hb).resolve_right hbK
    have hP : P := ⟨a, haH, haK⟩
    have hiH : i ∈ H := by
      change (if h : P then Classical.choose h else 0) ∈ H
      rw [dif_pos hP]
      exact (Classical.choose_spec hP).1
    by_cases hai : a = i
    · by_cases hbi : b = i
      · exact hai.trans hbi.symm
      · rw [hr0 a haK hai, hr5 b hbK hbi] at he
        exact ((by decide : (0 : Fin 6) ≠ 5) he).elim
    by_cases hbi : b = i
    · rw [hr5 a haK hai, hr0 b hbK hbi] at he
      exact ((by decide : (5 : Fin 6) ≠ 0) he).elim
    by_contra hab
    have hsub : ({a, b, i} : Finset (Fin 6)) ⊆ H := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with h | h | h
      · exact h.symm ▸ haH
      · exact h.symm ▸ hbH
      · exact h.symm ▸ hiH
    have hna : a ∉ ({b, i} : Finset (Fin 6)) := by simp [hab, hai]
    have hnb : b ∉ ({i} : Finset (Fin 6)) := by simp [hbi]
    have hthree : ({a, b, i} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem hna, Finset.card_insert_of_notMem hnb,
        Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [hthree] at hle
    change H.card ≤ 2 at htwo
    omega
  have hsafe' (u) (hu : u ∈ U) (x) (hx : x ∈ E u) (y) (hy : y ∈ D)
      (hyQ : y ∈ Q) (e : G.graph.Adj x y) : f y ≠ r (g u) := by
    by_cases h : g u ∈ K
    · rw [hfix _ h]
      exact hsafe u hu x hx y hy hyQ e h
    · rcases hfresh _ h with h' | h'
      · rw [h']
        exact (hQ y hyQ).1
      · rw [h']
        exact (hQ y hyQ).2
  obtain ⟨d, hd, hdU, hdQ⟩ :=
    ordering_repaint_residual G D Q U f (fun u => r (g u)) hU hf hzero
      (fun y hy => (hQ y hy).1)
      (fun u v hu hv he => congrArg r (hconst u v hu hv he)) hsafe'
  have hmatch (a) (ha : a ∈ T) : d a = r (g a) ∧ g a ∈ H ∪ K := by
    rcases Finset.mem_union.mp (hT ha) with haU | haQ
    · exact ⟨hdU a haU, Finset.mem_union.mpr
        (Or.inl (Finset.mem_image.mpr ⟨a, haU, rfl⟩))⟩
    · obtain ⟨hag, haK⟩ := hanchor a ha haQ
      exact ⟨(hdQ a haQ).trans (hag.trans (hfix _ haK).symm),
        Finset.mem_union.mpr (Or.inr haK)⟩
  refine ⟨d, hd, ?_⟩
  intro a ha b hb
  obtain ⟨hda, hga⟩ := hmatch a ha
  obtain ⟨hdb, hgb⟩ := hmatch b hb
  rw [hda, hdb]
  exact ⟨hinj _ _ hga hgb, congrArg r⟩
private theorem ordering_original_safe_glue (G : Graph)
    (A B T U R L : Finset (Fin G.n)) (p q z t : Fin G.n) (f g : Fin G.n → Fin 6) :
    let D := A ∪ T
    let Q := R ∪ L
    let E := orderingResidual G.graph (D \ Q)
    let proper := fun (F : Finset (Fin G.n)) (k : Fin G.n → Fin 6) =>
      ∀ a b : Fin G.n, a ∈ F ∪ T → b ∈ F ∪ T → G.graph.Adj a b → k a ≠ k b
    let rev := ∃ e : Fin G.n → Fin 6,
      proper A e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧
        ∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)
    G.Separated A B → (∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B) →
    T = U ∪ {p, q, z, t} → Disjoint U {p, q, z, t} →
    p ≠ q → p ≠ t → q ≠ t →
    (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) →
      I.card ≤ 3) →
    U ⊆ D \ Q → Q ⊆ D → {p, q, z, t} ⊆ Q → (U.image E).card ≤ 2 →
    proper A f → f p = 1 → f q = 1 → f z = 2 → f t = 3 →
    (∀ u ∈ U, f u = 0) →
    (∀ w ∈ R, f w = 1 ∨ f w = 4) → (∀ w ∈ L, f w = 2 ∨ f w = 3) →
    proper B g → g p = 1 → g q = 1 → g z = 2 → (g t = 3 ∨ g t = 1 ∧ rev) →
    (∀ u v, u ∈ U → v ∈ U → E u = E v → g u = g v) →
    (∀ u ∈ U, ∀ x ∈ E u, ∀ y ∈ R, G.graph.Adj x y → g u ≠ 1) →
    (∀ u ∈ U, ∀ x ∈ E u, ∀ y ∈ L, G.graph.Adj x y →
      (g u = 2 → f y ≠ 2) ∧ (g t = 3 → g u = 3 → f y ≠ 3)) →
    G.graph.Colorable 6 := by
  classical
  intro D Q E proper rev hsep hT hTU hdis hpq hpt hqt hind hU hQD hWQ htwo
    hf hp hq hz ht hzero hR hL hg hgp hgq hgz hgt hconst hsafeR hsafeL
  have hWT : ({p, q, z, t} : Finset (Fin G.n)) ⊆ T := by
    rw [hTU]
    exact fun _ hw => Finset.mem_union.mpr (Or.inr hw)
  have hzD : z ∈ D := hQD (hWQ (by simp))
  have hTQ : T ⊆ U ∪ Q := by
    intro w hw
    rw [hTU] at hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact Finset.mem_union.mpr (Or.inl hw)
    · exact Finset.mem_union.mpr (Or.inr (hWQ hw))
  have hcolors (y) (hy : y ∈ Q) : f y = 1 ∨ f y = 2 ∨ f y = 3 ∨ f y = 4 := by
    rcases Finset.mem_union.mp hy with hy | hy
    · rcases hR y hy with h | h <;> simp [h]
    · rcases hL y hy with h | h <;> simp [h]
  let F := fun S : Finset (Fin G.n) =>
    if h : ∃ u ∈ U, E u = S then g (Classical.choose h) else 0
  have hF (u) (hu : u ∈ U) : F (E u) = g u := by
    have h : ∃ v ∈ U, E v = E u := ⟨u, hu, rfl⟩
    change (if h' : ∃ v ∈ U, E v = E u then g (Classical.choose h') else 0) = g u
    rw [dif_pos h]
    exact hconst _ u (Classical.choose_spec h).1 hu (Classical.choose_spec h).2
  have hgTwo : (U.image g).card ≤ 2 := by
    have hsub : U.image g ⊆ (U.image E).image F := by
      intro c hc
      obtain ⟨u, hu, huc⟩ := Finset.mem_image.mp hc
      exact Finset.mem_image.mpr
        ⟨E u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, (hF u hu).trans huc⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans htwo)
  have merged (hgt1 : g t = 1) (u) (hu : u ∈ U) : g u ≠ 1 := by
    intro hgu
    let I : Finset (Fin G.n) := {u, p, q, t}
    have hsub : I ⊆ T := by
      intro w hw
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h
      · rw [h, hTU]
        exact Finset.mem_union.mpr (Or.inl hu)
      · exact h.symm ▸ hWT (by simp)
      · exact h.symm ▸ hWT (by simp)
      · exact h.symm ▸ hWT (by simp)
    have hc (w) (hw : w ∈ I) : g w = 1 := by
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h
      · exact h.symm ▸ hgu
      · exact h.symm ▸ hgp
      · exact h.symm ▸ hgq
      · exact h.symm ▸ hgt1
    have hI : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
      intro x hx y hy _ e
      exact hg x y (Finset.mem_union.mpr (Or.inr (hsub hx)))
        (Finset.mem_union.mpr (Or.inr (hsub hy))) e ((hc x hx).trans (hc y hy).symm)
    have hnu : u ∉ ({p, q, t} : Finset (Fin G.n)) := by
      intro hw
      apply Finset.disjoint_left.mp hdis hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    have hnp : p ∉ ({q, t} : Finset (Fin G.n)) := by simp [hpq, hpt]
    have hnq : q ∉ ({t} : Finset (Fin G.n)) := by simp [hqt]
    have hfour : I.card = 4 := by
      change ({u, p, q, t} : Finset (Fin G.n)).card = 4
      rw [Finset.card_insert_of_notMem hnu, Finset.card_insert_of_notMem hnp,
        Finset.card_insert_of_notMem hnq, Finset.card_singleton]
    have hle := hind I hsub hI
    omega
  have glue (k : Fin G.n → Fin 6) (hk : proper A k) (hkU : ∀ u ∈ U, k u = 0)
      (hkQ : ∀ y ∈ Q, k y ≠ 0 ∧ k y ≠ 5)
      (hkp : k p = 1) (hkq : k q = 1) (hkz : k z = 2) (hkt : k t = g t)
      (hsafe : ∀ u ∈ U, ∀ x ∈ E u, ∀ y ∈ D, y ∈ Q → G.graph.Adj x y →
        g u ∈ ({1, 2, g t} : Finset (Fin 6)) → k y ≠ g u) :
      G.graph.Colorable 6 := by
    have hanchor (y) (hy : y ∈ T) (hyQ : y ∈ Q) :
        k y = g y ∧ g y ∈ ({1, 2, g t} : Finset (Fin 6)) := by
      rw [hTU] at hy
      have hw := (Finset.mem_union.mp hy).resolve_left
        (fun hu => (Finset.mem_sdiff.mp (hU hu)).2 hyQ)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h
      · simp [h, hkp, hgp]
      · simp [h, hkq, hgq]
      · simp [h, hkz, hgz]
      · simp [h, hkt]
    have hn0 : (0 : Fin 6) ∉ ({1, 2, g t} : Finset (Fin 6)) := by
      rcases hgt with h | ⟨h, _⟩ <;> rw [h] <;> decide
    have hn5 : (5 : Fin 6) ∉ ({1, 2, g t} : Finset (Fin 6)) := by
      rcases hgt with h | ⟨h, _⟩ <;> rw [h] <;> decide
    obtain ⟨d, hd, hm⟩ := ordering_safe_profile_matching G D Q U T
      {1, 2, g t} k g hU hTQ (fun x hx y hy e => hk x y hx hy e)
      hkU hkQ hn0 hn5 hanchor hgTwo hconst hsafe
    let XA : Set (Fin G.n) := ↑(A ∪ T)
    let YB : Set (Fin G.n) := ↑(B ∪ T)
    have fall (w : Fin G.n) : w ∈ A ∨ w ∈ B ∨ w ∈ T := by
      by_cases ha : w ∈ A
      · exact Or.inl ha
      by_cases hb : w ∈ B
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr ((hT w).mpr ⟨ha, hb⟩))
    have hcover : XA ∪ YB = Set.univ := by
      ext w
      simp only [XA, YB, Set.mem_union, Set.mem_univ, Finset.mem_coe, iff_true]
      rcases fall w with h | h | h
      · exact Or.inl (Finset.mem_union.mpr (Or.inl h))
      · exact Or.inr (Finset.mem_union.mpr (Or.inl h))
      · exact Or.inl (Finset.mem_union.mpr (Or.inr h))
    have hsep' : ∀ a ∉ YB, ∀ b ∉ XA, ¬G.graph.Adj a b := by
      intro a ha b hb e
      have haA : a ∈ A := by
        rcases fall a with h | h | h
        · exact h
        · exact (ha (Finset.mem_union.mpr (Or.inl h))).elim
        · exact (ha (Finset.mem_union.mpr (Or.inr h))).elim
      have hbB : b ∈ B := by
        rcases fall b with h | h | h
        · exact (hb (Finset.mem_union.mpr (Or.inl h))).elim
        · exact h
        · exact (hb (Finset.mem_union.mpr (Or.inr h))).elim
      exact hsep.2 a haA b hbB e
    have hinter (w : Fin G.n) (hx : w ∈ XA) (hy : w ∈ YB) : w ∈ T := by
      by_contra hn
      exact Finset.disjoint_left.mp hsep.1
        ((Finset.mem_union.mp hx).resolve_right hn)
        ((Finset.mem_union.mp hy).resolve_right hn)
    let cX : (SimpleGraph.induce XA G.graph).Coloring (Fin 6) :=
      ⟨fun x => d x.1, by intro x y e; exact hd x.1 x.2 y.1 y.2 e⟩
    let cY : (SimpleGraph.induce YB G.graph).Coloring (Fin 6) :=
      ⟨fun x => g x.1, by intro x y e; exact hg x.1 y.1 x.2 y.2 e⟩
    apply Paper2.ExtMader.colour_of_matching_partitions hcover hsep' cX cY
    intro a b
    exact hm a.1 (hinter a.1 a.2.1 a.2.2) b.1 (hinter b.1 b.2.1 b.2.2)
  rcases hgt with hgt3 | ⟨hgt1, e, he, hep, heq, het, heval⟩
  · refine glue f hf hzero (fun y hy => ?_) hp hq hz (ht.trans hgt3.symm) ?_
    · rcases hcolors y hy with h | h | h | h <;> rw [h] <;> decide
    · intro u hu x hx y hyD hyQ hxy hgK hfy
      have hgu : g u = 1 ∨ g u = 2 ∨ g u = 3 := by
        simpa only [hgt3, Finset.mem_insert, Finset.mem_singleton] using hgK
      rcases Finset.mem_union.mp hyQ with hyR | hyL
      · rcases hR y hyR with h | h
        · exact hsafeR u hu x hx y hyR hxy (hfy.symm.trans h)
        · rw [← hfy, h] at hgu
          simp at hgu
      · rcases hL y hyL with h | h
        · exact (hsafeL u hu x hx y hyL hxy).1 (hfy.symm.trans h) h
        · exact (hsafeL u hu x hx y hyL hxy).2 hgt3 (hfy.symm.trans h) h
  · have hez : e z = 2 := by
      rcases heval z hzD with h | h
      · exact h.trans hz
      · rw [h, hz] <;> decide
    have heU (u) (hu : u ∈ U) : e u = 0 := by
      rcases heval u (Finset.mem_sdiff.mp (hU hu)).1 with h | h
      · exact h.trans (hzero u hu)
      · rw [h, hzero u hu] <;> decide
    refine glue e he heU (fun y hy => ?_) hep heq hez (het.trans hgt1.symm) ?_
    · rcases heval y (hQD hy) with h | h <;>
        rcases hcolors y hy with h' | h' | h' | h' <;> rw [h, h'] <;> decide
    · intro u hu x hx y hyD hyQ hxy hgK hey
      have hgu : g u = 2 := by
        have h : g u = 1 ∨ g u = 2 ∨ g u = 1 := by
          simpa only [hgt1, Finset.mem_insert, Finset.mem_singleton] using hgK
        rcases h with h | h | h
        · exact (merged hgt1 u hu h).elim
        · exact h
        · exact (merged hgt1 u hu h).elim
      have hey2 := hey.trans hgu
      have hfy : f y = 2 := by
        rcases heval y hyD with h | h
        · exact h.symm.trans hey2
        · rcases hcolors y hyQ with h' | h' | h' | h'
          · rw [h, h'] at hey2
            exact ((by decide : Equiv.swap (1 : Fin 6) 3 1 ≠ 2) hey2).elim
          · exact h'
          · rw [h, h'] at hey2
            exact ((by decide : Equiv.swap (1 : Fin 6) 3 3 ≠ 2) hey2).elim
          · rw [h, h'] at hey2
            exact ((by decide : Equiv.swap (1 : Fin 6) 3 4 ≠ 2) hey2).elim
      rcases Finset.mem_union.mp hyQ with hyR | hyL
      · have h := hR y hyR
        rw [hfy] at h
        simp at h
      · exact (hsafeL u hu x hx y hyL hxy).1 hgu hfy
private theorem ordering_original_extreme_profiles (G : Graph)
    (A B T U R : Finset (Fin G.n)) (p q z t : Fin G.n)
    (l : G.graph.Walk z t) (f : Fin G.n → Fin 6) :
    let D := A ∪ T
    let L := l.support.toFinset
    let N := D \ (R ∪ L)
    let E := orderingResidual G.graph N
    let proper := fun (F : Finset (Fin G.n)) (k : Fin G.n → Fin 6) =>
      ∀ a b : Fin G.n, a ∈ F ∪ T → b ∈ F ∪ T → G.graph.Adj a b → k a ≠ k b
    let touch := fun (F H : Finset (Fin G.n)) =>
      ∃ a b : Fin G.n, a ∈ F ∧ b ∈ H ∧ G.graph.Adj a b
    let rev := ∃ e : Fin G.n → Fin 6,
      proper A e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧
        ∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)
    let pres := fun (J K : Finset (Fin G.n)) (g : Fin G.n → Fin 6) =>
      proper B g ∧ g p = 1 ∧ g q = 1 ∧ g z = 2 ∧
        (g t = 3 ∨ g t = 1 ∧ rev) ∧
        (∀ u v, u ∈ U → v ∈ U → E u = E v → g u = g v) ∧
        ∀ u ∈ U, (g u = 1 → ¬touch (E u) R) ∧
          (g u = 2 → ¬touch (E u) J) ∧ (g u = g t → ¬touch (E u) K)
    ¬G.graph.Colorable 6 →
    G.Separated A B → (∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B) →
    T = U ∪ {p, q, z, t} → Disjoint U {p, q, z, t} →
    p ≠ q → p ≠ t → q ≠ t → z ≠ t →
    (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) →
      I.card ≤ 3) →
    U ⊆ N → R ∪ L ⊆ D → {p, q, z, t} ⊆ R ∪ L →
    U.card = 3 → (U.image E).card ≤ 2 → l.IsPath →
    proper A f → f p = 1 → f q = 1 → f z = 2 → f t = 3 →
    (∀ w ∈ U, f w = 0) →
    (∀ w ∈ R, f w = 1 ∨ f w = 4) → (∀ w ∈ L, f w = 2 ∨ f w = 3) →
    (∀ J K, orderingPathSplit G.graph L z t J K → ∃ g, pres J K g) →
    ∃ u ∈ U, ∃ v ∈ U, E u ≠ E v ∧ ¬touch (E u) {z} ∧ ¬touch (E v) {t} ∧
      ∃ a b, pres {z} (L.erase z) a ∧ pres (L.erase t) {t} b ∧
        a u = 2 ∧ b t = 3 ∧ b v = 3 := by
  intro D L N E proper touch rev pres hnc hsep hT hTU hdis hpq hpt hqt hzt hind
    hUN hQD hWQ hcard htwo hl hf hp hq hz ht hzero hR hL hpres
  let safe := fun (w : Fin G.n) (i : Fin 6) =>
    ∀ x ∈ E w, ∀ y ∈ L, f y = i → ¬G.graph.Adj x y
  have noGlue (J K : Finset (Fin G.n)) (g : Fin G.n → Fin 6) (hg : pres J K g)
      (h2 : ∀ w ∈ U, g w = 2 → safe w 2)
      (h3 : ∀ w ∈ U, g t = 3 → g w = 3 → safe w 3) : False := by
    obtain ⟨hproper, hgp, hgq, hgz, hgt, hconst, havoid⟩ := hg
    apply hnc
    refine ordering_original_safe_glue G A B T U R L p q z t f g
      hsep hT hTU hdis hpq hpt hqt hind hUN hQD hWQ htwo hf hp hq hz ht hzero hR hL
      hproper hgp hgq hgz hgt hconst ?_ ?_
    · intro w hw x hx y hy e h
      exact (havoid w hw).1 h ⟨x, y, hx, hy, e⟩
    · intro w hw x hx y hy e
      exact ⟨fun hg2 hf2 => h2 w hw hg2 x hx y hy hf2 e,
        fun ht3 hg3 hf3 => h3 w hw ht3 hg3 x hx y hy hf3 e⟩
  have hrisks := OrderingDistinctEndRisksOrSafeSplit.ordering_distinct_end_risks_or_safe_split
    G D U R z t l f hzt hl hUN hz ht hL
  rcases hrisks with hr | hs
  · obtain ⟨u, hu, v, hv, hne, ⟨huz₀, xu, hxu, yu, hyu, hyu2, heu⟩,
      ⟨hvt₀, xv, hxv, yv, hyv, hyv3, hev⟩⟩ := hr
    have huz : ¬touch (E u) {z} := by
      rintro ⟨a, b, ha, hb, e⟩
      exact huz₀ ⟨a, ha, b, hb, e⟩
    have hvt : ¬touch (E v) {t} := by
      rintro ⟨a, b, ha, hb, e⟩
      exact hvt₀ ⟨a, ha, b, hb, e⟩
    have hUT : U ⊆ T := by
      rw [hTU]
      exact fun _ hw => Finset.mem_union.mpr (Or.inl hw)
    have hWT : ({p, q, z, t} : Finset (Fin G.n)) ⊆ T := by
      rw [hTU]
      exact fun _ hw => Finset.mem_union.mpr (Or.inr hw)
    have hnotU (w) (hw : w ∈ ({p, q, z, t} : Finset (Fin G.n))) : w ∉ U :=
      fun hwU => Finset.disjoint_left.mp hdis hwU hw
    have hUind (x) (hx : x ∈ U) (y) (hy : y ∈ U) : ¬G.graph.Adj x y :=
      fun e => hf x y (Finset.mem_union.mpr (Or.inr (hUT hx)))
        (Finset.mem_union.mpr (Or.inr (hUT hy))) e ((hzero x hx).trans (hzero y hy).symm)
    obtain ⟨hcover, hut, hvz⟩ := ordering_two_block_cover_and_cross G T U N z t u v
      hUN hUT hcard hUind hind (hWT (by simp)) (hWT (by simp))
      (hnotU z (by simp)) (hnotU t (by simp)) hu hv hne htwo huz hvt
    have hblocks (w) (hw : w ∈ U) : E w = E u ∨ E w = E v := by
      rcases Finset.mem_union.mp (hcover hw) with h | h
      · exact Or.inl (orderingResidual_eq_of_mem h).symm
      · exact Or.inr (orderingResidual_eq_of_mem h).symm
    have hyuz : yu ≠ z := by
      intro h
      exact huz ⟨xu, yu, hxu, Finset.mem_singleton.mpr h, heu⟩
    have hyut : yu ≠ t := by
      intro h
      rw [h, ht] at hyu2
      exact (by decide : (3 : Fin 6) ≠ 2) hyu2
    have hyvz : yv ≠ z := by
      intro h
      rw [h, hz] at hyv3
      exact (by decide : (2 : Fin 6) ≠ 3) hyv3
    have hyvt : yv ≠ t := by
      intro h
      exact hvt ⟨xv, yv, hxv, Finset.mem_singleton.mpr h, hev⟩
    have huz' : touch (E u) (L.erase z) :=
      ⟨xu, yu, hxu, Finset.mem_erase.mpr ⟨hyuz, hyu⟩, heu⟩
    have hut' : touch (E u) (L.erase t) :=
      ⟨xu, yu, hxu, Finset.mem_erase.mpr ⟨hyut, hyu⟩, heu⟩
    have hvz' : touch (E v) (L.erase z) :=
      ⟨xv, yv, hxv, Finset.mem_erase.mpr ⟨hyvz, hyv⟩, hev⟩
    have hvt' : touch (E v) (L.erase t) :=
      ⟨xv, yv, hxv, Finset.mem_erase.mpr ⟨hyvt, hyv⟩, hev⟩
    obtain ⟨hfirst, hlast⟩ := ordering_walk_extreme_splits l hzt hl
    obtain ⟨a, ha⟩ := hpres {z} (L.erase z) hfirst
    obtain ⟨b, hb⟩ := hpres (L.erase t) {t} hlast
    have hac := ha.2.2.2.2.2.1
    have haa := ha.2.2.2.2.2.2
    have hbc := hb.2.2.2.2.2.1
    have hba := hb.2.2.2.2.2.2
    have hau : a u = 2 := by
      by_contra h
      refine noGlue _ _ a ha ?_ ?_
      · intro w hw hw2
        exfalso
        rcases hblocks w hw with hwu | hwv
        · exact h ((hac w u hw hu hwu).symm.trans hw2)
        · exact (haa v hv).2.1 ((hac w v hw hv hwv).symm.trans hw2) hvz
      · intro w hw ht3 hw3
        exfalso
        rcases hblocks w hw with hwu | hwv
        · exact (haa u hu).2.2
            (((hac w u hw hu hwu).symm.trans hw3).trans ht3.symm) huz'
        · exact (haa v hv).2.2
            (((hac w v hw hv hwv).symm.trans hw3).trans ht3.symm) hvz'
    have hbv : b t = 3 ∧ b v = 3 := by
      by_contra h
      refine noGlue _ _ b hb ?_ ?_
      · intro w hw hw2
        exfalso
        rcases hblocks w hw with hwu | hwv
        · exact (hba u hu).2.1 ((hbc w u hw hu hwu).symm.trans hw2) hut'
        · exact (hba v hv).2.1 ((hbc w v hw hv hwv).symm.trans hw2) hvt'
      · intro w hw ht3 hw3
        exfalso
        rcases hblocks w hw with hwu | hwv
        · exact (hba u hu).2.2
            (((hbc w u hw hu hwu).symm.trans hw3).trans ht3.symm) hut
        · exact h ⟨ht3, (hbc w v hw hv hwv).symm.trans hw3⟩
    exact ⟨u, hu, v, hv, hne, huz, hvt, a, b, ha, hb, hau, hbv.1, hbv.2⟩
  · obtain ⟨J, K, hJK, hd, hzJ, htK, hcJ, hcK, htJK, hs⟩ := hs
    have hsplit : orderingPathSplit G.graph L z t J K := by
      refine ⟨hJK, hd, hzJ, htK, fun a b ha hb => hcJ a ha b hb,
        fun a b ha hb => hcK a ha b hb, ?_⟩
      obtain ⟨a, ha, b, hb, e⟩ := htJK
      exact ⟨a, b, ha, hb, e⟩
    obtain ⟨g, hg⟩ := hpres J K hsplit
    have havoid := hg.2.2.2.2.2.2
    refine (noGlue J K g hg ?_ ?_).elim
    · intro w hw h
      apply (hs w hw).1
      rintro ⟨a, ha, b, hb, e⟩
      exact (havoid w hw).2.1 h ⟨a, b, ha, hb, e⟩
    · intro w hw ht3 h
      apply (hs w hw).2
      rintro ⟨a, ha, b, hb, e⟩
      exact (havoid w hw).2.2 (h.trans ht3.symm) ⟨a, b, ha, hb, e⟩
private theorem ordering_route_pair_in_left {V : Type*} [DecidableEq V]
    {F T : Finset V} {a b : V} (h : F ∩ T = {a, b}) :
    a ∈ F ∧ b ∈ F := by
  have ha : a ∈ ({a, b} : Finset V) := Finset.mem_insert.mpr (Or.inl rfl)
  have hb : b ∈ ({a, b} : Finset V) :=
    Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
  rw [← h] at ha hb
  exact ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hb).1⟩

private theorem ordering_route_four_in_union {V : Type*} [DecidableEq V]
    {R L T : Finset V} {p q z t : V}
    (hR : R ∩ T = {p, q}) (hL : L ∩ T = {z, t}) :
    {p, q, z, t} ⊆ R ∪ L := by
  obtain ⟨hp, hq⟩ := ordering_route_pair_in_left hR
  obtain ⟨hz, ht⟩ := ordering_route_pair_in_left hL
  intro w hw
  rcases Finset.mem_insert.mp hw with h | hw
  · exact Finset.mem_union.mpr (Or.inl (h.symm ▸ hp))
  rcases Finset.mem_insert.mp hw with h | hw
  · exact Finset.mem_union.mpr (Or.inl (h.symm ▸ hq))
  rcases Finset.mem_insert.mp hw with h | hw
  · exact Finset.mem_union.mpr (Or.inr (h.symm ▸ hz))
  have h := Finset.mem_singleton.mp hw
  exact Finset.mem_union.mpr (Or.inr (h.symm ▸ ht))

private theorem ordering_route_residual_contains {V : Type*} [DecidableEq V]
    {D T U Y L : Finset V} {p q z t : V} (hUD : U ⊆ D) (hUT : U ⊆ T)
    (hdis : Disjoint U {p, q, z, t}) (hY : Y ∩ T = {p, q}) (hL : L ∩ T = {z, t}) :
    U ⊆ D \ (Y ∪ L) := by
  intro w hw
  refine Finset.mem_sdiff.mpr ⟨hUD hw, ?_⟩
  intro h
  apply Finset.disjoint_left.mp hdis hw
  rcases Finset.mem_union.mp h with h | h
  · have hwY : w ∈ Y ∩ T := Finset.mem_inter.mpr ⟨h, hUT hw⟩
    rw [hY] at hwY
    rcases Finset.mem_insert.mp hwY with he | he
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr
        (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp he))))
  · have hwL : w ∈ L ∩ T := Finset.mem_inter.mpr ⟨h, hUT hw⟩
    rw [hL] at hwL
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hwL)))

private def orderingActualPres (G : Graph)
    (A B T U X L : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6)
    (J K : Finset (Fin G.n)) (g : Fin G.n → Fin 6) : Prop :=
  let D := A ∪ T
  let E := orderingResidual G.graph (D \ (X ∪ L))
  let proper := fun (F : Finset (Fin G.n)) (k : Fin G.n → Fin 6) =>
    ∀ a b : Fin G.n, a ∈ F ∪ T → b ∈ F ∪ T → G.graph.Adj a b → k a ≠ k b
  let touch := fun (F H : Finset (Fin G.n)) =>
    ∃ a b, a ∈ F ∧ b ∈ H ∧ G.graph.Adj a b
  let rev := ∃ e : Fin G.n → Fin 6,
    proper A e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧
      ∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)
  proper B g ∧ g p = 1 ∧ g q = 1 ∧ g z = 2 ∧
    (g t = 3 ∨ g t = 1 ∧ rev) ∧
    (∀ u v, u ∈ U → v ∈ U → E u = E v → g u = g v) ∧
    ∀ u ∈ U, (g u = 1 → ¬touch (E u) X) ∧
      (g u = 2 → ¬touch (E u) J) ∧ (g u = g t → ¬touch (E u) K)

private theorem ordering_original_profile_core (G : Graph)
    (A B T U R : Finset (Fin G.n)) (p q z t : Fin G.n)
    (l : G.graph.Walk z t) (f : Fin G.n → Fin 6) :
    let D := A ∪ T
    let L := l.support.toFinset
    let N := D \ (R ∪ L)
    let E := orderingResidual G.graph N
    let pres := orderingActualPres G A B T U R L p q z t f
    ¬G.graph.Colorable 6 → G.Separated A B →
    (∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B) →
    T = U ∪ {p, q, z, t} → Disjoint U {p, q, z, t} →
    p ≠ q → p ≠ t → q ≠ t → z ≠ t →
    (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) →
      I.card ≤ 3) →
    U ⊆ N → R ∪ L ⊆ D → {p, q, z, t} ⊆ R ∪ L →
    U.card = 3 → (U.image E).card ≤ 2 → l.IsPath →
    (∀ a b : Fin G.n, a ∈ D → b ∈ D → G.graph.Adj a b → f a ≠ f b) →
    f p = 1 → f q = 1 → f z = 2 → f t = 3 →
    (∀ w ∈ U, f w = 0) →
    (∀ w ∈ R, f w = 1 ∨ f w = 4) →
    (∀ w ∈ L, f w = 2 ∨ f w = 3) →
    z ∈ T → t ∈ T → z ∉ U → t ∉ U →
    (∀ J K, orderingPathSplit G.graph L z t J K → ∃ g, pres J K g) →
    ∃ u ∈ U, ∃ v ∈ U, E u ≠ E v ∧ ∃ a b,
      pres {z} (L.erase z) a ∧ pres (L.erase t) {t} b ∧
        a u = 2 ∧ b t = 3 ∧ b v = 3 ∧ a v ≠ a t ∧ b u ≠ 2 := by
  intro D L N E pres hnc hsep hT hTU hdis hpq hpt hqt hzt hind
    hUN hQD hWQ hcard htwo hl hf hp hq hz ht hzero hR hL hzT htT hzU htU profiles
  let touch := fun (F H : Finset (Fin G.n)) =>
    ∃ a b, a ∈ F ∧ b ∈ H ∧ G.graph.Adj a b
  have htouch (F H : Finset (Fin G.n)) :
      (∃ a ∈ F, ∃ b ∈ H, G.graph.Adj a b) ↔ touch F H :=
    ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, b, ha, hb, e⟩,
      fun ⟨a, b, ha, hb, e⟩ => ⟨a, ha, b, hb, e⟩⟩
  obtain ⟨u, hu, v, hv, hne, huz, hvt, a, b, ha, hb, hau, hbt, hbv⟩ :=
    ordering_original_extreme_profiles G A B T U R p q z t l f hnc hsep hT hTU hdis
      hpq hpt hqt hzt hind hUN hQD hWQ hcard htwo hl hf hp hq hz ht hzero hR hL profiles
  have hUT : U ⊆ T := fun w hw =>
    hTU.symm ▸ Finset.mem_union.mpr (Or.inl hw)
  have hUind (x) (hx : x ∈ U) (y) (hy : y ∈ U) : ¬G.graph.Adj x y :=
    fun e => hf x y (Finset.mem_union.mpr (Or.inr (hUT hx)))
      (Finset.mem_union.mpr (Or.inr (hUT hy))) e ((hzero x hx).trans (hzero y hy).symm)
  obtain ⟨hcover, hut, hvz⟩ := ordering_two_block_cover_and_cross G T U N z t u v
    hUN hUT hcard hUind hind hzT htT hzU htU hu hv hne htwo huz hvt
  have hr := OrderingDistinctEndRisksOrSafeSplit.ordering_distinct_end_risks_or_safe_split
    G D U R z t l f hzt hl hUN hz ht hL
  rcases hr with hr | hs
  · obtain ⟨r, hr, s, hs, _, ⟨hrz, xr, hxr, yr, hyr, hyr2, her⟩,
      ⟨hst, xs, hxs, ys, hys, hys3, hes⟩⟩ := hr
    have hru : E r = E u := by
      rcases Finset.mem_union.mp (hcover hr) with h | h
      · exact (orderingResidual_eq_of_mem h).symm
      · have heq : E v = E r := orderingResidual_eq_of_mem h
        have hh : touch (E r) {z} := heq ▸ hvz
        exact (hrz ((htouch _ _).mpr hh)).elim
    have hsv : E s = E v := by
      rcases Finset.mem_union.mp (hcover hs) with h | h
      · have heq : E u = E s := orderingResidual_eq_of_mem h
        have hh : touch (E s) {t} := heq ▸ hut
        exact (hst ((htouch _ _).mpr hh)).elim
      · exact (orderingResidual_eq_of_mem h).symm
    have hrt : touch (E u) (L.erase t) := by
      rw [← hru]
      refine ⟨xr, yr, hxr, Finset.mem_erase.mpr ⟨?_, hyr⟩, her⟩
      intro h
      rw [h, ht] at hyr2
      exact (by decide : (3 : Fin 6) ≠ 2) hyr2
    have hsz : touch (E v) (L.erase z) := by
      rw [← hsv]
      refine ⟨xs, ys, hxs, Finset.mem_erase.mpr ⟨?_, hys⟩, hes⟩
      intro h
      rw [h, hz] at hys3
      exact (by decide : (2 : Fin 6) ≠ 3) hys3
    exact ⟨u, hu, v, hv, hne, a, b, ha, hb, hau, hbt, hbv,
      fun h => (ha.2.2.2.2.2.2 v hv).2.2 h hsz,
      fun h => (hb.2.2.2.2.2.2 u hu).2.1 h hrt⟩
  · obtain ⟨J, K, hJK, hd, hzJ, htK, hcJ, hcK, htJK, hs⟩ := hs
    obtain ⟨g, hg, hgp, hgq, hgz, hgt, hgc, hga⟩ := profiles J K
      ⟨hJK, hd, hzJ, htK, fun a b ha hb => hcJ a ha b hb,
        fun a b ha hb => hcK a ha b hb, (htouch J K).mp htJK⟩
    exfalso
    apply hnc
    refine ordering_original_safe_glue G A B T U R L p q z t f g
      hsep hT hTU hdis hpq hpt hqt hind hUN hQD hWQ htwo
      hf hp hq hz ht hzero hR hL hg hgp hgq hgz hgt hgc ?_ ?_
    · intro w hw x hx y hy e h
      exact (hga w hw).1 h ⟨x, y, hx, hy, e⟩
    · intro w hw x hx y hy e
      exact ⟨fun h hf2 => (hs w hw).1
          (fun htch => (hga w hw).2.1 h ((htouch _ _).mp htch)) x hx y hy hf2 e,
        fun ht3 h hf3 => (hs w hw).2
          (fun htch => (hga w hw).2.2 (h.trans ht3.symm) ((htouch _ _).mp htch))
            x hx y hy hf3 e⟩

theorem ordering_two_block_partition_on_actual_route : ∀ (G : Graph) (T A B U R X : Finset (Fin G.n)) (p q z t : Fin G.n) (l : G.graph.Walk z t) (f : Fin G.n → Fin 6), let D := A ∪ T; let L := l.support.toFinset; let C := fun (u : Fin G.n) => (D \ (R ∪ L)).filter (fun (w : Fin G.n) => Within G.graph (fun (v : Fin G.n) => v ∈ D \ (R ∪ L)) u w); let E := fun (u : Fin G.n) => (D \ (X ∪ L)).filter (fun (w : Fin G.n) => Within G.graph (fun (v : Fin G.n) => v ∈ D \ (X ∪ L)) u w); let S := fun (u : Fin G.n) => (D \ L).filter (fun (w : Fin G.n) => Within G.graph (fun (v : Fin G.n) => v ∈ D \ L ∧ (f v = 0 ∨ f v = 2 ∨ f v = 3)) u w); let proper := fun (F : Finset (Fin G.n)) (g : Fin G.n → Fin 6) => ∀ a b : Fin G.n, a ∈ F ∪ T → b ∈ F ∪ T → G.graph.Adj a b → g a ≠ g b; let conn := fun (F : Finset (Fin G.n)) => ∀ a b : Fin G.n, a ∈ F → b ∈ F → Within G.graph (fun (v : Fin G.n) => v ∈ F) a b; let touch := fun (F H : Finset (Fin G.n)) => ∃ a b : Fin G.n, a ∈ F ∧ b ∈ H ∧ G.graph.Adj a b; let fixed := fun (g : Fin G.n → Fin 6) => g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ g t = 3; let rev := ∃ e : Fin G.n → Fin 6, proper A e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧ ∀ w : Fin G.n, w ∈ D → e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w); SevenColour.CriticalAt 6 G → A.Nonempty → B.Nonempty → G.Separated A B → (∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B) → [p,q,z,t].Nodup → T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} → U.card = 3 → (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → l.IsPath → R ⊆ D → L ⊆ D \ R → R ∩ T = {p,q} → L ∩ T = {z,t} → conn R → X ⊆ D \ (L ∪ U.biUnion S) → X ∩ T = {p,q} → conn X → touch {z} {p,q} → (touch {t} {p,q} ∨ rev) → proper A f → fixed f → (∀ u : Fin G.n, u ∈ U → f u = 0) → (∀ w : Fin G.n, w ∈ R → f w = 1 ∨ f w = 4) → (∀ w : Fin G.n, w ∈ L → f w = 2 ∨ f w = 3) → (X = R ∨ (U.image C).card = 3) → (U.image E).card ≤ 2 → ∃ u v : Fin G.n, u ∈ U ∧ v ∈ U ∧ E u ≠ E v ∧ U ⊆ E u ∪ E v ∧ ¬ touch (E u) {z} ∧ ¬ touch (E v) {t} ∧ touch (E u) {t} ∧ touch (E v) {z} ∧ ∃ a b d : Fin G.n → Fin 6, proper B a ∧ proper B b ∧ proper A d ∧ fixed d ∧ a p = 1 ∧ a q = 1 ∧ a z = 2 ∧ (a t = 3 ∨ (a t = 1 ∧ rev)) ∧ fixed b ∧ (∀ w : Fin G.n, w ∈ U ∩ E u → a w = 2 ∧ b w ≠ 2 ∧ d w = 0) ∧ (∀ w : Fin G.n, w ∈ U ∩ E v → a w ≠ a t ∧ b w = 3 ∧ d w = 5) ∧ (∀ w w' : Fin G.n, w ∈ U ∩ E v → w' ∈ U ∩ E v → a w = a w') ∧ (∀ w w' : Fin G.n, w ∈ U ∩ E u → w' ∈ U ∩ E u → b w = b w') ∧ (rev → ∃ e : Fin G.n → Fin 6, proper A e ∧ e p = 1 ∧ e q = 1 ∧ e z = 2 ∧ e t = 1 ∧ ∀ w : Fin G.n, w ∈ U → e w = d w) := by
  classical
  intro G T A B U R X p q z t l f D L C E S proper conn touch fixed rev
    hcrit hA hB hsep hT hnod hTU hdis hcard hind hl hRD hLR hRT hLT hconnR
    hX hXT hconnX hzp htp hf hfix hzero hR hL hroute htwo
  obtain ⟨hp, hq, hz, ht⟩ := hfix
  have hnodQ := (List.nodup_cons.mp hnod).2
  have hnodZ := (List.nodup_cons.mp hnodQ).2
  have hpq : p ≠ q := fun h => (List.nodup_cons.mp hnod).1 (List.mem_cons.mpr (Or.inl h))
  have hpt : p ≠ t := fun h => (List.nodup_cons.mp hnod).1
    (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h))))))
  have hqt : q ≠ t := fun h => (List.nodup_cons.mp hnodQ).1
    (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h))))
  have hzt : z ≠ t := fun h => (List.nodup_cons.mp hnodZ).1 (List.mem_cons.mpr (Or.inl h))
  have hUT : U ⊆ T := by
    rw [hTU]
    exact fun _ hw => Finset.mem_union.mpr (Or.inl hw)
  have hUD : U ⊆ D := fun _ hw => Finset.mem_union.mpr (Or.inr (hUT hw))
  have hzW : z ∈ ({p, q, z, t} : Finset (Fin G.n)) :=
    Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_insert.mpr (Or.inl rfl)))))
  have htW : t ∈ ({p, q, z, t} : Finset (Fin G.n)) :=
    Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))))))
  have hWT : ({p, q, z, t} : Finset (Fin G.n)) ⊆ T := by
    rw [hTU]
    exact fun _ hw => Finset.mem_union.mpr (Or.inr hw)
  have hzU : z ∉ U := fun h => Finset.disjoint_left.mp hdis h hzW
  have htU : t ∉ U := fun h => Finset.disjoint_left.mp hdis h htW
  have hLD : L ⊆ D := fun _ hw => (Finset.mem_sdiff.mp (hLR hw)).1
  have hQD : R ∪ L ⊆ D := Finset.union_subset hRD hLD
  have hWQ := ordering_route_four_in_union hRT hLT
  have hXL : X ⊆ D \ L := by
    intro w hw
    obtain ⟨hwD, hnot⟩ := Finset.mem_sdiff.mp (hX hw)
    exact Finset.mem_sdiff.mpr ⟨hwD, fun hwL => hnot (Finset.mem_union.mpr (Or.inl hwL))⟩
  have hUind (x) (hx : x ∈ U) (y) (hy : y ∈ U) : ¬G.graph.Adj x y :=
    fun e => hf x y (Finset.mem_union.mpr (Or.inr (hUT hx)))
      (Finset.mem_union.mpr (Or.inr (hUT hy))) e ((hzero x hx).trans (hzero y hy).symm)
  let pres := orderingActualPres G A B T U X L p q z t f
  have profiles (J K) (h : orderingPathSplit G.graph L z t J K) : ∃ g, pres J K g :=
    ordering_actual_route_split_profiles G T A B U X L p q z t f hcrit hA hB hsep hT
      hnod hTU hdis hcard hf hzero hp hq hz ht hXL hLD hXT hLT hconnX hzp htp J K h
  have hcore : ∃ u ∈ U, ∃ v ∈ U, E u ≠ E v ∧ ∃ a b,
      pres {z} (L.erase z) a ∧ pres (L.erase t) {t} b ∧
        a u = 2 ∧ b t = 3 ∧ b v = 3 ∧ a v ≠ a t ∧ b u ≠ 2 := by
    rcases hroute with hXR | hC
    · have hnc : ¬G.graph.Colorable 6 := by
        first
        | exact hcrit.1
        | exact hcrit.not_colorable
        | unfold SevenColour.CriticalAt at hcrit; aesop
      have he : E = C := by
        change orderingResidual G.graph (D \ (X ∪ L)) =
          orderingResidual G.graph (D \ (R ∪ L))
        rw [hXR]
      have hpr : pres = orderingActualPres G A B T U R L p q z t f := by
        change orderingActualPres G A B T U X L p q z t f = _
        rw [hXR]
      have htC : (U.image C).card ≤ 2 := by
        rw [he] at htwo
        exact htwo
      rw [he, hpr]
      exact ordering_original_profile_core G A B T U R p q z t l f hnc hsep hT hTU hdis
        hpq hpt hqt hzt hind (ordering_route_residual_contains hUD hUT hdis hRT hLT)
        hQD hWQ hcard htC hl hf hp hq hz ht hzero hR hL (hWT hzW) (hWT htW) hzU htU
        (fun J K hs => hpr ▸ profiles J K hs)
    · let touchN := fun (F H : Finset (Fin G.n)) =>
        ∃ a ∈ F, ∃ b ∈ H, G.graph.Adj a b
      have htouch (F H) : touchN F H ↔ touch F H :=
        ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, b, ha, hb, e⟩,
          fun ⟨a, b, ha, hb, e⟩ => ⟨a, ha, b, hb, e⟩⟩
      let properN := fun (F : Finset (Fin G.n)) (k : Fin G.n → Fin 6) =>
        ∀ x ∈ F ∪ T, ∀ y ∈ F ∪ T, G.graph.Adj x y → k x ≠ k y
      let revN := ∃ e : Fin G.n → Fin 6,
        properN A e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧
          ∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)
      let presN := fun (J K : Finset (Fin G.n)) (g : Fin G.n → Fin 6) =>
        properN B g ∧ g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ (g t = 3 ∨ g t = 1 ∧ revN) ∧
          (∀ u ∈ U, ∀ v ∈ U, E u = E v → g u = g v) ∧
          ∀ u ∈ U, (g u = 1 → ¬touchN (E u) X) ∧ (g u = 2 → ¬touchN (E u) J) ∧
            (g u = g t → ¬touchN (E u) K)
      have hproper (F) (k) : properN F k ↔ proper F k :=
        ⟨fun h x y hx hy e => h x hx y hy e, fun h x hx y hy e => h x y hx hy e⟩
      have hrEq : revN ↔ rev := by
        constructor
        · rintro ⟨k, hk, hkp, hkq, hkt, hv⟩
          exact ⟨k, (hproper A k).mp hk, hkp, hkq, hkt, hv⟩
        · rintro ⟨k, hk, hkp, hkq, hkt, hv⟩
          exact ⟨k, (hproper A k).mpr hk, hkp, hkq, hkt, hv⟩
      have hpEquiv (J K) (g) : presN J K g ↔ pres J K g := by
        constructor
        · rintro ⟨hg, hgp, hgq, hgz, hm, hc, ha⟩
          refine ⟨(hproper B g).mp hg, hgp, hgq, hgz, ?_,
            fun u v hu hv he => hc u hu v hv he, ?_⟩
          · rcases hm with hm | ⟨hm, hr⟩
            · exact Or.inl hm
            · exact Or.inr ⟨hm, hrEq.mp hr⟩
          · intro u hu
            exact ⟨fun h e => (ha u hu).1 h ((htouch _ _).mpr e),
              fun h e => (ha u hu).2.1 h ((htouch _ _).mpr e),
              fun h e => (ha u hu).2.2 h ((htouch _ _).mpr e)⟩
        · rintro ⟨hg, hgp, hgq, hgz, hm, hc, ha⟩
          refine ⟨(hproper B g).mpr hg, hgp, hgq, hgz, ?_,
            fun u hu v hv he => hc u v hu hv he, ?_⟩
          · rcases hm with hm | ⟨hm, hr⟩
            · exact Or.inl hm
            · exact Or.inr ⟨hm, hrEq.mpr hr⟩
          · intro u hu
            exact ⟨fun h e => (ha u hu).1 h ((htouch _ _).mp e),
              fun h e => (ha u hu).2.1 h ((htouch _ _).mp e),
              fun h e => (ha u hu).2.2 h ((htouch _ _).mp e)⟩
      have h := OrderingReroutedTwoComponentProfiles.ordering_rerouted_two_component_profiles
        G T A B U R X p q z t l f hcrit hsep hT hnod hTU hdis hcard hind hl hRD hLR
        hRT hLT (fun a ha b hb => hconnR a b ha hb) hX (ordering_route_pair_in_left hXT).1
        ((hproper A f).mpr hf) hzero hp hq hz ht hR hL hC htwo
        (by
          intro u hu
          obtain ⟨J, K, hJK, hd, hzJ, htK, hcJ, hcK, htJK, hs2, hs3⟩ :=
            OrderingWalkSplitProtectsOneResidual.ordering_walk_split_protects_one_residual
              G (E u) z t l f hzt hl hz ht hL
          exact ⟨J, K, ⟨hJK, hd, hzJ, htK, hcJ, hcK, htJK⟩, hs2, hs3⟩)
        (by
          intro J K hs
          obtain ⟨hJK, hd, hzJ, htK, hcJ, hcK, htJK⟩ := hs
          obtain ⟨g, hg⟩ := profiles J K
            ⟨hJK, hd, hzJ, htK, fun a b ha hb => hcJ a ha b hb,
              fun a b ha hb => hcK a ha b hb, (htouch J K).mp htJK⟩
          exact ⟨g, (hpEquiv J K g).mpr hg⟩)
      obtain ⟨u, hu, v, hv, hne, _, a, b, ha, hb, hbt, hleft, hright⟩ := h
      have haN : presN {z} (L.erase z) a := ha
      have hbN : presN (L.erase t) {t} b := hb
      have hUN : U ⊆ D \ (X ∪ L) :=
        ordering_route_residual_contains hUD hUT hdis hXT hLT
      have huE : u ∈ E u := mem_orderingResidual.mpr ⟨hUN hu, Within.refl (hUN hu)⟩
      have hvE : v ∈ E v := mem_orderingResidual.mpr ⟨hUN hv, Within.refl (hUN hv)⟩
      obtain ⟨hau, hbu⟩ := hleft u (Finset.mem_inter.mpr ⟨hu, huE⟩)
      obtain ⟨hbv, hav⟩ := hright v (Finset.mem_inter.mpr ⟨hv, hvE⟩)
      exact ⟨u, hu, v, hv, hne, a, b, (hpEquiv _ _ _).mp haN,
        (hpEquiv _ _ _).mp hbN, hau.trans haN.2.2.2.1, hbt, hbv.trans hbt, hav,
        fun he => hbu (he.trans hbN.2.2.2.1.symm)⟩
  obtain ⟨u, hu, v, hv, hne, a, b, ha, hb, hau, hbt, hbv, hav, hbu⟩ := hcore
  obtain ⟨haB, hap, haq, haz, hat, hac, haa⟩ := ha
  obtain ⟨hbB, hbp, hbq, hbz, _, hbc, hba⟩ := hb
  have huz := (haa u hu).2.1 hau
  have hvt := (hba v hv).2.2 (hbv.trans hbt.symm)
  obtain ⟨hcover, hut, hvz⟩ :=
    ordering_two_block_cover_and_cross G T U (D \ (X ∪ L)) z t u v
      (ordering_route_residual_contains hUD hUT hdis hXT hLT) hUT hcard hUind hind
      (hWT hzW) (hWT htW) hzU htU hu hv hne htwo huz hvt
  obtain ⟨d, hd, hdf, hdu, hdv, hdr⟩ :=
    ordering_two_block_paint G D R L X U p q z t u v f hQD hUD
      (hQD (hWQ hzW)) hcard hroute hne hcover
      (fun x hx y hy e => hf x y hx hy e) hp hq hz ht hzero hR hL
  refine ⟨u, v, hu, hv, hne, hcover, huz, hvt, hut, hvz, a, b, d, haB, hbB,
    fun x y hx hy e => hd x hx y hy e, hdf, hap, haq, haz, hat, ⟨hbp, hbq, hbz, hbt⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨hwU, hwu⟩ := Finset.mem_inter.mp hw
    have he : E u = E w := orderingResidual_eq_of_mem hwu
    exact ⟨(hac u w hu hwU he).symm.trans hau,
      fun h => hbu ((hbc u w hu hwU he).trans h), hdu w hw⟩
  · intro w hw
    obtain ⟨hwU, hwv⟩ := Finset.mem_inter.mp hw
    have he : E v = E w := orderingResidual_eq_of_mem hwv
    exact ⟨fun h => hav ((hac v w hv hwU he).trans h),
      (hbc v w hv hwU he).symm.trans hbv, hdv w hw⟩
  · intro w w' hw hw'
    obtain ⟨hwU, hwv⟩ := Finset.mem_inter.mp hw
    obtain ⟨hw'U, hw'v⟩ := Finset.mem_inter.mp hw'
    have h₁ : E v = E w := orderingResidual_eq_of_mem hwv
    have h₂ : E v = E w' := orderingResidual_eq_of_mem hw'v
    exact hac w w' hwU hw'U (h₁.symm.trans h₂)
  · intro w w' hw hw'
    obtain ⟨hwU, hwu⟩ := Finset.mem_inter.mp hw
    obtain ⟨hw'U, hw'u⟩ := Finset.mem_inter.mp hw'
    have h₁ : E u = E w := orderingResidual_eq_of_mem hwu
    have h₂ : E u = E w' := orderingResidual_eq_of_mem hw'u
    exact hbc w w' hwU hw'U (h₁.symm.trans h₂)
  · rintro ⟨e, he, hep, heq, het, hev⟩
    obtain ⟨k, hk, hkp, hkq, hkz, hkt, hku⟩ :=
      hdr ⟨e, fun x hx y hy adj => he x y hx hy adj, hep, heq, het, hev⟩
    exact ⟨k, fun x y hx hy adj => hk x hx y hy adj, hkp, hkq, hkz, hkt, hku⟩

end PaperFour.OrderingTwoBlockPartitionOnActualRoute

#print axioms PaperFour.OrderingTwoBlockPartitionOnActualRoute.ordering_two_block_partition_on_actual_route
