import PaperFour.TransferCompleteArmOwnership
import PaperFour.TransferTerminalPrescription
import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.FirstExit
import PaperFour.ReachBlock
import PaperFour.Glue

namespace PaperFour.TransferOwnedArmsCloseReferenceCase
open C21 C21.Graph Finset
open scoped Classical
private theorem owned_contact_prefix (G : Graph) (Q : Fin G.n → Prop)
    (R : Finset (Fin G.n)) {a b : Fin G.n} (ha : a ∉ R)
    (w : Within G.graph Q a b) :
    (∃ S : Finset (Fin G.n), a ∈ S ∧
      (∀ x ∈ S, Q x ∧ x ∉ R) ∧
      (∀ x ∈ S, Within G.graph (fun y => y ∈ S) a x) ∧
      ∃ x ∈ S, ∃ y ∈ R, G.graph.Adj x y) ∨
    (∃ S : Finset (Fin G.n), a ∈ S ∧
      (∀ x ∈ S, Q x ∧ x ∉ R) ∧
      (∀ x ∈ S, Within G.graph (fun y => y ∈ S) a x) ∧ b ∈ S) := by
  classical
  induction w with
  | refl h =>
    refine Or.inr ⟨{a}, by simp, ?_, ?_, by simp⟩
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact ⟨h, ha⟩
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact .refl (by simp)
  | step q e hy ih =>
    rename_i x y
    rcases ih with hhit | ⟨S, haS, hS, hwS, hxS⟩
    · exact Or.inl hhit
    · by_cases hyR : y ∈ R
      · exact Or.inl ⟨S, haS, hS, hwS, x, hxS, y, hyR, e⟩
      · refine Or.inr ⟨insert y S, Finset.mem_insert_of_mem haS, ?_, ?_, by simp⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with he | hzS
          · rw [he]
            exact ⟨hy, hyR⟩
          · exact hS z hzS
        · intro z hz
          have lift (r) (hr : r ∈ S) : r ∈ insert y S :=
            Finset.mem_insert_of_mem hr
          rcases Finset.mem_insert.mp hz with he | hzS
          · rw [he]
            exact .step ((hwS x hxS).mono lift) e (by simp)
          · exact (hwS z hzS).mono lift
private theorem owned_select_v_bag (G : Graph) (H R L : Finset (Fin G.n))
    (v : Fin G.n) (f : Fin G.n → Fin 6) :
    let M := H \ (R ∪ L)
    let Q := fun x : Fin G.n => x ∈ H ∧ (f x = 1 ∨ f x = f v)
    let Cᵥ := M.filter (fun x => Within G.graph (fun y => y ∈ M) v x)
    v ∈ M →
    (f v = 0 ∨ f v = 5) →
    (∀ x ∈ L, f x = 2 ∨ f x = 3) →
    ∃ V₀ : Finset (Fin G.n),
      v ∈ V₀ ∧ V₀ ⊆ Cᵥ ∧
      (∀ x ∈ V₀, ∀ y ∈ V₀, Within G.graph (fun w => w ∈ V₀) x y) ∧
      (∀ x ∈ V₀, f x = 1 ∨ f x = f v) ∧
      ((∃ y ∈ R, Within G.graph Q v y) →
        ∃ x ∈ V₀, ∃ y ∈ R, G.graph.Adj x y) := by
  classical
  intro M Q Cᵥ hv hfv hL
  have avoid (i j : Fin 6) :
      (j = 0 ∨ j = 5) → (i = 1 ∨ i = j) → ¬ (i = 2 ∨ i = 3) := by
    fin_cases i <;> fin_cases j <;> decide
  by_cases hit : ∃ y ∈ R, Within G.graph Q v y
  · obtain ⟨y, hyR, wy⟩ := hit
    have hvR : v ∉ R := fun hr =>
      (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ hr)
    rcases owned_contact_prefix G Q R hvR wy with hprefix | hmiss
    · obtain ⟨S, hvS, hS, hwS, he⟩ := hprefix
      have hSM (x) (hx : x ∈ S) : x ∈ M := by
        have hxQ : x ∈ H ∧ (f x = 1 ∨ f x = f v) := (hS x hx).1
        have hxL : x ∉ L := fun hxL => avoid _ _ hfv hxQ.2 (hL x hxL)
        exact Finset.mem_sdiff.mpr
          ⟨hxQ.1, fun hu => (Finset.mem_union.mp hu).elim (hS x hx).2 hxL⟩
      refine ⟨S, hvS, ?_, ?_, fun x hx => (hS x hx).1.2, fun _ => he⟩
      · intro x hx
        have wx : Within G.graph (fun w => w ∈ M) v x := (hwS x hx).mono hSM
        exact Finset.mem_filter.mpr ⟨wx.finish, wx⟩
      · intro x hx y hy
        exact (hwS x hx).reverse.trans (hwS y hy)
    · obtain ⟨S, _, hS, _, hyS⟩ := hmiss
      exact ((hS y hyS).2 hyR).elim
  · refine ⟨{v}, by simp, ?_, ?_, ?_, fun he => (hit he).elim⟩
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_filter.mpr ⟨hv, .refl hv⟩
    · intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact .refl (by simp)
    · intro x hx
      exact Or.inr (congrArg f (Finset.mem_singleton.mp hx))
private theorem owned_residual_frame (G : Graph) (H T R L U : Finset (Fin G.n)) :
    let M := H \ (R ∪ L)
    let C := fun a : Fin G.n => M.filter (fun x => Within G.graph (fun y => y ∈ M) a x)
    U ⊆ T →
    (∀ x ∈ T, x ∈ M ↔ x ∈ U) →
    (U.image C).card = U.card →
    (∀ a ∈ U,
      a ∈ C a ∧ C a ∩ T = {a} ∧ C a ⊆ H \ (R ∪ L) ∧
      (∀ x ∈ C a, ∀ y ∈ C a, Within G.graph (fun w => w ∈ C a) x y) ∧
      (∀ x ∈ C a, ∀ y ∈ H, y ∉ C a → G.graph.Adj x y → y ∈ R ∪ L)) ∧
    (∀ a ∈ U, ∀ b ∈ U, a ≠ b → G.Separated (C a) (C b)) := by
  classical
  intro M C hUT hMT hcard
  have memC (a x) : x ∈ C a ↔ Within G.graph (fun y => y ∈ M) a x :=
    ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx => Finset.mem_filter.mpr ⟨hx.finish,hx⟩⟩
  have subM (a) : C a ⊆ M := fun x hx => ((memC a x).mp hx).finish
  have root (a) (ha : a ∈ U) : a ∈ C a :=
    (memC a a).mpr (.refl ((hMT a (hUT ha)).mpr ha))
  have extend (a x y) (hx : x ∈ C a) (e : G.graph.Adj x y) (hy : y ∈ M) :
      y ∈ C a := (memC a y).mpr (.step ((memC a x).mp hx) e hy)
  have lift (a x) (w : Within G.graph (fun y => y ∈ M) a x) :
      Within G.graph (fun y => y ∈ C a) a x := by
    induction w with
    | refl ha => exact .refl ((memC a a).mpr (.refl ha))
    | step q e hy ih => exact .step ih e ((memC a _).mpr (.step q e hy))
  have hinj (a) (ha : a ∈ U) (b) (hb : b ∈ U) (he : C a = C b) : a = b := by
    by_contra hn
    have hsub : U.image C ⊆ (U.erase a).image C := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      by_cases hxa : x = a
      · exact Finset.mem_image.mpr
          ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hn,hb⟩, by rw [hxa,he]⟩
      · exact Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨hxa,hx⟩,rfl⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [hcard, Finset.card_erase_of_mem ha] at hle
    have hpos : 0 < U.card := Finset.card_pos.mpr ⟨a,ha⟩
    omega
  have hsep (a) (ha : a ∈ U) (b) (hb : b ∈ U) (hab : a ≠ b) :
      G.Separated (C a) (C b) := by
    have hd : Disjoint (C a) (C b) := by
      refine Finset.disjoint_left.mpr (fun {x} hx hy => hab (hinj a ha b hb ?_))
      have wa := (memC a x).mp hx
      have wb := (memC b x).mp hy
      ext y
      exact ⟨fun h => (memC b y).mpr ((wb.trans wa.reverse).trans ((memC a y).mp h)),
        fun h => (memC a y).mpr ((wa.trans wb.reverse).trans ((memC b y).mp h))⟩
    exact ⟨hd, fun x hx y hy e =>
      (Finset.disjoint_left.mp hd) (extend a x y hx e (subM b hy)) hy⟩
  refine ⟨?_, hsep⟩
  intro a ha
  refine ⟨root a ha, ?_, subM a, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨hxC,hxT⟩ := Finset.mem_inter.mp hx
      have hxU := (hMT x hxT).mp (subM a hxC)
      refine Finset.mem_singleton.mpr ?_
      by_contra hxa
      exact (Finset.disjoint_left.mp (hsep a ha x hxU (Ne.symm hxa)).1) hxC (root x hxU)
    · intro hx
      rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_inter.mpr ⟨root a ha,hUT ha⟩
  · intro x hx y hy
    exact (lift a x ((memC a x).mp hx)).reverse.trans (lift a y ((memC a y).mp hy))
  · intro x hx y hy hyC e
    by_contra hyRL
    exact hyC (extend a x y hx e (Finset.mem_sdiff.mpr ⟨hy,hyRL⟩))
private theorem owned_retained_colouring (G : Graph)
    (A B T R X Y V K : Finset (Fin G.n)) (p q z t u v c : Fin G.n) :
    let H := A ∪ T
    let J := T.erase q
    let conn := fun S : Finset (Fin G.n) =>
      ∀ x ∈ S, ∀ y ∈ S, Within G.graph (fun w => w ∈ S) x y
    let N := fun i : Fin G.n =>
      if i = p then R else if i = z then X else if i = t then Y else
        if i = u then {u} else if i = v then V else K
    SevenColour.CriticalAt 6 G →
    Disjoint A (B ∪ T) → Disjoint B T → A.Nonempty →
    [p,q,z,t,u,v,c].Nodup → T = {p,q,z,t,u,v,c} →
    R ⊆ H → X ∪ Y ∪ V ⊆ H → K ⊆ H →
    R ∩ T = {p,q} → X ∩ T = {z} → Y ∩ T = {t} → V ∩ T = {v} → K ∩ T = {c} →
    conn R → conn X → conn Y → conn V → conn K →
    List.Pairwise Disjoint [R, X, Y, {u}, V, K] →
    G.graph.IsIndepSet (↑({p,q} : Finset (Fin G.n)) : Set (Fin G.n)) →
    ∃ d : Fin G.n → Fin 6,
      (∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → d x ≠ d y) ∧ d p = d q ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        (∃ x ∈ N i, ∃ y ∈ N j, G.graph.Adj x y) → d i ≠ d j) := by
  classical
  intro H J conn N hcrit hAB hBT hA hnd hT hRH hXYV hKH hRT hXT hYT hVT hKT
    hR hX hY hV hK hdis hP
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hpq,hpz,hpt,hpu,hpv,hpc⟩, ⟨_,_,_,_,_⟩, ⟨hzt,hzu,hzv,hzc⟩,
    ⟨htu,htv,htc⟩, ⟨huv,huc⟩, hlast⟩ := hnd
  have hvc : v ≠ c := hlast.1
  let r := fun x : Fin G.n => if x = q then p else x
  have hpT : p ∈ T := by simp [hT]
  have hqT : q ∈ T := by simp [hT]
  have huT : u ∈ T := by simp [hT]
  have hJT : J ⊆ T := fun _ hi => (Finset.mem_erase.mp hi).2
  have hcases (i) (hi : i ∈ J) : i = p ∨ i = z ∨ i = t ∨ i = u ∨ i = v ∨ i = c := by
    simp only [J, Finset.mem_erase, hT, Finset.mem_insert, Finset.mem_singleton] at hi
    tauto
  have hrJ (x) (hx : x ∈ T) : r x ∈ J := by
    by_cases he : x = q
    · rw [show r x = p from ite_eq_left he]
      exact Finset.mem_erase.mpr ⟨hpq,hpT⟩
    · rw [show r x = x from ite_eq_right he]
      exact Finset.mem_erase.mpr ⟨he,hx⟩
  have hrid (x) (hx : x ∈ J) : r x = x := ite_eq_right (Finset.mem_erase.mp hx).1
  have hnP : N p = R := by simp [N]
  have hnZ : N z = X := by simp [N,Ne.symm hpz]
  have hnT : N t = Y := by simp [N,Ne.symm hpt,Ne.symm hzt]
  have hnU : N u = {u} := by simp [N,Ne.symm hpu,Ne.symm hzu,Ne.symm htu]
  have hnV : N v = V := by simp [N,Ne.symm hpv,Ne.symm hzv,Ne.symm htv,Ne.symm huv]
  have hnC : N c = K := by simp [N,Ne.symm hpc,Ne.symm hzc,Ne.symm htc,Ne.symm huc,Ne.symm hvc]
  have huTrace : ({u} : Finset (Fin G.n)) ∩ T = {u} := by
    ext x
    constructor
    · exact fun hx => (Finset.mem_inter.mp hx).1
    · intro hx
      exact Finset.mem_inter.mpr ⟨hx, by rw [Finset.mem_singleton.mp hx]; exact huT⟩
  have htrace (i) (hi : i ∈ J) : N i ∩ T = if i = p then {p,q} else {i} := by
    rcases hcases i hi with he | he | he | he | he | he
    · rw [he,hnP,ite_eq_left (show p = p from rfl)]
      exact hRT
    · simpa only [he,hnZ,ite_eq_right (Ne.symm hpz)] using hXT
    · simpa only [he,hnT,ite_eq_right (Ne.symm hpt)] using hYT
    · simpa only [he,hnU,ite_eq_right (Ne.symm hpu)] using huTrace
    · simpa only [he,hnV,ite_eq_right (Ne.symm hpv)] using hVT
    · simpa only [he,hnC,ite_eq_right (Ne.symm hpc)] using hKT
  have hdata (i) (hi : i ∈ J) :
      N i ⊆ H ∧ (∀ x ∈ T, x ∈ N i ↔ r x = i) ∧ conn (N i) ∧
        G.graph.IsIndepSet (↑(N i ∩ T) : Set (Fin G.n)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hcases i hi with he | he | he | he | he | he
      · simpa only [he,hnP] using hRH
      · rw [he,hnZ]
        exact fun x hx => hXYV (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      · rw [he,hnT]
        exact fun x hx => hXYV (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
      · rw [he,hnU]
        intro x hx
        rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_union_right _ huT
      · rw [he,hnV]
        exact fun x hx => hXYV (Finset.mem_union_right _ hx)
      · simpa only [he,hnC] using hKH
    · intro x hx
      have hm : x ∈ N i ↔ x ∈ N i ∩ T := by simp [hx]
      rw [hm,htrace i hi]
      by_cases hip : i = p
      · rw [hip,ite_eq_left (show p = p from rfl)]
        by_cases he : x = q <;> simp [r,he]
      · rw [ite_eq_right hip]
        by_cases he : x = q
        · simp [r,he,Ne.symm hip,Ne.symm (Finset.mem_erase.mp hi).1]
        · simp [r,he]
    · rcases hcases i hi with he | he | he | he | he | he
      · simpa only [he,hnP] using hR
      · simpa only [he,hnZ] using hX
      · simpa only [he,hnT] using hY
      · rw [he,hnU]
        intro x hx y hy
        rw [← (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm]
        exact .refl hx
      · simpa only [he,hnV] using hV
      · simpa only [he,hnC] using hK
    · rw [htrace i hi]
      split
      · exact hP
      · intro x hx y hy hxy
        exact (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
  have hND (i) (hi : i ∈ J) (j) (hj : j ∈ J) (hij : i ≠ j) :
      Disjoint (N i) (N j) := by
    obtain ⟨dr, hd₁⟩ := List.pairwise_cons.mp hdis
    obtain ⟨dx, hd₂⟩ := List.pairwise_cons.mp hd₁
    obtain ⟨dy, hd₃⟩ := List.pairwise_cons.mp hd₂
    obtain ⟨du, hd₄⟩ := List.pairwise_cons.mp hd₃
    obtain ⟨dv, _⟩ := List.pairwise_cons.mp hd₄
    have drx := dr X (by simp)
    have dry := dr Y (by simp)
    have dru := dr {u} (by simp)
    have drv := dr V (by simp)
    have drk := dr K (by simp)
    have dxy := dx Y (by simp)
    have dxu := dx {u} (by simp)
    have dxv := dx V (by simp)
    have dxk := dx K (by simp)
    have dyu := dy {u} (by simp)
    have dyv := dy V (by simp)
    have dyk := dy K (by simp)
    have duv := du V (by simp)
    have duk := du K (by simp)
    have dvk := dv K (by simp)
    rcases hcases i hi with ei | ei | ei | ei | ei | ei <;>
      rcases hcases j hj with ej | ej | ej | ej | ej | ej <;>
      rw [ei,ej] at hij ⊢ <;> simp only [hnP,hnZ,hnT,hnU,hnV,hnC] <;>
      first
      | exact (hij rfl).elim
      | assumption
      | exact Disjoint.symm (by assumption)
  obtain ⟨d, hd, hdeq, hdne⟩ :=
    RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition G A B T J r N
      hcrit hAB hBT hA hJT hrJ hrid hdata hND
  refine ⟨d, hd, hdeq p hpT q hqT (by simp [r,hpq]), ?_⟩
  intro i hi j hj hij he
  apply hdne i (hJT hi) j (hJT hj)
  · simpa only [hrid i hi,hrid j hj] using hij
  · simpa only [hrid i hi,hrid j hj] using he
private theorem owned_normalise (a b c : Fin 6) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Fin 6 ≃ Fin 6, e a = 1 ∧ e b = 2 ∧ e c = 3 := by
  let e₁ := Equiv.swap a (1 : Fin 6)
  let e₂ := Equiv.swap (e₁ b) (2 : Fin 6)
  let e₃ := Equiv.swap (e₂ (e₁ c)) (3 : Fin 6)
  have ha : e₁ a = 1 := by simp [e₁]
  have ha' : e₂ (e₁ a) = 1 := by
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => hab (e₁.injective (ha.trans h))) (by decide)
  have hb' : e₂ (e₁ b) = 2 := by simp [e₂]
  refine ⟨(e₁.trans e₂).trans e₃, ?_, ?_, ?_⟩
  · change e₃ (e₂ (e₁ a)) = 1
    rw [ha']
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => hac (e₁.injective (e₂.injective (ha'.trans h)))) (by decide)
  · change e₃ (e₂ (e₁ b)) = 2
    rw [hb']
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => hbc (e₁.injective (e₂.injective (hb'.trans h)))) (by decide)
  · change e₃ (e₂ (e₁ c)) = 3
    simp [e₃]

private theorem owned_fresh_iff (i : Fin 6) :
    i ∈ ({0,4,5} : Finset (Fin 6)) ↔ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 := by
  fin_cases i <;> decide

theorem transfer_owned_arms_close_reference_case : ∀ (G : Graph) (A B T R : Finset (Fin G.n)) (p q z t u v c h : Fin G.n) (l : G.graph.Walk z t) (f : Fin G.n → Fin 6), let H := A ∪ T; let L := l.support.toFinset; let U : Finset (Fin G.n) := {u,v,c}; let P : Finset (Fin G.n) := {p,q}; let M := H \ (R ∪ L); let C := fun (a : Fin G.n) => M.filter (fun (w : Fin G.n) => Within G.graph (fun (b : Fin G.n) => b ∈ M) a w); let proper := fun (F : Finset (Fin G.n)) (d : Fin G.n → Fin 6) => ∀ a b : Fin G.n, a ∈ F ∪ T → b ∈ F ∪ T → G.graph.Adj a b → d a ≠ d b; let fixed := fun (d : Fin G.n → Fin 6) => d p = 1 ∧ d q = 1 ∧ d z = 2 ∧ d t = 3; let fresh := fun (i : Fin 6) => i ∈ ({0,4,5} : Finset (Fin 6)); let touch := fun (F J : Finset (Fin G.n)) => ∃ a b : Fin G.n, a ∈ F ∧ b ∈ J ∧ G.graph.Adj a b; SevenColour.CriticalAt 6 G → A.Nonempty → B.Nonempty → G.Separated A B → (∀ a : Fin G.n, a ∈ T ↔ a ∉ A ∧ a ∉ B) → [p,q,z,t,u,v,c].Nodup → T = {p,q,z,t,u,v,c} → (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → l.IsPath → R ⊆ H → L ⊆ H \ R → R ∩ T = P → L ∩ T = {z,t} → (∀ a b : Fin G.n, a ∈ R → b ∈ R → Within G.graph (fun (w : Fin G.n) => w ∈ R) a b) → (U.image C).card = 3 → ¬ touch (C c) (L.erase z) → proper A f → fixed f → (∀ a : Fin G.n, a ∈ R → f a = 1 ∨ f a = 4) → (∀ a : Fin G.n, a ∈ L → f a = 2 ∨ f a = 3) → h ∈ ({u,v} : Finset (Fin G.n)) → f h = 0 → f c = 5 → (∀ a : Fin G.n, a ∈ ({u,v} : Finset (Fin G.n)) → a ≠ h → f a = 5) → touch {z} P → touch {t} P → touch {u} P → G.graph.Adj u t → (∀ a : Fin G.n, a ∈ U → a ≠ h → G.graph.Adj z a) → Within G.graph (fun (a : Fin G.n) => a ∈ H \ (R ∪ C c) ∧ (f a = 2 ∨ f a = 0)) z h → Within G.graph (fun (a : Fin G.n) => a ∈ H \ (R ∪ C c) ∧ (f a = 3 ∨ f a = f v)) t v → (∀ b : Fin G.n → Fin 6, fixed b → (∀ a : Fin G.n, a ∈ U → fresh (b a)) → ∃ d : Fin G.n → Fin 6, proper A d ∧ ∀ a a' : Fin G.n, a ∈ T → a' ∈ T → (d a = d a' ↔ b a = b a')) → False := by
  classical
  intro G A B T R p q z t u v c h l f H L U P M C proper fixed fresh touch
  intro hcrit hA _hB hsep hpart hnd hT hstable hl hRH hLH hRT hLT hRconn
    hcard hnoL hf hfix hfR hfL hh hfh hfc hother hzP htP huP hut hza hzh htv hrealise
  have hn := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, and_true] at hn
  obtain ⟨⟨hpq,hpz,hpt,hpu,hpv,hpc⟩, ⟨hqz,hqt,hqu,hqv,hqc⟩,
    ⟨hzt,hzu,hzv,hzc⟩, ⟨htu,htvne,htc⟩, ⟨huv,huc⟩, hlast⟩ := hn
  have hvc : v ≠ c := hlast.1
  have hpT : p ∈ T := by simp [hT]
  have hqT : q ∈ T := by simp [hT]
  have hzT : z ∈ T := by simp [hT]
  have htT : t ∈ T := by simp [hT]
  have huT : u ∈ T := by simp [hT]
  have hvT : v ∈ T := by simp [hT]
  have hcT : c ∈ T := by simp [hT]
  have hvU : v ∈ U := by simp [U]
  have hcU : c ∈ U := by simp [U]
  have hUT : U ⊆ T := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with he | he | he
    · simpa only [he] using huT
    · simpa only [he] using hvT
    · simpa only [he] using hcT
  have hMT (x) (hx : x ∈ T) : x ∈ M ↔ x ∈ U := by
    have xr : x ∈ R ↔ x ∈ P := by rw [← hRT]; simp [hx]
    have xl : x ∈ L ↔ x ∈ ({z,t} : Finset (Fin G.n)) := by rw [← hLT]; simp [hx]
    have xH : x ∈ H := Finset.mem_union_right _ hx
    simp only [M, Finset.mem_sdiff, xH, true_and, Finset.mem_union, xr, xl, P, U,
      Finset.mem_insert, Finset.mem_singleton]
    simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hx
    grind
  have hUcard : U.card = 3 := by
    first
    | (simp [U, Finset.card_insert_of_notMem, huv, huc, hvc]; done)
    | simp [U, Finset.card_insert_of_not_mem, huv, huc, hvc]
  obtain ⟨hblocks,hCsep⟩ := owned_residual_frame G H T R L U hUT hMT (hcard.trans hUcard.symm)
  obtain ⟨_,hcTrace,hcSub,hcConn,_⟩ := hblocks c hcU
  have hframe (a) (ha : a ∈ U) :
      C a ∩ T = {a} ∧ C a ⊆ H \ (R ∪ L) ∧
      ∀ x ∈ C a, ∀ y ∈ H, y ∉ C a → G.graph.Adj x y → y ∈ R ∪ L := by
    obtain ⟨_,ht',hs',_,he⟩ := hblocks a ha
    exact ⟨ht',hs',he⟩
  have hif : if h = u then f u = 0 ∧ f v = 5 else f v = 0 ∧ f u = 5 := by
    by_cases he : h = u
    · rw [ite_eq_left he]
      exact ⟨by simpa only [he] using hfh, hother v (by simp) (by simpa only [he] using Ne.symm huv)⟩
    · have he' : h = v := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, he, false_or] using hh
      rw [ite_eq_right he]
      exact ⟨by simpa only [he'] using hfh, hother u (by simp) (by simpa only [he'] using huv)⟩
  have hvals : (f u = 0 ∧ f v = 5) ∨ (f v = 0 ∧ f u = 5) := by
    split at hif
    · exact Or.inl hif
    · exact Or.inr hif
  have hfu : f u ∈ ({0,5} : Finset (Fin 6)) := by
    rcases hvals with he | he <;> simp [he.1, he.2]
  have hfv : f v ∈ ({0,5} : Finset (Fin 6)) := by
    rcases hvals with he | he <;> simp [he.1, he.2]
  obtain ⟨V₀,hv₀,hV₀C,hV₀conn,hV₀col,hcontact⟩ := owned_select_v_bag G H R L v f
    ((hMT v hvT).mpr hvU) (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hfv) hfL
  have hV₀T : V₀ ∩ T = {v} := by
    ext x
    constructor
    · intro hx
      rw [← (hframe v hvU).1]
      exact Finset.mem_inter.mpr ⟨hV₀C (Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hx).2⟩
    · intro hx
      rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_inter.mpr ⟨hv₀,hvT⟩
  have hV₀sub : V₀ ⊆ H \ (R ∪ C c ∪ L) := by
    intro x hx
    have hm := (hframe v hvU).2.1 (hV₀C hx)
    have hnC : x ∉ C c := fun hxC =>
      (Finset.disjoint_left.mp (hCsep v hvU c hcU hvc).1) (hV₀C hx) hxC
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hm ⊢
    exact ⟨hm.1,⟨hm.2.1,hnC⟩,hm.2.2⟩
  have hRc : R ∪ C c ⊆ H := by
    intro x hx
    exact (Finset.mem_union.mp hx).elim (fun hr => hRH hr)
      (fun hc' => (Finset.mem_sdiff.mp (hcSub hc')).1)
  have hLRc : L ⊆ H \ (R ∪ C c) := by
    intro x hx
    obtain ⟨hxH,hxR⟩ := Finset.mem_sdiff.mp (hLH hx)
    exact Finset.mem_sdiff.mpr ⟨hxH,fun he => (Finset.mem_union.mp he).elim hxR
      (fun hc' => (Finset.mem_sdiff.mp (hcSub hc')).2 (Finset.mem_union_right _ hx))⟩
  have hdRc : Disjoint R (C c) := Finset.disjoint_left.mpr
    (fun {_} hr hc' => (Finset.mem_sdiff.mp (hcSub hc')).2 (Finset.mem_union_left _ hr))
  have nested (F J : Finset (Fin G.n)) (he : touch F J) :
      ∃ x ∈ F, ∃ y ∈ J, G.graph.Adj x y := by
    obtain ⟨x,y,hx,hy,e⟩ := he
    exact ⟨x,hx,y,hy,e⟩
  obtain ⟨X,Y,V,hXYV,hVinc,hXT,hYT,hVT,hdis,hXconn,hYconn,hVconn,
    hRX,hRY,hXY,huR,huX,huY,hVX,hVY,hcX⟩ :=
    TransferCompleteArmOwnership.transfer_complete_arm_ownership G T A R (C c) V₀
      p q z t u v c h l f hnd hT hh hl hRc hRT hcTrace hLT hLRc hV₀sub
      hV₀T hv₀ hV₀conn hV₀col hfix.2.2.1 hfix.2.2.2 hfL hif hzh htv hut hza
      (nested _ _ hzP) (nested _ _ htP) (nested _ _ huP) hdRc
  have hABT : Disjoint A (B ∪ T) := Finset.disjoint_left.mpr (by
    intro x hx hx'
    exact (Finset.mem_union.mp hx').elim (Finset.disjoint_left.mp hsep.1 hx)
      (fun ht' => ((hpart x).mp ht').1 hx))
  have hBT : Disjoint B T := Finset.disjoint_left.mpr
    (fun {x} hx ht' => ((hpart x).mp ht').2 hx)
  have hP : G.graph.IsIndepSet (↑P : Set (Fin G.n)) := by
    have ends (x) (hx : x ∈ P) : x ∈ H ∧ f x = 1 := by
      rcases Finset.mem_insert.mp hx with he | he
      · rw [he]
        exact ⟨Finset.mem_union_right _ hpT,hfix.1⟩
      · rw [Finset.mem_singleton.mp he]
        exact ⟨Finset.mem_union_right _ hqT,hfix.2.1⟩
    intro a ha b hb _ e
    exact hf a b (ends a ha).1 (ends b hb).1 e ((ends a ha).2.trans (ends b hb).2.symm)
  obtain ⟨d,hd,hdpq,hdne⟩ := owned_retained_colouring G A B T R X Y V (C c) p q z t u v c
    hcrit hABT hBT hA hnd hT hRH hXYV (fun x hx => (Finset.mem_sdiff.mp (hcSub hx)).1)
    hRT hXT hYT hVT hcTrace (fun x hx y hy => hRconn x y hx hy)
    hXconn hYconn hVconn hcConn hdis hP
  let J := T.erase q
  let N := fun i : Fin G.n =>
    if i = p then R else if i = z then X else if i = t then Y else
      if i = u then {u} else if i = v then V else C c
  have jp : p ∈ J := Finset.mem_erase.mpr ⟨hpq,hpT⟩
  have jz : z ∈ J := Finset.mem_erase.mpr ⟨Ne.symm hqz,hzT⟩
  have jt : t ∈ J := Finset.mem_erase.mpr ⟨Ne.symm hqt,htT⟩
  have ju : u ∈ J := Finset.mem_erase.mpr ⟨Ne.symm hqu,huT⟩
  have jv : v ∈ J := Finset.mem_erase.mpr ⟨Ne.symm hqv,hvT⟩
  have jc : c ∈ J := Finset.mem_erase.mpr ⟨Ne.symm hqc,hcT⟩
  have hNp : N p = R := by simp [N]
  have hNz : N z = X := by simp [N,Ne.symm hpz]
  have hNt : N t = Y := by simp [N,Ne.symm hpt,Ne.symm hzt]
  have hNu : N u = {u} := by simp [N,Ne.symm hpu,Ne.symm hzu,Ne.symm htu]
  have hNv : N v = V := by simp [N,Ne.symm hpv,Ne.symm hzv,Ne.symm htvne,Ne.symm huv]
  have hNc : N c = C c := by simp [N,Ne.symm hpc,Ne.symm hzc,Ne.symm htc,Ne.symm huc,Ne.symm hvc]
  have dne (i) (hi : i ∈ J) (j) (hj : j ∈ J) (hn : i ≠ j)
      (he : ∃ x ∈ N i, ∃ y ∈ N j, G.graph.Adj x y) : d i ≠ d j :=
    hdne i hi j hj hn he
  obtain ⟨e,ep,ez,et⟩ := owned_normalise (d p) (d z) (d t)
    (dne p jp z jz hpz (by simpa only [hNp,hNz] using hRX))
    (dne p jp t jt hpt (by simpa only [hNp,hNt] using hRY))
    (dne z jz t jt hzt (by simpa only [hNz,hNt] using hXY))
  let g := fun x => e (d x)
  have hg (x) (hx : x ∈ B ∪ T) (y) (hy : y ∈ B ∪ T) (had : G.graph.Adj x y) :
      g x ≠ g y := fun he => hd x hx y hy had (e.injective he)
  have gne (i) (hi : i ∈ J) (j) (hj : j ∈ J) (hn : i ≠ j)
      (he : ∃ x ∈ N i, ∃ y ∈ N j, G.graph.Adj x y) : g i ≠ g j :=
    fun heq => dne i hi j hj hn he (e.injective heq)
  change g p = 1 at ep
  change g z = 2 at ez
  change g t = 3 at et
  have eqp : g q = 1 := (congrArg e hdpq.symm).trans ep
  have hgfix : fixed g := ⟨ep,eqp,ez,et⟩
  have hgu : fresh (g u) := (owned_fresh_iff _).mpr
    ⟨by simpa only [ep] using gne u ju p jp (Ne.symm hpu) (by simpa only [hNu,hNp] using huR),
     by simpa only [ez] using gne u ju z jz (Ne.symm hzu) (by simpa only [hNu,hNz] using huX),
     by simpa only [et] using gne u ju t jt (Ne.symm htu) (by simpa only [hNu,hNt] using huY)⟩
  have gv2 : g v ≠ 2 := by
    simpa only [ez] using gne v jv z jz (Ne.symm hzv) (by simpa only [hNv,hNz] using hVX)
  have gv3 : g v ≠ 3 := by
    simpa only [et] using gne v jv t jt (Ne.symm htvne) (by simpa only [hNv,hNt] using hVY)
  have gc2 : g c ≠ 2 := by
    simpa only [ez] using gne c jc z jz (Ne.symm hzc) (by simpa only [hNc,hNz] using hcX)
  have hnotboth : ¬ (g v = 1 ∧ g c = 1) := by
    rintro ⟨hv1,hc1⟩
    let I : Finset (Fin G.n) := {p,q,v,c}
    have hI (x) (hx : x ∈ I) : x ∈ T ∧ g x = 1 := by
      simp only [I,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with he | he | he | he
      · rw [he]
        exact ⟨hpT,ep⟩
      · rw [he]
        exact ⟨hqT,eqp⟩
      · rw [he]
        exact ⟨hvT,hv1⟩
      · rw [he]
        exact ⟨hcT,hc1⟩
    have hiInd : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
      intro x hx y hy _ had
      exact hg x (Finset.mem_union_right _ (hI x hx).1) y (Finset.mem_union_right _ (hI y hy).1)
        had ((hI x hx).2.trans (hI y hy).2.symm)
    have hiCard : I.card = 4 := by
      first
      | (simp [I,Finset.card_insert_of_notMem,hpq,hpv,hpc,hqv,hqc,hvc]; done)
      | simp [I,Finset.card_insert_of_not_mem,hpq,hpv,hpc,hqv,hqc,hvc]
    have hle := hstable I (fun x hx => (hI x hx).1) hiInd
    omega
  have hcR (hc1 : g c = 1) : ∀ x ∈ C c, ∀ y ∈ R, ¬ G.graph.Adj x y := by
    intro x hx y hy had
    have he : ∃ a ∈ N c, ∃ b ∈ N p, G.graph.Adj a b := by
      rw [hNc,hNp]
      exact ⟨x,hx,y,hy,had⟩
    exact gne c jc p jp (Ne.symm hpc) he (hc1.trans ep.symm)
  have hvno (hv1 : g v = 1) :
      ∀ y ∈ R, ¬ Within G.graph (fun x => x ∈ H ∧ (f x = 1 ∨ f x = f v)) v y := by
    intro y hy wy
    obtain ⟨x,hx,b,hb,had⟩ := hcontact ⟨y,hy,wy⟩
    have he : ∃ a ∈ N v, ∃ b ∈ N p, G.graph.Adj a b := by
      rw [hNv,hNp]
      exact ⟨x,hVinc hx,b,hb,had⟩
    exact gne v jv p jp (Ne.symm hpv) he (hv1.trans ep.symm)
  obtain ⟨k,hk,hmatch⟩ : ∃ k, proper A k ∧
      ∀ a ∈ T, ∀ b ∈ T, (k a = k b ↔ g a = g b) := by
    by_cases hspecial : g v = 1 ∨ g c = 1 ∨ g c = 3
    · have hvcol : (g v ≠ 1 ∧ g v ≠ 2 ∧ g v ≠ 3) ∨ g v = 1 := by
        by_cases he : g v = 1
        · exact Or.inr he
        · exact Or.inl ⟨he,gv2,gv3⟩
      have hccol : (g c ≠ 1 ∧ g c ≠ 2 ∧ g c ≠ 3) ∨ g c = 1 ∨ g c = 3 := by
        by_cases he : g c = 1 ∨ g c = 3
        · exact Or.inr he
        · exact Or.inl ⟨fun he' => he (Or.inl he'),gc2,fun he' => he (Or.inr he')⟩
      obtain ⟨k,hk,hm⟩ :=
        TransferTerminalPrescription.transfer_terminal_prescription G A T R L p q z t u v c C f g
          hnd hT.symm hRH (fun x hx => (Finset.mem_sdiff.mp (hLH hx)).1)
          hRT hLT hframe hCsep (fun x hx y hy had => hnoL ⟨x,y,hx,hy,had⟩)
          (fun x hx y hy had => hf x y hx hy had) hfix hgfix hfR hfL hfu hfv hfc
          ((owned_fresh_iff _).mp hgu) hvcol hccol hspecial hnotboth hcR hvno
      exact ⟨k,fun x y hx hy had => hk x hx y hy had,hm⟩
    · have hvfresh : fresh (g v) :=
        (owned_fresh_iff _).mpr ⟨fun he => hspecial (Or.inl he),gv2,gv3⟩
      have hcfresh : fresh (g c) := (owned_fresh_iff _).mpr
        ⟨fun he => hspecial (Or.inr (Or.inl he)),gc2,fun he => hspecial (Or.inr (Or.inr he))⟩
      have huvc (x) (hx : x ∈ U) : fresh (g x) := by
        simp only [U,Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with he | he | he
        · simpa only [he] using hgu
        · simpa only [he] using hvfresh
        · simpa only [he] using hcfresh
      obtain ⟨k,hk,hm⟩ := hrealise g hgfix huvc
      exact ⟨k,hk,fun a ha b hb => hm a b ha hb⟩
  have hleft (x) (hx : x ∉ B) : x ∈ A ∪ T := by
    by_cases he : x ∈ A
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ ((hpart x).mpr ⟨he,hx⟩)
  have hright (x) (hx : x ∉ A) : x ∈ B ∪ T := by
    by_cases he : x ∈ B
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ ((hpart x).mpr ⟨hx,he⟩)
  have hcolour := Glue.partition_glue G 6 A B k g hsep
    (fun x hx y hy had => hk x y (hleft x hx) (hleft y hy) had)
    (fun x hx y hy had => hg x (hright x hx) y (hright y hy) had)
    (fun x hxA hxB y hyA hyB =>
      hmatch x ((hpart x).mpr ⟨hxA,hxB⟩) y ((hpart y).mpr ⟨hyA,hyB⟩))
  have hnc : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | exact hcrit.2
    | exact hcrit.not_colorable
    | (cases hcrit; assumption)
    | (unfold SevenColour.CriticalAt at hcrit; tauto)
  exact hnc hcolour

end PaperFour.TransferOwnedArmsCloseReferenceCase

#print axioms PaperFour.TransferOwnedArmsCloseReferenceCase.transfer_owned_arms_close_reference_case
