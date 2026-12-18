import PaperFour.ReversibleEndpointBagsAlongRim
import PaperFour.FixedContract
import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.Glue
import PaperFour.WalkNodup

namespace PaperFour.ReversibleParallelRoutePartitionConflict
open C21 C21.Graph Finset
open scoped Classical
theorem reversible_parallel_route_partition_conflict : ∀ (G : Graph) (T A B U P R X Y F K : Finset (Fin G.n)) (y t : Fin G.n), let D := A ∪ T; let conn := fun (J : Finset (Fin G.n)) => ∀ a ∈ J, ∀ b ∈ J, Within G.graph (fun v => v ∈ J) a b; let own := fun (E : Finset (Fin G.n)) (M : Finset (Finset (Fin G.n))) => ∃ f : Fin G.n → Fin 6, (∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → f a ≠ f b) ∧ (∀ a ∈ T, ∀ b ∈ T, a ≠ b → (f a = f b ↔ ∃ J ∈ M, a ∈ J ∧ b ∈ J)); SevenColour.CriticalAt 6 G → G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) → T = U ∪ P ∪ {y,t} → Disjoint U (P ∪ {y,t}) → Disjoint P {y,t} → y ≠ t → U.card = 3 → P.card = 2 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → (∃ p ∈ P, G.graph.Adj y p) → R ⊆ D → R ∩ T = P → conn R → X ∪ Y ⊆ D \ R → (X ∪ Y) ∩ T = U → conn X → conn Y → F ⊆ D \ (R ∪ X ∪ Y) → y ∈ F → t ∈ F → conn F → K ⊆ D \ R → Disjoint F K → conn K → (K ∩ X).Nonempty → (K ∩ Y).Nonempty → own A {U,P} → own A {U,insert t P} → False := by
  intro G T A B U P R X Y F K y t
  dsimp only
  intro hc hsep hT hcover hUP hPyt hyt hUc hPc hmax hyp hR hRT hRc
    hXY hXYT hXc hYc hF hyF htF hFc hK hFK hKc hKX hKY ho₀ ho₁
  let D := A ∪ T
  let conn := fun (J : Finset (Fin G.n)) =>
    ∀ a ∈ J, ∀ b ∈ J, Within G.graph (fun v => v ∈ J) a b
  let own := fun (Q : Finset (Fin G.n)) =>
    ∃ f : Fin G.n → Fin 6,
      (∀ a ∈ A ∪ T, ∀ b ∈ A ∪ T, G.graph.Adj a b → f a ≠ f b) ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b →
        (f a = f b ↔ ∃ J ∈ ({U,Q} : Finset (Finset (Fin G.n))), a ∈ J ∧ b ∈ J))
  have hinter (I J : Finset (Fin G.n)) (h : I ∩ T = J) (v : Fin G.n)
      (hv : v ∈ T) : v ∈ I ↔ v ∈ J := by
    rw [← h, Finset.mem_inter]
    exact ⟨fun hm => ⟨hm, hv⟩, And.left⟩
  have hUT : U ⊆ T := by
    intro v hv
    rw [hcover]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hv)))
  have hPT : P ⊆ T := by
    intro v hv
    rw [hcover]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hv)))
  have hyT : y ∈ T := by rw [hcover]; simp
  have htT : t ∈ T := by rw [hcover]; simp
  have hclasses (v : Fin G.n) (hv : v ∈ T) :
      v ∈ U ∨ v ∈ P ∨ v = y ∨ v = t := by
    rw [hcover] at hv
    simpa only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc] using hv
  have hUPmem {v : Fin G.n} (hv : v ∈ U) : v ∉ P :=
    fun hp => Finset.disjoint_left.mp hUP hv (Finset.mem_union.mpr (Or.inl hp))
  have hyU : y ∉ U := fun hy => Finset.disjoint_left.mp hUP hy (by simp)
  have htU : t ∉ U := fun ht => Finset.disjoint_left.mp hUP ht (by simp)
  have hyP : y ∉ P := fun hy => Finset.disjoint_left.mp hPyt hy (by simp)
  have htP : t ∉ P := fun ht => Finset.disjoint_left.mp hPyt ht (by simp)
  have hUxy : U ⊆ X ∪ Y := by
    intro v hv
    exact (hinter _ _ hXYT v (hUT hv)).2 hv
  have hPR : P ⊆ R := by
    intro v hv
    exact (hinter _ _ hRT v (hPT hv)).2 hv
  have hFR : Disjoint F R := Finset.disjoint_left.mpr (by
    intro v hv hr
    exact (Finset.mem_sdiff.mp (hF hv)).2
      (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hr)))))
  have hFxy : Disjoint F (X ∪ Y) := Finset.disjoint_left.mpr (by
    intro v hv hxy
    rcases Finset.mem_union.mp hxy with hx | hy
    · exact (Finset.mem_sdiff.mp (hF hv)).2
        (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx))))
    · exact (Finset.mem_sdiff.mp (hF hv)).2 (Finset.mem_union.mpr (Or.inr hy)))
  have hFT : F ∩ T = {y,t} := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvF, hvT⟩ := Finset.mem_inter.mp hv
      rcases hclasses v hvT with hu | hp | he | he
      · exact (Finset.disjoint_left.mp hFxy hvF (hUxy hu)).elim
      · exact (Finset.disjoint_left.mp hFR hvF (hPR hp)).elim
      · simp [he]
      · simp [he]
    · intro hv
      rcases (show v = y ∨ v = t by simpa using hv) with he | he
      · rw [he]
        exact Finset.mem_inter.mpr ⟨hyF, hyT⟩
      · rw [he]
        exact Finset.mem_inter.mpr ⟨htF, htT⟩
  have hwalk (a b : Fin G.n) (h : Within G.graph (fun v => v ∈ F) a b) :
      ∃ l : G.graph.Walk b a, l.support.toFinset ⊆ F := by
    induction h with
    | refl ha =>
      refine ⟨.nil, ?_⟩
      intro v hv
      simp [SimpleGraph.Walk.support] at hv
      subst v
      exact ha
    | step q adj hz ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨.cons adj.symm l, ?_⟩
      intro v hv
      simp only [List.mem_toFinset, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with he | hm
      · rw [he]
        exact hz
      · exact hl (List.mem_toFinset.mpr hm)
  have hsingle (v : Fin G.n) : conn {v} := by
    intro a ha b hb
    have hea : a = v := by simpa using ha
    have heb : b = v := by simpa using hb
    rw [hea, heb]
    exact .refl (by simp)
  obtain ⟨l, hl⟩ := hwalk t y (hFc t htF y hyF)
  have hends : ({y} : Finset (Fin G.n)) ∪ {t} ⊆ F := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rw [Finset.mem_singleton.mp hv]
      exact hyF
    · rw [Finset.mem_singleton.mp hv]
      exact htF
  obtain ⟨H, hyH₀, hHF, hHt, hHc, hHT, _, hEdge⟩ :=
    PaperFour.ReversibleEndpointBagsAlongRim.reversible_endpoint_bags_along_rim
      G T F {y} {t} y t l hyt hFT hl hends (by simp) (by simp)
      (by simpa using hyt) (hsingle y) (hsingle t)
  have hyH : y ∈ H := hyH₀ (by simp)
  let W := K ∪ (X ∪ Y)
  have hWin {v : Fin G.n} (hv : v ∈ W) : v ∈ D \ R := by
    rcases Finset.mem_union.mp hv with hk | hxy
    · exact hK hk
    · exact hXY hxy
  have hWF : Disjoint W F := Finset.disjoint_left.mpr (by
    intro v hv hf
    rcases Finset.mem_union.mp hv with hk | hxy
    · exact Finset.disjoint_left.mp hFK hf hk
    · exact Finset.disjoint_left.mp hFxy hf hxy)
  have hWT : W ∩ T = U := by
    ext v
    constructor
    · intro hv
      obtain ⟨hw, ht⟩ := Finset.mem_inter.mp hv
      rcases hclasses v ht with hu | hp | he | he
      · exact hu
      · exact ((Finset.mem_sdiff.mp (hWin hw)).2 (hPR hp)).elim
      · exact (Finset.disjoint_left.mp hWF hw (he.symm ▸ hyF)).elim
      · exact (Finset.disjoint_left.mp hWF hw (he.symm ▸ htF)).elim
    · intro hu
      exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr (hUxy hu)), hUT hu⟩
  have hWc : conn W := by
    obtain ⟨a, ha⟩ := hKX
    obtain ⟨b, hb⟩ := hKY
    obtain ⟨haK, haX⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbK, hbY⟩ := Finset.mem_inter.mp hb
    have wk : ∀ v ∈ K, v ∈ W := fun _ hv => Finset.mem_union.mpr (Or.inl hv)
    have wx : ∀ v ∈ X, v ∈ W := fun _ hv =>
      Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hv)))
    have wy : ∀ v ∈ Y, v ∈ W := fun _ hv =>
      Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hv)))
    have reach (v : Fin G.n) (hv : v ∈ W) :
        Within G.graph (fun z => z ∈ W) a v := by
      rcases Finset.mem_union.mp hv with hk | hxy
      · exact (hKc a haK v hk).mono wk
      · rcases Finset.mem_union.mp hxy with hx | hy
        · exact (hXc a haX v hx).mono wx
        · exact ((hKc a haK b hbK).mono wk).trans ((hYc b hbY v hy).mono wy)
    intro v hv w hw
    exact (reach v hv).reverse.trans (reach w hw)
  obtain ⟨f₀, hf₀, he₀⟩ := ho₀
  have hmono₀ (I : Finset (Fin G.n)) (hi : I ∈ ({U,P} : Finset (Finset (Fin G.n))))
      (hiT : I ⊆ T) : ∀ a ∈ I, ∀ b ∈ I, f₀ a = f₀ b := by
    intro a ha b hb
    by_cases he : a = b
    · rw [he]
    · exact (he₀ a (hiT ha) b (hiT hb) he).2 ⟨I, hi, ha, hb⟩
  have monoIndep (E I : Finset (Fin G.n)) (f : Fin G.n → Fin 6)
      (hp : ∀ a ∈ E, ∀ b ∈ E, G.graph.Adj a b → f a ≠ f b)
      (hi : I ⊆ E) (hm : ∀ a ∈ I, ∀ b ∈ I, f a = f b) :
      G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
    intro a ha b hb _ hab
    exact hp a (hi ha) b (hi hb) hab (hm a ha b hb)
  have hUind : G.graph.IsIndepSet (↑U : Set (Fin G.n)) :=
    monoIndep (A ∪ T) U f₀ hf₀ (fun _ hv => Finset.mem_union.mpr (Or.inr (hUT hv)))
      (hmono₀ U (by simp) hUT)
  have hPind : G.graph.IsIndepSet (↑P : Set (Fin G.n)) :=
    monoIndep (A ∪ T) P f₀ hf₀ (fun _ hv => Finset.mem_union.mpr (Or.inr (hPT hv)))
      (hmono₀ P (by simp) hPT)
  have hAne : A.Nonempty := by
    by_contra hn
    have hRP : R ⊆ P := by
      intro v hv
      rcases Finset.mem_union.mp (hR hv) with ha | ht
      · exact (hn ⟨v, ha⟩).elim
      · exact (hinter R P hRT v ht).1 hv
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hPc
    have same (v w : Fin G.n) (h : Within G.graph (fun z => z ∈ R) v w) : v = w := by
      induction h with
      | refl => rfl
      | step q adj hz ih =>
        exact (hf₀ _ (Finset.mem_union.mpr (Or.inr (hPT (hRP q.finish)))) _
          (Finset.mem_union.mpr (Or.inr (hPT (hRP hz)))) adj
          (hmono₀ P (by simp) hPT _ (hRP q.finish) _ (hRP hz))).elim
    exact hab (same a b (hRc a (hPR (by rw [he]; simp)) b (hPR (by rw [he]; simp))))
  obtain ⟨u, hu⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp, hyadj⟩ := hyp
  have hup : u ≠ p := fun e => hUPmem hu (e.symm ▸ hp)
  have huy : u ≠ y := fun e => hyU (e ▸ hu)
  have hut : u ≠ t := fun e => htU (e ▸ hu)
  have hpy : p ≠ y := fun e => hyP (e ▸ hp)
  have hpt : p ≠ t := fun e => htP (e ▸ hp)
  let S : Finset (Fin G.n) := {u,p,y,t}
  let r : Fin G.n → Fin G.n := fun v => if v ∈ U then u else if v ∈ P then p else v
  let M : Fin G.n → Finset (Fin G.n) := fun i =>
    if i = u then W else if i = p then R else if i = y then H else {t}
  have hrU (v) (hv : v ∈ U) : r v = u := by simp [r, hv]
  have hrP (v) (hv : v ∈ P) : r v = p := by
    simp [r, hv, show v ∉ U from fun h => hUPmem h hv]
  have hry : r y = y := by simp [r, hyU, hyP]
  have hrt : r t = t := by simp [r, htU, htP]
  have hmU : M u = W := by simp [M]
  have hmP : M p = R := by simp [M, hup.symm]
  have hmY : M y = H := by simp [M, huy.symm, hpy.symm]
  have hmT : M t = {t} := by simp [M, hut.symm, hpt.symm, hyt.symm]
  have hSc (i) (hi : i ∈ S) : i = u ∨ i = p ∨ i = y ∨ i = t := by
    simpa [S] using hi
  have hST : S ⊆ T := by
    intro i hi
    rcases hSc i hi with he | he | he | he <;> rw [he]
    · exact hUT hu
    · exact hPT hp
    · exact hyT
    · exact htT
  have hrS : ∀ v ∈ T, r v ∈ S := by
    intro v hv
    rcases hclasses v hv with h | h | h | h
    · simp [S, hrU v h]
    · simp [S, hrP v h]
    · simp [S, h, hry]
    · simp [S, h, hrt]
  have hrfix : ∀ i ∈ S, r i = i := by
    intro i hi
    rcases hSc i hi with he | he | he | he <;> rw [he]
    · exact hrU u hu
    · exact hrP p hp
    · exact hry
    · exact hrt
  have hlabel (v) (hv : v ∈ T) :
      (v ∈ U ↔ r v = u) ∧ (v ∈ P ↔ r v = p) ∧
        (v = y ↔ r v = y) ∧ (v = t ↔ r v = t) := by
    rcases hclasses v hv with h | h | h | h
    · have hny : v ≠ y := fun e => hyU (e ▸ h)
      have hnt : v ≠ t := fun e => htU (e ▸ h)
      simp [h, hUPmem h, hny, hnt, hrU v h, hup, huy, hut]
    · have hnU : v ∉ U := fun hvU => hUPmem hvU h
      have hny : v ≠ y := fun e => hyP (e ▸ h)
      have hnt : v ≠ t := fun e => htP (e ▸ h)
      simp [h, hnU, hny, hnt, hrP v h, hup.symm, hpy, hpt]
    · rw [h]
      simp [hyU, hyP, hry, huy.symm, hpy.symm, hyt]
    · rw [h]
      simp [htU, htP, hrt, hut.symm, hpt.symm, hyt.symm]
  have singleIndep (v : Fin G.n) :
      G.graph.IsIndepSet (↑({v} : Finset (Fin G.n)) : Set (Fin G.n)) := by
    intro a ha b hb hne
    have hea : a = v := by simpa using ha
    have heb : b = v := by simpa using hb
    exact (hne (hea.trans heb.symm)).elim
  have hdata : ∀ i ∈ S, M i ⊆ D ∧
      (∀ x ∈ T, x ∈ M i ↔ r x = i) ∧ conn (M i) ∧
      G.graph.IsIndepSet (↑(M i ∩ T) : Set (Fin G.n)) := by
    intro i hi
    rcases hSc i hi with he | he | he | he
    · rw [he, hmU]
      refine ⟨fun _ hv => (Finset.mem_sdiff.mp (hWin hv)).1, ?_, hWc, ?_⟩
      · exact fun v hv => (hinter W U hWT v hv).trans (hlabel v hv).1
      · simpa only [hWT] using hUind
    · rw [he, hmP]
      refine ⟨hR, ?_, hRc, ?_⟩
      · exact fun v hv => (hinter R P hRT v hv).trans (hlabel v hv).2.1
      · simpa only [hRT] using hPind
    · rw [he, hmY]
      refine ⟨fun _ hv => (Finset.mem_sdiff.mp (hF (hHF hv))).1, ?_, hHc, ?_⟩
      · intro v hv
        rw [hinter H {y} hHT v hv, Finset.mem_singleton]
        exact (hlabel v hv).2.2.1
      · simpa only [hHT] using singleIndep y
    · rw [he, hmT]
      refine ⟨?_, ?_, hsingle t, ?_⟩
      · intro v hv
        rw [Finset.mem_singleton.mp hv]
        exact Finset.mem_union.mpr (Or.inr htT)
      · intro v hv
        simpa only [Finset.mem_singleton] using (hlabel v hv).2.2.2
      · have htSub : ({t} : Finset (Fin G.n)) ⊆ T := by
          intro v hv
          rwa [Finset.mem_singleton.mp hv]
        simpa only [Finset.inter_eq_left.mpr htSub] using singleIndep t
  have hdWR : Disjoint W R := Finset.disjoint_left.mpr (by
    intro v hv hr
    exact (Finset.mem_sdiff.mp (hWin hv)).2 hr)
  have hdWH : Disjoint W H := Finset.disjoint_left.mpr (by
    intro v hv hh
    exact Finset.disjoint_left.mp hWF hv (hHF hh))
  have hdWt : Disjoint W {t} := Finset.disjoint_left.mpr (by
    intro v hv ht
    exact Finset.disjoint_left.mp hWF hv ((Finset.mem_singleton.mp ht).symm ▸ htF))
  have hdRH : Disjoint R H := Finset.disjoint_left.mpr (by
    intro v hv hh
    exact Finset.disjoint_left.mp hFR (hHF hh) hv)
  have hdRt : Disjoint R {t} := Finset.disjoint_left.mpr (by
    intro v hv ht
    exact Finset.disjoint_left.mp hFR ((Finset.mem_singleton.mp ht).symm ▸ htF) hv)
  have hdM : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (M i) (M j) := by
    intro i hi j hj hne
    rcases hSc i hi with ei | ei | ei | ei <;>
      rcases hSc j hj with ej | ej | ej | ej <;>
      rw [ei, ej] at hne ⊢ <;>
      simp only [hmU, hmP, hmY, hmT] <;>
      first | exact (hne rfl).elim | assumption | exact Disjoint.symm (by assumption)
  have hABT : Disjoint A (B ∪ T) := Finset.disjoint_left.mpr (by
    intro v ha hv
    rcases Finset.mem_union.mp hv with hb | ht
    · exact Finset.disjoint_left.mp hsep.1 ha hb
    · exact ((hT v).1 ht).1 ha)
  have hBT : Disjoint B T := Finset.disjoint_left.mpr (by
    intro v hb ht
    exact ((hT v).1 ht).2 hb)
  obtain ⟨f, hf, hfe, hfd⟩ :=
    PaperFour.RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T S r M hc hABT hBT hAne hST hrS hrfix hdata hdM
  have hfU (v) (hv : v ∈ U) : f v = f u :=
    hfe v (hUT hv) u (hUT hu) ((hrU v hv).trans (hrU u hu).symm)
  have hfP (v) (hv : v ∈ P) : f v = f p :=
    hfe v (hPT hv) p (hPT hp) ((hrP v hv).trans (hrP p hp).symm)
  have hfyp : f y ≠ f p := by
    apply hfd y hyT p (hPT hp)
    · simpa only [hry, hrP p hp] using hpy.symm
    · rw [hry, hrP p hp, hmY, hmP]
      exact ⟨y, hyH, p, hPR hp, hyadj⟩
  have hfyt : f y ≠ f t := by
    apply hfd y hyT t htT
    · simpa only [hry, hrt] using hyt
    · simpa only [hry, hrt, hmY, hmT] using hEdge
  have hfUexact (v) (hv : v ∈ T) : f v = f u ↔ v ∈ U := by
    refine ⟨?_, hfU v⟩
    intro he
    by_contra hnot
    have hiT : insert v U ⊆ T := by
      intro a ha
      rcases Finset.mem_insert.mp ha with ea | ha
      · rwa [ea]
      · exact hUT ha
    have hm (a) (ha : a ∈ insert v U) : f a = f u := by
      rcases Finset.mem_insert.mp ha with ea | ha
      · rw [ea]
        exact he
      · exact hfU a ha
    have hind := monoIndep (B ∪ T) (insert v U) f hf
      (fun _ ha => Finset.mem_union.mpr (Or.inr (hiT ha)))
      (fun a ha b hb => (hm a ha).trans (hm b hb).symm)
    have hle := hmax (insert v U) hiT hind
    have hcard : (insert v U).card = U.card + 1 := by
      first | exact Finset.card_insert_of_notMem hnot | exact Finset.card_insert_of_not_mem hnot
    omega
  have hpart (a b) (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b) :
      f a = f b ↔ (a ∈ U ∧ b ∈ U) ∨
        ((a ∈ P ∨ a = t ∧ f t = f p) ∧ (b ∈ P ∨ b = t ∧ f t = f p)) := by
    have haU := hfUexact a ha
    have hbU := hfUexact b hb
    have haP := hfP a
    have hbP := hfP b
    have haC := hclasses a ha
    have hbC := hclasses b hb
    grind
  have close (Q : Finset (Fin G.n))
      (hQ : ∀ v, v ∈ Q ↔ v ∈ P ∨ v = t ∧ f t = f p) (ho : own Q) : False := by
    obtain ⟨g, hg, hge⟩ := ho
    have hg' : ∀ a ∉ B, ∀ b ∉ B, G.graph.Adj a b → g a ≠ g b := by
      have hin (v) (hv : v ∉ B) : v ∈ A ∪ T := by
        by_cases ha : v ∈ A
        · exact Finset.mem_union.mpr (Or.inl ha)
        · exact Finset.mem_union.mpr (Or.inr ((hT v).2 ⟨ha, hv⟩))
      exact fun a ha b hb => hg a (hin a ha) b (hin b hb)
    have hf' : ∀ a ∉ A, ∀ b ∉ A, G.graph.Adj a b → f a ≠ f b := by
      have hin (v) (hv : v ∉ A) : v ∈ B ∪ T := by
        by_cases hb : v ∈ B
        · exact Finset.mem_union.mpr (Or.inl hb)
        · exact Finset.mem_union.mpr (Or.inr ((hT v).2 ⟨hv, hb⟩))
      exact fun a ha b hb => hf a (hin a ha) b (hin b hb)
    have hmatch : ∀ a ∉ A, a ∉ B → ∀ b ∉ A, b ∉ B → (g a = g b ↔ f a = f b) := by
      intro a haA haB b hbA hbB
      by_cases he : a = b
      · simp [he]
      have ha := (hT a).2 ⟨haA, haB⟩
      have hb := (hT b).2 ⟨hbA, hbB⟩
      rw [hge a ha b hb he, hpart a b ha hb he]
      constructor
      · rintro ⟨J, hJ, haJ, hbJ⟩
        rcases (show J = U ∨ J = Q by simpa using hJ) with ej | ej
        · rw [ej] at haJ hbJ
          exact Or.inl ⟨haJ, hbJ⟩
        · rw [ej] at haJ hbJ
          exact Or.inr ⟨(hQ a).1 haJ, (hQ b).1 hbJ⟩
      · rintro (⟨haU, hbU⟩ | ⟨haQ, hbQ⟩)
        · exact ⟨U, by simp, haU, hbU⟩
        · exact ⟨Q, by simp, (hQ a).2 haQ, (hQ b).2 hbQ⟩
    have hcol := PaperFour.Glue.partition_glue G 6 A B g f hsep hg' hf' hmatch
    first
    | exact hc.1 hcol
    | exact hc.2 hcol
    | exact hc.not_colorable hcol
    | exact hc.notColorable hcol
    | exact hc.noncolorable hcol
    | exact hc hcol
    | exact?
  by_cases he : f t = f p
  · apply close (insert t P) _ ho₁
    intro v
    simp [he, or_comm]
  · refine close P ?_ ⟨f₀, hf₀, he₀⟩
    intro v
    simp [he]

end PaperFour.ReversibleParallelRoutePartitionConflict

#print axioms PaperFour.ReversibleParallelRoutePartitionConflict.reversible_parallel_route_partition_conflict
