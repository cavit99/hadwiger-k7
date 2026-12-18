import PaperFour.FixedContract
import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.Glue

namespace PaperFour.CycleMarkedPresplitComponentObstruction
open C21 C21.Graph Finset
open scoped Classical
theorem cycle_marked_presplit_component_obstruction : ∀ (G : Graph) (T A B U S : Finset (Fin G.n)) (x y z t : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let P := ({x,z} : Finset (Fin G.n)); let own := fun (M : Finset (Finset (Fin G.n))) => ∃ d : Fin G.n → Fin 6, (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → d a ≠ d b) ∧ (∀ a ∈ T, ∀ b ∈ T, a ≠ b → (d a = d b ↔ ∃ J ∈ M, a ∈ J ∧ b ∈ J)); SevenColour.CriticalAt 6 G → G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) → [x,y,z,t].Nodup → T = U ∪ {x,y,z,t} → Disjoint U {x,y,z,t} → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → G.graph.Adj x y → (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b) → (∀ u ∈ U, f u = 0) → f x = 1 → f z = 1 → f t = 1 → f y = 2 → S ⊆ D → S ∩ T = P → (∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun v => v ∈ S) a b) → (∀ a ∈ S, f a = 1 ∨ f a = 3) → own {U,P} → own {U,P,{y,t}} → ¬ (∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun a => a ∈ D ∧ (f a = 0 ∨ f a = 4 ∨ f a = 5)) u v) := by
  classical
  intro G T A B U S x y z t f D P own hcrit hsep hcover hnd hT hdU hcard
    halpha hedge hf hU hfx hfz hft hfy hSD hST hSpath hSpal ho₀ ho₁ hpath
  have hne : x ≠ y ∧ x ≠ z ∧ x ≠ t ∧ y ≠ z ∧ y ≠ t ∧ z ≠ t := by
    simp [List.nodup_cons] at hnd
    tauto
  obtain ⟨hxy, hxz, hxt, hyz, hyt, hzt⟩ := hne
  have hUT : U ⊆ T := fun a ha => hT.symm ▸ mem_union_left _ ha
  have hxT : x ∈ T := by simp [hT]
  have hyT : y ∈ T := by simp [hT]
  have hzT : z ∈ T := by simp [hT]
  have htT : t ∈ T := by simp [hT]
  have hPT : P ⊆ T := by
    intro a ha
    simp only [P, mem_insert, mem_singleton] at ha
    rcases ha with e | e
    · exact e.symm ▸ hxT
    · exact e.symm ▸ hzT
  have hcases (a) (ha : a ∈ T) : a ∈ U ∨ a = x ∨ a = y ∨ a = z ∨ a = t := by
    rw [hT] at ha
    rcases mem_union.mp ha with hu | hm
    · exact Or.inl hu
    · exact Or.inr (by simpa only [mem_insert, mem_singleton] using hm)
  have hnotU (a) (ha : a ∈ ({x,y,z,t} : Finset (Fin G.n))) : a ∉ U :=
    fun hu => Finset.disjoint_left.mp hdU hu ha
  have hxU : x ∉ U := hnotU x (by simp)
  have hyU : y ∉ U := hnotU y (by simp)
  have hzU : z ∉ U := hnotU z (by simp)
  have htU : t ∉ U := hnotU t (by simp)
  have hyP : y ∉ P := by simp [P, Ne.symm hxy, hyz]
  have htP : t ∉ P := by simp [P, Ne.symm hxt, Ne.symm hzt]
  have hxP : x ∈ P := by simp [P]
  have hzP : z ∈ P := by simp [P]
  have hUP (a) (hu : a ∈ U) : a ∉ P := by
    intro hp
    simp only [P, mem_insert, mem_singleton] at hp
    rcases hp with e | e
    · exact hxU (e ▸ hu)
    · exact hzU (e ▸ hu)
  have hTD : T ⊆ D := fun _ ha => mem_union_right _ ha
  have hABT : Disjoint A (B ∪ T) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rcases mem_union.mp hb with hb | ht
    · exact Finset.disjoint_left.mp hsep.1 ha hb
    · exact ((hcover a).mp ht).1 ha
  have hBT : Disjoint B T := by
    rw [Finset.disjoint_left]
    exact fun a hb ht => ((hcover a).mp ht).2 hb
  have htraceS (a) (ha : a ∈ T) : a ∈ S ↔ a ∈ P := by
    rw [← hST]
    simp [ha]
  have hfP (a) (ha : a ∈ P) : f a = 1 := by
    simp only [P, mem_insert, mem_singleton] at ha
    rcases ha with e | e
    · rw [e, hfx]
    · rw [e, hfz]
  have hA : A.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hempty
    have hflat (a) (ha : a ∈ S) : f a = 1 := by
      have hat : a ∈ T := by simpa [D, hempty] using hSD ha
      exact hfP a ((htraceS a hat).mp ha)
    have heq : ∀ {a b : Fin G.n}, Within G.graph (fun v => v ∈ S) a b → a = b := by
      intro a b p
      induction p with
      | refl => rfl
      | step q adj hb ih =>
        exact (hf _ (hSD q.finish) _ (hSD hb) adj
          ((hflat _ q.finish).trans (hflat _ hb).symm)).elim
    exact hxz (heq (hSpath x ((htraceS x hxT).mpr hxP) z ((htraceS z hzT).mpr hzP)))
  have hUn : U.Nonempty := Finset.card_pos.mp (by rw [hcard]; decide)
  obtain ⟨u, hu⟩ := hUn
  have huT := hUT hu
  have huP := hUP u hu
  have hux : u ≠ x := fun e => hxU (e ▸ hu)
  have huy : u ≠ y := fun e => hyU (e ▸ hu)
  have hut : u ≠ t := fun e => htU (e ▸ hu)
  let C := D.filter (fun a =>
    Within G.graph (fun v => v ∈ D ∧ (f v = 0 ∨ f v = 4 ∨ f v = 5)) u a)
  have hCm (a) : a ∈ C ↔
      Within G.graph (fun v => v ∈ D ∧ (f v = 0 ∨ f v = 4 ∨ f v = 5)) u a := by
    simp only [C, mem_filter]
    exact ⟨And.right, fun p => ⟨p.finish.1, p⟩⟩
  have hCD : C ⊆ D := fun a ha => ((hCm a).mp ha).finish.1
  have hn₁ : ¬ ((1 : Fin 6) = 0 ∨ (1 : Fin 6) = 4 ∨ (1 : Fin 6) = 5) := by decide
  have hn₂ : ¬ ((2 : Fin 6) = 0 ∨ (2 : Fin 6) = 4 ∨ (2 : Fin 6) = 5) := by decide
  have hn₃ : ¬ ((3 : Fin 6) = 0 ∨ (3 : Fin 6) = 4 ∨ (3 : Fin 6) = 5) := by decide
  have htraceC (a) (ha : a ∈ T) : a ∈ C ↔ a ∈ U := by
    refine ⟨fun hc => ?_, fun haU => (hCm a).mpr (hpath u hu a haU)⟩
    have hp := ((hCm a).mp hc).finish.2
    rcases hcases a ha with haU | e | e | e | e
    · exact haU
    · rw [e, hfx] at hp
      exact (hn₁ hp).elim
    · rw [e, hfy] at hp
      exact (hn₂ hp).elim
    · rw [e, hfz] at hp
      exact (hn₁ hp).elim
    · rw [e, hft] at hp
      exact (hn₁ hp).elim
  have hroot (a)
      (p : Within G.graph (fun v => v ∈ D ∧ (f v = 0 ∨ f v = 4 ∨ f v = 5)) u a) :
      Within G.graph (fun v => v ∈ C) u a := by
    induction p with
    | refl h => exact .refl ((hCm u).mpr (.refl h))
    | step q adj hb ih => exact .step ih adj ((hCm _).mpr (.step q adj hb))
  have hCpath : ∀ a ∈ C, ∀ b ∈ C, Within G.graph (fun v => v ∈ C) a b := by
    intro a ha b hb
    exact (hroot a ((hCm a).mp ha)).reverse.trans (hroot b ((hCm b).mp hb))
  have hCS : Disjoint C S := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have hp := ((hCm a).mp ha).finish.2
    rcases hSpal a hb with e | e
    · rw [e] at hp
      exact hn₁ hp
    · rw [e] at hp
      exact hn₃ hp
  have hind (I : Finset (Fin G.n)) (hI : I ⊆ D) (k : Fin 6)
      (hk : ∀ a ∈ I, f a = k) : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
    intro a ha b hb _ e
    exact hf a (hI ha) b (hI hb) e ((hk a ha).trans (hk b hb).symm)
  have hCind : G.graph.IsIndepSet (↑(C ∩ T) : Set (Fin G.n)) :=
    hind (C ∩ T) (fun _ ha => hTD (mem_inter.mp ha).2) 0 (fun a ha =>
      hU a ((htraceC a (mem_inter.mp ha).2).mp (mem_inter.mp ha).1))
  have hSind : G.graph.IsIndepSet (↑(S ∩ T) : Set (Fin G.n)) :=
    hind (S ∩ T) (fun _ ha => hTD (mem_inter.mp ha).2) 1 (fun a ha =>
      hfP a ((htraceS a (mem_inter.mp ha).2).mp (mem_inter.mp ha).1))
  have hsingle (w : Fin G.n) (hw : w ∈ T) :
      ({w} : Finset (Fin G.n)) ⊆ D ∧
      (∀ a ∈ ({w} : Finset (Fin G.n)), ∀ b ∈ ({w} : Finset (Fin G.n)),
        Within G.graph (fun v => v ∈ ({w} : Finset (Fin G.n))) a b) ∧
      G.graph.IsIndepSet (↑(({w} : Finset (Fin G.n)) ∩ T) : Set (Fin G.n)) := by
    refine ⟨?_, ?_, hind _ (fun _ ha => hTD (mem_inter.mp ha).2) (f w) ?_⟩
    · intro a ha
      rw [mem_singleton.mp ha]
      exact hTD hw
    · intro a ha b hb
      rw [mem_singleton.mp ha, mem_singleton.mp hb]
      exact .refl (by simp)
    · intro a ha
      rw [mem_singleton.mp (mem_inter.mp ha).1]
  let R : Finset (Fin G.n) := {u,x,y,t}
  let r : Fin G.n → Fin G.n := fun a => if a ∈ U then u else if a ∈ P then x else a
  let M : Fin G.n → Finset (Fin G.n) := fun i =>
    if i = u then C else if i = x then S else {i}
  have hMu : M u = C := by simp [M]
  have hMx : M x = S := by simp [M, Ne.symm hux]
  have hMy : M y = {y} := by simp [M, Ne.symm huy, Ne.symm hxy]
  have hMt : M t = {t} := by simp [M, Ne.symm hut, Ne.symm hxt]
  have hru (a) (ha : a ∈ U) : r a = u := ite_eq_left ha
  have hrp (a) (ha : a ∈ P) : r a = x := by
    have hn : a ∉ U := fun h => hUP a h ha
    simp only [r, ite_eq_right hn, ite_eq_left ha]
  have hrout (a) (haU : a ∉ U) (haP : a ∉ P) : r a = a := by
    simp only [r, ite_eq_right haU, ite_eq_right haP]
  have hry := hrout y hyU hyP
  have hrt := hrout t htU htP
  have hRcases (i) (hi : i ∈ R) : i = u ∨ i = x ∨ i = y ∨ i = t := by
    simpa only [R, mem_insert, mem_singleton] using hi
  have hRsub : R ⊆ T := by
    intro i hi
    rcases hRcases i hi with e | e | e | e
    · exact e.symm ▸ huT
    · exact e.symm ▸ hxT
    · exact e.symm ▸ hyT
    · exact e.symm ▸ htT
  have hrR : ∀ a ∈ T, r a ∈ R := by
    intro a ha
    rcases hcases a ha with haU | e | e | e | e
    · simp [R, hru a haU]
    · simp [R, e, hrp x hxP]
    · simp [R, e, hry]
    · simp [R, e, hrp z hzP]
    · simp [R, e, hrt]
  have hrfix : ∀ i ∈ R, r i = i := by
    intro i hi
    rcases hRcases i hi with e | e | e | e <;> rw [e]
    · exact hru u hu
    · exact hrp x hxP
    · exact hry
    · exact hrt
  have hruiff (a) : r a = u ↔ a ∈ U := by
    refine ⟨fun e => ?_, hru a⟩
    by_cases ha : a ∈ U
    · exact ha
    · by_cases hp : a ∈ P
      · exact (hux (e.symm.trans (hrp a hp))).elim
      · exact ((hrout a ha hp).symm.trans e).symm ▸ hu
  have hrpiff (a) : r a = x ↔ a ∈ P := by
    refine ⟨fun e => ?_, hrp a⟩
    by_cases hp : a ∈ P
    · exact hp
    · by_cases ha : a ∈ U
      · exact (hux ((hru a ha).symm.trans e)).elim
      · exact ((hrout a ha hp).symm.trans e).symm ▸ hxP
  have hrother (a w) (huw : u ≠ w) (hxw : x ≠ w) (hw : r w = w) :
      r a = w ↔ a = w := by
    refine ⟨fun e => ?_, fun e => by rw [e, hw]⟩
    by_cases ha : a ∈ U
    · exact (huw ((hru a ha).symm.trans e)).elim
    · by_cases hp : a ∈ P
      · exact (hxw ((hrp a hp).symm.trans e)).elim
      · exact (hrout a ha hp).symm.trans e
  have htrace (a) (ha : a ∈ T) (i) (hi : i ∈ R) : a ∈ M i ↔ r a = i := by
    rcases hRcases i hi with e | e | e | e
    · rw [e, hMu]
      exact (htraceC a ha).trans (hruiff a).symm
    · rw [e, hMx]
      exact (htraceS a ha).trans (hrpiff a).symm
    · rw [e, hMy, mem_singleton]
      exact (hrother a y huy hxy hry).symm
    · rw [e, hMt, mem_singleton]
      exact (hrother a t hut hxt hrt).symm
  have hMdata : ∀ i ∈ R, M i ⊆ A ∪ T ∧
      (∀ a ∈ T, a ∈ M i ↔ r a = i) ∧
      (∀ a ∈ M i, ∀ b ∈ M i, Within G.graph (fun v => v ∈ M i) a b) ∧
      G.graph.IsIndepSet (↑(M i ∩ T) : Set (Fin G.n)) := by
    intro i hi
    refine ⟨?_, fun a ha => htrace a ha i hi, ?_⟩
    · rcases hRcases i hi with e | e | e | e
      · rw [e, hMu]
        exact hCD
      · rw [e, hMx]
        exact hSD
      · rw [e, hMy]
        exact (hsingle y hyT).1
      · rw [e, hMt]
        exact (hsingle t htT).1
    · rcases hRcases i hi with e | e | e | e
      · rw [e, hMu]
        exact ⟨hCpath, hCind⟩
      · rw [e, hMx]
        exact ⟨hSpath, hSind⟩
      · rw [e, hMy]
        exact (hsingle y hyT).2
      · rw [e, hMt]
        exact (hsingle t htT).2
  have hlarge (i) (hi : i ∈ R) (a) (ha : a ∉ T) (ham : a ∈ M i) :
      i = u ∨ i = x := by
    rcases hRcases i hi with e | e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · rw [e, hMy] at ham
      exact (ha ((mem_singleton.mp ham).symm ▸ hyT)).elim
    · rw [e, hMt] at ham
      exact (ha ((mem_singleton.mp ham).symm ▸ htT)).elim
  have hMdis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (M i) (M j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro a hai haj
    by_cases ha : a ∈ T
    · exact hij (((htrace a ha i hi).mp hai).symm.trans ((htrace a ha j hj).mp haj))
    · rcases hlarge i hi a ha hai with ei | ei <;>
        rcases hlarge j hj a ha haj with ej | ej
      · exact hij (ei.trans ej.symm)
      · rw [ei, hMu] at hai
        rw [ej, hMx] at haj
        exact Finset.disjoint_left.mp hCS hai haj
      · rw [ei, hMx] at hai
        rw [ej, hMu] at haj
        exact Finset.disjoint_left.mp hCS haj hai
      · exact hij (ei.trans ej.symm)
  obtain ⟨g, hg, hgsame, _⟩ :=
    RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T R r M hcrit hABT hBT hA hRsub hrR hrfix hMdata hMdis
  have hdom (a) (ha : a ∈ T) (hna : a ∉ U) : ∃ b ∈ U, G.graph.Adj b a := by
    by_contra hn
    have hsub : insert a U ⊆ T := by
      intro b hb
      rcases mem_insert.mp hb with e | hb
      · exact e.symm ▸ ha
      · exact hUT hb
    have hind' : G.graph.IsIndepSet (↑(insert a U) : Set (Fin G.n)) := by
      intro b hb c hc hbc e
      change b ∈ insert a U at hb
      change c ∈ insert a U at hc
      rcases mem_insert.mp hb with eb | hb <;> rcases mem_insert.mp hc with ec | hc
      · exact hbc (eb.trans ec.symm)
      · exact hn ⟨c, hc, eb ▸ e.symm⟩
      · exact hn ⟨b, hb, ec ▸ e⟩
      · exact hf b (hTD (hUT hb)) c (hTD (hUT hc)) e
          ((hU b hb).trans (hU c hc).symm)
    have hle := halpha (insert a U) hsub hind'
    have hs : (insert a U).card = 4 := by
      first
      | rw [Finset.card_insert_of_notMem hna, hcard]
      | rw [Finset.card_insert_of_not_mem hna, hcard]
      | simp [hna, hcard]
    exact (by decide : ¬ (4 : ℕ) ≤ 3) (hs ▸ hle)
  have hgu (a) (ha : a ∈ U) : g a = g u :=
    hgsame a (hUT ha) u huT ((hru a ha).trans (hru u hu).symm)
  have hgp (a) (ha : a ∈ P) : g a = g x :=
    hgsame a (hPT ha) x hxT ((hrp a ha).trans (hrp x hxP).symm)
  have hgU (a) (ha : a ∈ T) (hna : a ∉ U) : g u ≠ g a := by
    obtain ⟨b, hb, e⟩ := hdom a ha hna
    exact fun he => hg b (mem_union_right _ (hUT hb)) a (mem_union_right _ ha) e
      ((hgu b hb).trans he)
  have hguX := hgU x hxT hxU
  have hguY := hgU y hyT hyU
  have hguT := hgU t htT htU
  have hgxy := hg x (mem_union_right _ hxT) y (mem_union_right _ hyT) hedge
  have hnorm (d : Fin G.n → Fin 6) (hdu : ∀ a ∈ U, d a = d u)
      (hdp : ∀ a ∈ P, d a = d x) (a : Fin G.n) : d a = d (r a) := by
    by_cases ha : a ∈ U
    · exact (hdu a ha).trans (congrArg d (hru a ha).symm)
    · by_cases hp : a ∈ P
      · exact (hdp a hp).trans (congrArg d (hrp a hp).symm)
      · exact congrArg d (hrout a ha hp).symm
  have hbad : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | exact hcrit.not_colorable
    | exact hcrit.notColorable
    | unfold SevenColour.CriticalAt at hcrit
      exact hcrit.1
    | exact?
  have hfinish (d : Fin G.n → Fin 6)
      (hd : ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → d a ≠ d b)
      (hdu : ∀ a ∈ U, d a = d u) (hdp : ∀ a ∈ P, d a = d x)
      (hduX : d u ≠ d x) (hduY : d u ≠ d y) (hduT : d u ≠ d t)
      (hdxy : d x ≠ d y)
      (hdxt : d x = d t ↔ g x = g t) (hdyt : d y = d t ↔ g y = g t) : False := by
    have hrep : ∀ i ∈ R, ∀ j ∈ R, d i = d j ↔ g i = g j := by
      intro i hi j hj
      rcases hRcases i hi with ei | ei | ei | ei <;>
        rcases hRcases j hj with ej | ej | ej | ej <;> subst i <;> subst j
      all_goals
        first
        | exact hdxt
        | exact hdyt
        | exact eq_comm.trans (hdxt.trans eq_comm)
        | exact eq_comm.trans (hdyt.trans eq_comm)
        | simp only [hduX, hduY, hduT, hdxy, hguX, hguY, hguT, hgxy,
            Ne.symm hduX, Ne.symm hduY, Ne.symm hduT, Ne.symm hdxy,
            Ne.symm hguX, Ne.symm hguY, Ne.symm hguT, Ne.symm hgxy, iff_self]
    apply hbad
    refine Glue.partition_glue G 6 A B d g hsep ?_ ?_ ?_
    · have hm (a) (ha : a ∉ B) : a ∈ D := by
        by_cases haA : a ∈ A
        · exact mem_union_left _ haA
        · exact hTD ((hcover a).mpr ⟨haA, ha⟩)
      exact fun a ha b hb e => hd a (hm a ha) b (hm b hb) e
    · have hm (a) (ha : a ∉ A) : a ∈ B ∪ T := by
        by_cases haB : a ∈ B
        · exact mem_union_left _ haB
        · exact mem_union_right _ ((hcover a).mpr ⟨ha, haB⟩)
      exact fun a ha b hb e => hg a (hm a ha) b (hm b hb) e
    · intro a haA haB b hbA hbB
      have ha := (hcover a).mpr ⟨haA, haB⟩
      have hb := (hcover b).mpr ⟨hbA, hbB⟩
      have hda := hnorm d hdu hdp a
      have hdb := hnorm d hdu hdp b
      have hga := hnorm g hgu hgp a
      have hgb := hnorm g hgu hgp b
      constructor
      · intro e
        exact hga.trans ((hrep _ (hrR a ha) _ (hrR b hb)).mp
          (hda.symm.trans (e.trans hdb)) |>.trans hgb.symm)
      · intro e
        exact hda.trans ((hrep _ (hrR a ha) _ (hrR b hb)).mpr
          (hga.symm.trans (e.trans hgb)) |>.trans hdb.symm)
  by_cases hgxt : g x = g t
  · have hgyt : g y ≠ g t := fun e => hgxy (hgxt.trans e.symm)
    refine hfinish f hf (fun a ha => (hU a ha).trans (hU u hu).symm)
      (fun a ha => (hfP a ha).trans hfx.symm) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hU u hu, hfx]
      decide
    · rw [hU u hu, hfy]
      decide
    · rw [hU u hu, hft]
      decide
    · exact hf x (hTD hxT) y (hTD hyT) hedge
    · exact ⟨fun _ => hgxt, fun _ => hfx.trans hft.symm⟩
    · have hnyt : f y ≠ f t := by rw [hfy, hft]; decide
      simp only [hnyt, hgyt, iff_self]
  · let K : Finset (Fin G.n) := {y,t}
    let N : Finset (Finset (Fin G.n)) :=
      if g y = g t then {U,P,K} else {U,P}
    have ho : own N := by
      by_cases h : g y = g t
      · simpa only [N, K, ite_eq_left h] using ho₁
      · simpa only [N, ite_eq_right h] using ho₀
    obtain ⟨d, hd, hde⟩ := ho
    have htable (a) (ha : a ∈ T) (b) (hb : b ∈ T) (hne : a ≠ b) :
        d a = d b ↔
          (a ∈ U ∧ b ∈ U) ∨ (a ∈ P ∧ b ∈ P) ∨ (g y = g t ∧ a ∈ K ∧ b ∈ K) := by
      rw [hde a ha b hb hne]
      by_cases h : g y = g t
      · simp only [N, h, ite_true, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨J, hJ, haJ, hbJ⟩
          rcases hJ with e | e | e <;> subst J
          · exact Or.inl ⟨haJ, hbJ⟩
          · exact Or.inr (Or.inl ⟨haJ, hbJ⟩)
          · exact Or.inr (Or.inr ⟨haJ, hbJ⟩)
        · rintro (hU' | hP' | hK')
          · exact ⟨U, Or.inl rfl, hU'.1, hU'.2⟩
          · exact ⟨P, Or.inr (Or.inl rfl), hP'.1, hP'.2⟩
          · exact ⟨K, Or.inr (Or.inr rfl), hK'.1, hK'.2⟩
      · simp only [N, h, ite_false, false_and, or_false, mem_insert, mem_singleton]
        constructor
        · rintro ⟨J, hJ, haJ, hbJ⟩
          rcases hJ with e | e <;> subst J
          · exact Or.inl ⟨haJ, hbJ⟩
          · exact Or.inr ⟨haJ, hbJ⟩
        · rintro (hU' | hP')
          · exact ⟨U, Or.inl rfl, hU'.1, hU'.2⟩
          · exact ⟨P, Or.inr rfl, hP'.1, hP'.2⟩
    have hdu (a) (ha : a ∈ U) : d a = d u := by
      by_cases e : a = u
      · rw [e]
      · exact (htable a (hUT ha) u huT e).mpr (Or.inl ⟨ha, hu⟩)
    have hdp (a) (ha : a ∈ P) : d a = d x := by
      by_cases e : a = x
      · rw [e]
      · exact (htable a (hPT ha) x hxT e).mpr (Or.inr (Or.inl ⟨ha, hxP⟩))
    refine hfinish d hd hdu hdp ?_ ?_ ?_ ?_ ?_ ?_
    · simp [htable u huT x hxT hux, hxU, huP, K, huy, hut]
    · simp [htable u huT y hyT huy, hyU, huP, K, huy, hut]
    · simp [htable u huT t htT hut, htU, huP, K, huy, hut]
    · simp [htable x hxT y hyT hxy, hxU, hyP, K, hxy, hxt]
    · simp [htable x hxT t htT hxt, hxU, htP, K, hxy, hxt, hgxt]
    · simp [htable y hyT t htT hyt, hyU, hyP, K]

end PaperFour.CycleMarkedPresplitComponentObstruction

#print axioms PaperFour.CycleMarkedPresplitComponentObstruction.cycle_marked_presplit_component_obstruction
