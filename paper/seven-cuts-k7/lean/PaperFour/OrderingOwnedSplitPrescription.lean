import PaperFour.RetainedColourFromOwnedCutPartition

namespace PaperFour.OrderingOwnedSplitPrescription
open C21 C21.Graph Finset
open scoped Classical
theorem ordering_owned_split_prescription : ∀ (G : Graph) (T A B U R L X Y : Finset (Fin G.n)) (p q z t : Fin G.n), let D := A ∪ T; let N := D \ (R ∪ L); let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w); let conn := fun (S : Finset (Fin G.n)) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b; let touch := fun (S S' : Finset (Fin G.n)) => ∃ a ∈ S, ∃ b ∈ S', G.graph.Adj a b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → [p,q,z,t].Nodup → T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → ¬ G.graph.Adj p q → R ⊆ D → L ⊆ D \ R → R ∩ T = {p,q} → L ∩ T = {z,t} → conn R → X ∪ Y = L → Disjoint X Y → z ∈ X → t ∈ Y → conn X → conn Y → touch X Y → (G.graph.Adj z p ∨ G.graph.Adj z q) → ∃ g : Fin G.n → Fin 6, (∀ a ∈ B ∪ T, ∀ b ∈ B ∪ T, G.graph.Adj a b → g a ≠ g b) ∧ g p = g q ∧ g z ≠ g p ∧ g z ≠ g t ∧ ((G.graph.Adj t p ∨ G.graph.Adj t q) → g t ≠ g p) ∧ (∀ u ∈ U, ∀ v ∈ U, C u = C v → g u = g v) ∧ (∀ u ∈ U, (g u = g p → ¬ touch (C u) R) ∧ (g u = g z → ¬ touch (C u) X) ∧ (g u = g t → ¬ touch (C u) Y)) := by
  classical
  intro G T A B U R L X Y p q z t D N C conn touch
  intro hc hsep hpart hA hnd hT hUT hindU hpq hRD hLD hRT hLT
  intro hRc hXY hdisXY hzX htY hXc hYc hXYtouch hzadj
  have ⟨hpz, hpt, hzt⟩ : p ≠ z ∧ p ≠ t ∧ z ≠ t := by
    simp [List.nodup_cons, not_or] at hnd
    tauto
  have hUs : U ⊆ T := by rw [hT]; exact Finset.subset_union_left
  have hpT : p ∈ T := by rw [hT]; simp
  have hqT : q ∈ T := by rw [hT]; simp
  have hzT : z ∈ T := by rw [hT]; simp
  have htT : t ∈ T := by rw [hT]; simp
  have hpR : p ∈ R := (mem_inter.mp (show p ∈ R ∩ T by rw [hRT]; simp)).1
  have hqR : q ∈ R := (mem_inter.mp (show q ∈ R ∩ T by rw [hRT]; simp)).1
  have hXL : X ⊆ L := by rw [← hXY]; exact Finset.subset_union_left
  have hYL : Y ⊆ L := by rw [← hXY]; exact Finset.subset_union_right
  have hUne : ∀ u ∈ U, u ≠ p ∧ u ≠ q ∧ u ≠ z ∧ u ≠ t := by
    intro u hu
    simpa only [mem_insert, mem_singleton, not_or] using
      (Finset.disjoint_left.mp hUT hu)
  have hRtrace : ∀ a ∈ T, a ∈ R → a = p ∨ a = q := by
    intro a ha hr
    have h := mem_inter.mpr ⟨hr, ha⟩
    rw [hRT] at h
    simpa only [mem_insert, mem_singleton] using h
  have hLtrace : ∀ a ∈ T, a ∈ L → a = z ∨ a = t := by
    intro a ha hl
    have h := mem_inter.mpr ⟨hl, ha⟩
    rw [hLT] at h
    simpa only [mem_insert, mem_singleton] using h
  have hXtrace : ∀ a ∈ T, a ∈ X → a = z := by
    intro a ha hx
    rcases hLtrace a ha (hXL hx) with e | e
    · exact e
    · subst a
      exact (Finset.disjoint_left.mp hdisXY hx htY).elim
  have hYtrace : ∀ a ∈ T, a ∈ Y → a = t := by
    intro a ha hy
    rcases hLtrace a ha (hYL hy) with e | e
    · subst a
      exact (Finset.disjoint_left.mp hdisXY hzX hy).elim
    · exact e
  have hUN : U ⊆ N := by
    intro u hu
    obtain ⟨hp, hq, hz, ht⟩ := hUne u hu
    refine mem_sdiff.mpr ⟨mem_union.mpr (Or.inr (hUs hu)), ?_⟩
    intro h
    rcases mem_union.mp h with hr | hl
    · exact (hRtrace u (hUs hu) hr).elim hp hq
    · exact (hLtrace u (hUs hu) hl).elim hz ht
  have hNU : ∀ a ∈ N, a ∈ T → a ∈ U := by
    intro a ha haT
    have hn := (mem_sdiff.mp ha).2
    rw [hT] at haT
    rcases mem_union.mp haT with hu | hs
    · exact hu
    · simp only [mem_insert, mem_singleton] at hs
      exfalso
      apply hn
      rcases hs with e | e | e | e
      · exact mem_union.mpr (Or.inl (e.symm ▸ hpR))
      · exact mem_union.mpr (Or.inl (e.symm ▸ hqR))
      · exact mem_union.mpr (Or.inr (e.symm ▸ hXL hzX))
      · exact mem_union.mpr (Or.inr (e.symm ▸ hYL htY))
  have hmemC : ∀ {a b}, b ∈ C a ↔ b ∈ N ∧
      Within G.graph (fun w => w ∈ N) a b := by
    intro a b
    exact mem_filter
  have hCN : ∀ a, C a ⊆ N := fun _ _ hb => (hmemC.mp hb).1
  have hself : ∀ a ∈ N, a ∈ C a := fun _ ha => hmemC.mpr ⟨ha, .refl ha⟩
  have hclass : ∀ {a b}, b ∈ C a → C b = C a := by
    intro a b hb
    have hab := (hmemC.mp hb).2
    ext v
    constructor <;> intro hv
    · obtain ⟨hvN, hbv⟩ := hmemC.mp hv
      exact hmemC.mpr ⟨hvN, hab.trans hbv⟩
    · obtain ⟨hvN, hav⟩ := hmemC.mp hv
      exact hmemC.mpr ⟨hvN, hab.reverse.trans hav⟩
  have hlift : ∀ {a b}, Within G.graph (fun w => w ∈ N) a b →
      Within G.graph (fun w => w ∈ C a) a b := by
    intro a b h
    induction h with
    | refl ha => exact .refl (hself _ ha)
    | step q adj hz ih => exact .step ih adj (hmemC.mpr ⟨hz, .step q adj hz⟩)
  have hCc : ∀ u, conn (C u) := by
    intro u a ha b hb
    have e := hclass ha
    have hb' : b ∈ C a := by rwa [e]
    simpa only [e] using (hlift (hmemC.mp hb').2)
  let pick (S : Finset (Fin G.n)) : Fin G.n :=
    if h : S.Nonempty then Classical.choose h else p
  let s (a : Fin G.n) := pick (C a ∩ U)
  have hs : ∀ u ∈ U, s u ∈ C u ∧ s u ∈ U := by
    intro u hu
    have h : (C u ∩ U).Nonempty := ⟨u, mem_inter.mpr ⟨hself u (hUN hu), hu⟩⟩
    have hm : s u ∈ C u ∩ U := by
      change (if h' : (C u ∩ U).Nonempty then Classical.choose h' else p) ∈ C u ∩ U
      rw [dif_pos h]
      exact Classical.choose_spec h
    exact mem_inter.mp hm
  have hseq : ∀ {a b}, C a = C b → s a = s b := by
    intro a b e
    change pick (C a ∩ U) = pick (C b ∩ U)
    rw [e]
  let O : Finset (Fin G.n) := {p,z,t} ∪ U.filter (fun u => s u = u)
  let r (a : Fin G.n) :=
    if a = p ∨ a = q then p else if a = z then z else if a = t then t else s a
  let M (i : Fin G.n) :=
    if i = p then R else if i = z then X else if i = t then Y else C i
  have hRL : Disjoint R L := Finset.disjoint_left.mpr (by
    intro a ha hb
    exact (mem_sdiff.mp (hLD hb)).2 ha)
  have hrp : r p = p := by simp [r]
  have hrq : r q = p := by simp [r]
  have hrz : r z = z := by
    have hzq : z ≠ q := by
      intro e
      exact Finset.disjoint_left.mp hRL (e.symm ▸ hqR) (hXL hzX)
    simp [r, Ne.symm hpz, hzq]
  have hrt : r t = t := by
    have htq : t ≠ q := by
      intro e
      exact Finset.disjoint_left.mp hRL (e.symm ▸ hqR) (hYL htY)
    simp [r, Ne.symm hpt, htq, Ne.symm hzt]
  have hru : ∀ u ∈ U, r u = s u := by
    intro u hu
    obtain ⟨hp, hq, hz, ht⟩ := hUne u hu
    simp [r, hp, hq, hz, ht]
  have hMp : M p = R := by simp [M]
  have hMz : M z = X := by simp [M, Ne.symm hpz]
  have hMt : M t = Y := by simp [M, Ne.symm hpt, Ne.symm hzt]
  have hMu : ∀ u ∈ U, M u = C u := by
    intro u hu
    obtain ⟨hp, _, hz, ht⟩ := hUne u hu
    simp [M, hp, hz, ht]
  have hMru : ∀ u ∈ U, M (r u) = C u := by
    intro u hu
    rw [hru u hu, hMu _ (hs u hu).2]
    exact hclass (hs u hu).1
  have hkind : ∀ i ∈ O, i = p ∨ i = z ∨ i = t ∨ (i ∈ U ∧ s i = i) := by
    intro i hi
    simpa only [O, mem_union, mem_insert, mem_singleton, mem_filter, or_assoc] using hi
  have hfix : ∀ i ∈ O, r i = i := by
    intro i hi
    rcases hkind i hi with e | e | e | ⟨hu, he⟩
    · simpa only [e] using hrp
    · simpa only [e] using hrz
    · simpa only [e] using hrt
    · exact (hru i hu).trans he
  have hOwned : ∀ a ∈ T, r a ∈ O ∧ a ∈ M (r a) := by
    intro a ha
    rw [hT] at ha
    rcases mem_union.mp ha with hu | ha
    · refine ⟨?_, ?_⟩
      · rw [hru a hu]
        exact mem_union.mpr (Or.inr (mem_filter.mpr
          ⟨(hs a hu).2, hseq (hclass (hs a hu).1)⟩))
      · rw [hMru a hu]
        exact hself a (hUN hu)
    · simp only [mem_insert, mem_singleton] at ha
      rcases ha with e | e | e | e
      · subst a
        rw [hrp, hMp]
        exact ⟨by simp [O], hpR⟩
      · subst a
        rw [hrq, hMp]
        exact ⟨by simp [O], hqR⟩
      · subst a
        rw [hrz, hMz]
        exact ⟨by simp [O], hzX⟩
      · subst a
        rw [hrt, hMt]
        exact ⟨by simp [O], htY⟩
  have hRN : Disjoint R N := Finset.disjoint_left.mpr (by
    intro a ha hb
    exact (mem_sdiff.mp hb).2 (mem_union.mpr (Or.inl ha)))
  have hLN : Disjoint L N := Finset.disjoint_left.mpr (by
    intro a ha hb
    exact (mem_sdiff.mp hb).2 (mem_union.mpr (Or.inr ha)))
  have hdis : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → Disjoint (M i) (M j) := by
    intro i hi j hj hij
    rcases hkind i hi with e | e | e | ⟨hiU, hsi⟩ <;>
      rcases hkind j hj with e' | e' | e' | ⟨hjU, hsj⟩
    all_goals try subst i
    all_goals try subst j
    all_goals try rw [hMu _ hiU]
    all_goals try rw [hMu _ hjU]
    all_goals try simp only [hMp, hMz, hMt]
    · exact (hij rfl).elim
    · exact hRL.mono_right hXL
    · exact hRL.mono_right hYL
    · exact hRN.mono_right (hCN j)
    · exact (hRL.mono_right hXL).symm
    · exact (hij rfl).elim
    · exact hdisXY
    · exact (hLN.mono_left hXL).mono_right (hCN j)
    · exact (hRL.mono_right hYL).symm
    · exact hdisXY.symm
    · exact (hij rfl).elim
    · exact (hLN.mono_left hYL).mono_right (hCN j)
    · exact (hRN.mono_right (hCN i)).symm
    · exact ((hLN.mono_left hXL).mono_right (hCN i)).symm
    · exact ((hLN.mono_left hYL).mono_right (hCN i)).symm
    · apply Finset.disjoint_left.mpr
      intro a ha hb
      have e : C i = C j := (hclass ha).symm.trans (hclass hb)
      exact hij (hsi.symm.trans ((hseq e).trans hsj))
  have hbag : ∀ i ∈ O, M i ⊆ D ∧ conn (M i) ∧
      G.graph.IsIndepSet (↑(M i ∩ T) : Set (Fin G.n)) := by
    intro i hi
    rcases hkind i hi with e | e | e | ⟨hu, _⟩
    · rw [e, hMp]
      refine ⟨hRD, hRc, ?_⟩
      intro a ha b hb hab adj
      obtain ⟨haR, haT⟩ := mem_inter.mp ha
      obtain ⟨hbR, hbT⟩ := mem_inter.mp hb
      rcases hRtrace a haT haR with ea | ea <;>
        rcases hRtrace b hbT hbR with eb | eb <;> subst a <;> subst b
      · exact hab rfl
      · exact hpq adj
      · exact hpq adj.symm
      · exact hab rfl
    · rw [e, hMz]
      refine ⟨fun _ ha => (mem_sdiff.mp (hLD (hXL ha))).1, hXc, ?_⟩
      intro a ha b hb hab
      obtain ⟨haX, haT⟩ := mem_inter.mp ha
      obtain ⟨hbX, hbT⟩ := mem_inter.mp hb
      exact (hab ((hXtrace a haT haX).trans (hXtrace b hbT hbX).symm)).elim
    · rw [e, hMt]
      refine ⟨fun _ ha => (mem_sdiff.mp (hLD (hYL ha))).1, hYc, ?_⟩
      intro a ha b hb hab
      obtain ⟨haY, haT⟩ := mem_inter.mp ha
      obtain ⟨hbY, hbT⟩ := mem_inter.mp hb
      exact (hab ((hYtrace a haT haY).trans (hYtrace b hbT hbY).symm)).elim
    · rw [hMu i hu]
      refine ⟨fun _ ha => (mem_sdiff.mp (hCN i ha)).1, hCc i, ?_⟩
      intro a ha b hb hab
      obtain ⟨haC, haT⟩ := mem_inter.mp ha
      obtain ⟨hbC, hbT⟩ := mem_inter.mp hb
      exact hindU (hNU a (hCN i haC) haT) (hNU b (hCN i hbC) hbT) hab
  have hBags : ∀ i ∈ O, M i ⊆ D ∧
      (∀ a ∈ T, a ∈ M i ↔ r a = i) ∧ conn (M i) ∧
      G.graph.IsIndepSet (↑(M i ∩ T) : Set (Fin G.n)) := by
    intro i hi
    obtain ⟨hsub, hconn, hind⟩ := hbag i hi
    refine ⟨hsub, ?_, hconn, hind⟩
    intro a ha
    constructor
    · intro hm
      by_contra hne
      exact Finset.disjoint_left.mp
        (hdis (r a) (hOwned a ha).1 i hi hne) (hOwned a ha).2 hm
    · intro e
      simpa only [e] using (hOwned a ha).2
  have hOT : O ⊆ T := by
    intro i hi
    rcases hkind i hi with e | e | e | ⟨hu, _⟩
    · exact e.symm ▸ hpT
    · exact e.symm ▸ hzT
    · exact e.symm ▸ htT
    · exact hUs hu
  have hABT : Disjoint A (B ∪ T) := Finset.disjoint_left.mpr (by
    intro a ha hb
    rcases mem_union.mp hb with hb | ht'
    · exact Finset.disjoint_left.mp hsep.1 ha hb
    · exact ((hpart a).mp ht').1 ha)
  have hBT : Disjoint B T := Finset.disjoint_left.mpr (by
    intro a hb ha
    exact ((hpart a).mp ha).2 hb)
  obtain ⟨g, hg, hsame, hdifferent⟩ :=
    PaperFour.RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T O r M hc hABT hBT hA hOT (fun a ha => (hOwned a ha).1) hfix hBags hdis
  have hdiff : ∀ a ∈ T, ∀ b ∈ T, r a ≠ r b →
      touch (M (r a)) (M (r b)) → g a ≠ g b := hdifferent
  refine ⟨g, hg, hsame p hpT q hqT (hrp.trans hrq.symm), ?_, ?_, ?_, ?_, ?_⟩
  · apply hdiff z hzT p hpT (by simpa only [hrz, hrp] using hpz.symm)
    rw [hrz, hrp, hMz, hMp]
    exact hzadj.elim (fun h => ⟨z, hzX, p, hpR, h⟩) (fun h => ⟨z, hzX, q, hqR, h⟩)
  · apply hdiff z hzT t htT (by simpa only [hrz, hrt] using hzt)
    simpa only [hrz, hrt, hMz, hMt] using hXYtouch
  · intro htadj
    apply hdiff t htT p hpT (by simpa only [hrt, hrp] using hpt.symm)
    rw [hrt, hrp, hMt, hMp]
    exact htadj.elim (fun h => ⟨t, htY, p, hpR, h⟩) (fun h => ⟨t, htY, q, hqR, h⟩)
  · intro u hu v hv e
    exact hsame u (hUs hu) v (hUs hv) ((hru u hu).trans ((hseq e).trans (hru v hv).symm))
  · intro u hu
    obtain ⟨hp, _, hz, ht⟩ := hUne (s u) (hs u hu).2
    refine ⟨?_, ?_, ?_⟩
    · intro e h
      exact (hdiff u (hUs hu) p hpT (by simpa only [hru u hu, hrp] using hp)
        (by simpa only [hMru u hu, hrp, hMp] using h)) e
    · intro e h
      exact (hdiff u (hUs hu) z hzT (by simpa only [hru u hu, hrz] using hz)
        (by simpa only [hMru u hu, hrz, hMz] using h)) e
    · intro e h
      exact (hdiff u (hUs hu) t htT (by simpa only [hru u hu, hrt] using ht)
        (by simpa only [hMru u hu, hrt, hMt] using h)) e

end PaperFour.OrderingOwnedSplitPrescription

#print axioms PaperFour.OrderingOwnedSplitPrescription.ordering_owned_split_prescription
