import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.CutColourMatching

namespace PaperFour.ExactSingleFromNonedgeAndRetainedMate
open C21 C21.Graph Finset
open scoped Classical
theorem exact_single_from_nonedge_and_retained_mate : ∀ (G : Graph) (A B T X Y : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (q e p : Fin 7 × Fin 7), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x : Fin G.n, x ∈ T ↔ x ∉ A ∧ x ∉ B) → Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → q.1 < q.2 → e.1 < e.2 → p.1 < p.2 → [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ G.graph.Adj (t q.1) (t q.2) → X ⊆ B ∪ T → Y ⊆ B ∪ T → X ∩ T = {t q.1,t q.2} → Y ∩ T = {t e.1,t e.2} → Disjoint X Y → (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z : Fin G.n => z ∈ X) u v) → (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z : Fin G.n => z ∈ Y) u v) → (∀ r : Fin 7 × Fin 7, r.1 < r.2 → [q.1,q.2,r.1,r.2].Nodup → ¬ G.graph.Adj (t r.1) (t r.2) → r = e ∨ r = p) → let owns := fun (m : Finset (Fin 7 × Fin 7)) => ∃ f : Fin G.n → Fin 6, (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧ (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i,j) ∈ m)); ¬ owns {q,p} → owns {q} := by
  classical
  intro G A B T X Y t q e p hcrit hsep hT hinj ht hind hqlt helt _ hnodup
    hqnon hXsub hYsub hXT hYT hXY hXwalk hYwalk hmates
  dsimp only
  intro hforbid
  let qa := t q.1
  let qb := t q.2
  let ea := t e.1
  let eb := t e.2
  have hcross : q.1 ≠ e.1 ∧ q.1 ≠ e.2 ∧ q.2 ≠ e.1 ∧ q.2 ≠ e.2 := by
    simp [List.nodup_cons, not_or] at hnodup
    tauto
  have hqa_qb : qa ≠ qb := fun h => (ne_of_lt hqlt) (hinj h)
  have hea_eb : ea ≠ eb := fun h => (ne_of_lt helt) (hinj h)
  have hqa_ea : qa ≠ ea := fun h => hcross.1 (hinj h)
  have hqa_eb : qa ≠ eb := fun h => hcross.2.1 (hinj h)
  have hqb_ea : qb ≠ ea := fun h => hcross.2.2.1 (hinj h)
  have hqb_eb : qb ≠ eb := fun h => hcross.2.2.2 (hinj h)
  have htT (i : Fin 7) : t i ∈ T := (ht _).2 ⟨i, rfl⟩
  have hqaT : qa ∈ T := htT q.1
  have hqbT : qb ∈ T := htT q.2
  have heaT : ea ∈ T := htT e.1
  have hebT : eb ∈ T := htT e.2
  have hXon (z : Fin G.n) (hz : z ∈ T) : z ∈ X ↔ z = qa ∨ z = qb := by
    have h := Finset.ext_iff.mp hXT z
    simpa [Finset.mem_inter, hz, qa, qb] using h
  have hYon (z : Fin G.n) (hz : z ∈ T) : z ∈ Y ↔ z = ea ∨ z = eb := by
    have h := Finset.ext_iff.mp hYT z
    simpa [Finset.mem_inter, hz, ea, eb] using h
  have hqaX := (hXon qa hqaT).2 (Or.inl rfl)
  have hqbX := (hXon qb hqbT).2 (Or.inr rfl)
  have heaY := (hYon ea heaT).2 (Or.inl rfl)
  have hebY := (hYon eb hebT).2 (Or.inr rfl)
  have hpair {u v : Fin G.n} (hu : u ∈ ({qa,qb} : Finset _))
      (hv : v ∈ ({qa,qb} : Finset _)) : ¬ G.graph.Adj u v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> subst u <;> subst v
    · first | exact G.graph.loopless.irrefl qa | exact G.graph.loopless.irrefl | simp
    · exact hqnon
    · exact fun h => hqnon h.symm
    · first | exact G.graph.loopless.irrefl qb | exact G.graph.loopless.irrefl | simp
  have hB : B.Nonempty := by
    by_contra hn
    have hsub : X ⊆ ({qa,qb} : Finset _) := by
      intro z hz
      have hzT := (Finset.mem_union.mp (hXsub hz)).resolve_left (fun h => hn ⟨z,h⟩)
      change z ∈ ({t q.1,t q.2} : Finset _)
      rw [← hXT]
      exact Finset.mem_inter.mpr ⟨hz, hzT⟩
    have honly : ∀ z, Within G.graph (fun w => w ∈ X) qa z → z = qa := by
      intro z hz
      induction hz with
      | refl => rfl
      | step w hadj hw ih =>
          exact False.elim (hpair (hsub w.finish) (hsub hw) hadj)
    exact hqa_qb (honly qb (hXwalk qa hqaX qb hqbX)).symm
  have hBAT : Disjoint B (A ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    rcases Finset.mem_union.mp hz' with hzA | hzT
    · exact Finset.disjoint_left.mp hsep.1 hzA hz
    · exact ((hT z).1 hzT).2 hz
  have hAT : Disjoint A T := Finset.disjoint_left.mpr fun z hz hzT =>
    ((hT z).1 hzT).1 hz
  let C := Y.filter (fun z => Within G.graph (fun w => w ∈ Y ∧ w ≠ eb) ea z)
  have hCmem (z : Fin G.n) :
      z ∈ C ↔ z ∈ Y ∧ Within G.graph (fun w => w ∈ Y ∧ w ≠ eb) ea z :=
    Finset.mem_filter
  have hCY : C ⊆ Y := fun _ hz => ((hCmem _).1 hz).1
  have heaC : ea ∈ C := (hCmem ea).2 ⟨heaY, .refl ⟨heaY, hea_eb⟩⟩
  have hCon (z : Fin G.n) (hz : z ∈ T) : z ∈ C ↔ z = ea := by
    constructor
    · intro hzC
      obtain ⟨hzY, hw⟩ := (hCmem z).1 hzC
      exact ((hYon z hz).1 hzY).resolve_right hw.finish.2
    · intro he
      rw [he]
      exact heaC
  have hLift : ∀ z, Within G.graph (fun w => w ∈ Y ∧ w ≠ eb) ea z →
      Within G.graph (fun w => w ∈ C) ea z := by
    intro z hz
    induction hz with
    | refl => exact .refl heaC
    | step w hadj hw ih =>
        exact .step ih hadj ((hCmem _).2 ⟨hw.1, .step w hadj hw⟩)
  have hCwalk : ∀ u ∈ C, ∀ v ∈ C, Within G.graph (fun z => z ∈ C) u v := by
    intro u hu v hv
    exact (hLift u ((hCmem u).1 hu).2).reverse.trans (hLift v ((hCmem v).1 hv).2)
  have hcontact : ∃ u ∈ C, G.graph.Adj u eb := by
    by_contra hn
    have hreach : ∀ z, Within G.graph (fun w => w ∈ Y) ea z → z ∈ C := by
      intro z hz
      induction hz with
      | refl => exact heaC
      | step w hadj hw ih =>
          refine (hCmem _).2 ⟨hw, .step ((hCmem _).1 ih).2 hadj ⟨hw, ?_⟩⟩
          intro he
          exact hn ⟨_, ih, by simpa only [he] using hadj⟩
    exact hea_eb ((hCon eb hebT).1 (hreach eb (hYwalk ea heaY eb hebY))).symm
  let R := T.erase qb
  let r := fun z : Fin G.n => if z = qb then qa else z
  let M := fun i : Fin G.n => if i = qa then X else if i = ea then C else {i}
  have hRT : R ⊆ T := fun _ hi => (Finset.mem_erase.mp hi).2
  have hrR : ∀ z ∈ T, r z ∈ R := by
    intro z hz
    by_cases he : z = qb
    · exact Finset.mem_erase.mpr ⟨by simpa [r, he] using hqa_qb, by simp [r, he, hqaT]⟩
    · exact Finset.mem_erase.mpr ⟨by simp [r, he], by simpa [r, he] using hz⟩
  have hrfix : ∀ i ∈ R, r i = i := by
    intro i hi
    simp [r, (Finset.mem_erase.mp hi).1]
  have hMq : M qa = X := by simp [M]
  have hMea : M ea = C := by simp [M, Ne.symm hqa_ea]
  have hMeb : M eb = {eb} := by simp [M, Ne.symm hqa_eb, Ne.symm hea_eb]
  have hMone (i : Fin G.n) (hq : i ≠ qa) (he : i ≠ ea) : M i = {i} := by
    simp [M, hq, he]
  have hMF : ∀ i ∈ R, ∀ z ∈ T, z ∈ M i ↔ r z = i := by
    intro i hi z hz
    by_cases hiq : i = qa
    · rw [hiq, hMq, hXon z hz]
      by_cases hzq : z = qb <;> simp [r, hzq]
    · have hsingle : z ∈ M i ↔ z = i := by
        by_cases hie : i = ea
        · rw [hie, hMea, hCon z hz]
        · rw [hMone i hiq hie, Finset.mem_singleton]
      rw [hsingle]
      by_cases hzq : z = qb
      · simp [r, hzq, Ne.symm hiq, Ne.symm (Finset.mem_erase.mp hi).1]
      · simp [r, hzq]
  have hprops : ∀ i ∈ R, M i ⊆ B ∪ T ∧
      (∀ z ∈ T, z ∈ M i ↔ r z = i) ∧
      (∀ u ∈ M i, ∀ v ∈ M i, Within G.graph (fun z => z ∈ M i) u v) ∧
      G.graph.IsIndepSet ↑(M i ∩ T) := by
    intro i hi
    suffices h : M i ⊆ B ∪ T ∧
        (∀ u ∈ M i, ∀ v ∈ M i, Within G.graph (fun z => z ∈ M i) u v) ∧
        G.graph.IsIndepSet ↑(M i ∩ T) from ⟨h.1, hMF i hi, h.2.1, h.2.2⟩
    by_cases hiq : i = qa
    · rw [hiq, hMq]
      refine ⟨hXsub, hXwalk, ?_⟩
      rw [hXT]
      intro u hu v hv _
      exact hpair hu hv
    · by_cases hie : i = ea
      · rw [hie, hMea]
        refine ⟨fun _ hz => hYsub (hCY hz), hCwalk, ?_⟩
        intro u hu v hv huv
        obtain ⟨huC, huT⟩ := Finset.mem_inter.mp hu
        obtain ⟨hvC, hvT⟩ := Finset.mem_inter.mp hv
        exact False.elim (huv (((hCon u huT).1 huC).trans ((hCon v hvT).1 hvC).symm))
      · rw [hMone i hiq hie]
        refine ⟨?_, ?_, ?_⟩
        · intro z hz
          rw [Finset.mem_singleton.mp hz]
          exact Finset.mem_union.mpr (Or.inr (hRT hi))
        · intro u hu v hv
          rw [(Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm]
          exact .refl hv
        · intro u hu v hv huv
          exact False.elim (huv ((Finset.mem_singleton.mp (Finset.mem_inter.mp hu).1).trans
            (Finset.mem_singleton.mp (Finset.mem_inter.mp hv).1).symm))
  have hout (i : Fin G.n) (hi : i ∈ R) (z : Fin G.n) (hz : z ∈ M i)
      (hzT : z ∉ T) : i = qa ∨ i = ea := by
    by_cases hq : i = qa
    · exact Or.inl hq
    by_cases he : i = ea
    · exact Or.inr he
    rw [hMone i hq he] at hz
    apply False.elim
    apply hzT
    rw [Finset.mem_singleton.mp hz]
    exact hRT hi
  have hMd : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (M i) (M j) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr ?_
    intro z hzi hzj
    by_cases hzT : z ∈ T
    · exact hij (((hMF i hi z hzT).1 hzi).symm.trans ((hMF j hj z hzT).1 hzj))
    rcases hout i hi z hzi hzT with hqi | hei <;>
      rcases hout j hj z hzj hzT with hqj | hej
    · exact hij (hqi.trans hqj.symm)
    · rw [hqi, hMq] at hzi
      rw [hej, hMea] at hzj
      exact Finset.disjoint_left.mp hXY hzi (hCY hzj)
    · rw [hei, hMea] at hzi
      rw [hqj, hMq] at hzj
      exact Finset.disjoint_left.mp hXY hzj (hCY hzi)
    · exact hij (hei.trans hej.symm)
  obtain ⟨f, hf, hfown, hfkeep⟩ :=
    PaperFour.RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G B A T R r M hcrit hBAT hAT hB hRT hrR hrfix hprops hMd
  have hrepeat : f qa = f qb := hfown qa hqaT qb hqbT (by simp [r])
  have heblock : f ea ≠ f eb := by
    have hra : r ea = ea := by simp [r, Ne.symm hqb_ea]
    have hrb : r eb = eb := by simp [r, Ne.symm hqb_eb]
    refine hfkeep ea heaT eb hebT ?_ ?_
    · simpa only [hra, hrb] using hea_eb
    · rw [hra, hrb, hMea, hMeb]
      obtain ⟨u, hu, hadj⟩ := hcontact
      exact ⟨u, hu, eb, by simp, hadj⟩
  let E : Finset (Fin 7 × Fin 7) :=
    Finset.univ.filter (fun a => a.1 < a.2 ∧ ¬ G.graph.Adj (t a.1) (t a.2))
  have hE (i j : Fin 7) : (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j) := by
    simp [E]
  let m := E.filter (fun a => f (t a.1) = f (t a.2))
  have hm (a : Fin 7 × Fin 7) :
      a ∈ m ↔ (a.1 < a.2 ∧ ¬ G.graph.Adj (t a.1) (t a.2)) ∧
        f (t a.1) = f (t a.2) := by
    rcases a with ⟨i,j⟩
    change (i,j) ∈ E.filter _ ↔ _
    rw [Finset.mem_filter, hE]
  have hfT : ∀ u ∈ T, ∀ v ∈ T, G.graph.Adj u v → f u ≠ f v :=
    fun u hu v hv => hf u (Finset.mem_union.mpr (Or.inr hu))
      v (Finset.mem_union.mpr (Or.inr hv))
  have hmf (i j : Fin 7) (hij : i < j) : f (t i) = f (t j) ↔ (i,j) ∈ m := by
    constructor
    · intro he
      exact (hm (i,j)).2 ⟨⟨hij, fun h => hfT _ (htT i) _ (htT j) h he⟩, he⟩
    · exact fun he => ((hm (i,j)).1 he).2
  have hqm : q ∈ m := (hm q).2 ⟨⟨hqlt, hqnon⟩, hrepeat⟩
  have hmDis : ∀ a ∈ m, ∀ b ∈ m, a ≠ b →
      Disjoint ({a.1,a.2} : Finset (Fin 7)) ({b.1,b.2} : Finset (Fin 7)) := by
    have h := PaperFour.CutColourMatching.cut_colour_matching G T t E f hinj ht hE hind hfT
    exact h.2.2.1
  have hmCases (a : Fin 7 × Fin 7) (ha : a ∈ m) : a = q ∨ a = p := by
    by_cases haq : a = q
    · exact Or.inl haq
    have hc (i : Fin 7) (hi : i ∈ ({q.1,q.2} : Finset _))
        (j : Fin 7) (hj : j ∈ ({a.1,a.2} : Finset _)) : i ≠ j := by
      intro he
      exact Finset.disjoint_left.mp (hmDis q hqm a ha (Ne.symm haq)) hi
        (by simpa only [he] using hj)
    have h11 := hc q.1 (by simp) a.1 (by simp)
    have h12 := hc q.1 (by simp) a.2 (by simp)
    have h21 := hc q.2 (by simp) a.1 (by simp)
    have h22 := hc q.2 (by simp) a.2 (by simp)
    obtain ⟨⟨hlt, hnon⟩, heq⟩ := (hm a).1 ha
    have hnd : [q.1,q.2,a.1,a.2].Nodup := by
      simp [List.nodup_cons, not_or, ne_of_lt hqlt, ne_of_lt hlt, h11, h12, h21, h22]
    rcases hmates a hlt hnd hnon with hae | hap
    · rw [hae] at heq
      exact False.elim (heblock heq)
    · exact Or.inr hap
  by_cases hp : p ∈ m
  · exfalso
    apply hforbid
    refine ⟨f, hf, ?_⟩
    intro i j hij
    rw [hmf i j hij]
    constructor
    · intro h
      rcases hmCases (i,j) h with hq | hp'
      · simp [hq]
      · simp [hp']
    · intro h
      rcases Finset.mem_insert.mp h with hq | hp'
      · rw [hq]
        exact hqm
      · rw [Finset.mem_singleton.mp hp']
        exact hp
  · refine ⟨f, hf, ?_⟩
    intro i j hij
    rw [hmf i j hij, Finset.mem_singleton]
    constructor
    · intro h
      refine (hmCases (i,j) h).resolve_right ?_
      intro he
      rw [he] at h
      exact hp h
    · intro he
      rw [he]
      exact hqm

end PaperFour.ExactSingleFromNonedgeAndRetainedMate

#print axioms PaperFour.ExactSingleFromNonedgeAndRetainedMate.exact_single_from_nonedge_and_retained_mate
