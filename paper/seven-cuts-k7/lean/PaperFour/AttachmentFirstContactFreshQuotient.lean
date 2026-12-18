import PaperFour.StableMonochromaticTripleContraction

namespace PaperFour.AttachmentFirstContactFreshQuotient
open C21 C21.Graph Finset
open scoped Classical
theorem attachment_first_contact_fresh_quotient : ∀ (G : Graph) (T A B U V P : Finset (Fin G.n)) (x y : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let conn := fun S : Finset (Fin G.n) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b; let proper := fun (E : Finset (Fin G.n)) (g : Fin G.n → Fin 6) => ∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → g a ≠ g b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → T = U ∪ V ∪ {y} → U.card = 3 → V.card = 3 → Disjoint U V → y ∉ U ∪ V → x ∈ V → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → proper A f → (∀ u ∈ U, f u = 0) → (∀ v ∈ V, f v = 1) → f y = 2 → P ⊆ D → P ∩ T = V.erase x → conn P → (∀ w ∈ P, f w = 1 ∨ f w = 3) → (∃ p ∈ P, Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = 3 ∨ f w = 4)) x p) → ∃ M : Finset (Fin G.n), P ⊆ M ∧ M ⊆ D ∧ M ∩ T = V ∧ conn M ∧ (∀ w ∈ M, f w = 1 ∨ f w = 3 ∨ f w = 4) ∧ (let N := D \ insert y M; (U.image (fun u => N.filter (fun w => Within G.graph (fun z => z ∈ N) u w))).card = 3) ∧ ∃ g : Fin G.n → Fin 6, proper B g ∧ (∀ v ∈ V, g v = g x) ∧ g x ≠ g y ∧ Set.InjOn g (↑U : Set (Fin G.n)) ∧ Disjoint (U.image g) ((V ∪ {y}).image g) := by
  intro G T A B U V P x y f D conn proper
  intro hcrit hsep hpart hT hU hV hUV hy hx hind hproper hfU hfV hfy
  intro hPD hPT hPconn hfP hattach
  let Q := fun w => w ∈ D ∧ (f w = 1 ∨ f w = 3 ∨ f w = 4)
  let pathPrefix := fun (a b : Fin G.n) =>
    ∃ S : Finset (Fin G.n), a ∈ S ∧
      (∀ w ∈ S, Q w) ∧
      (∀ w ∈ S, Within G.graph (fun z => z ∈ S) a w) ∧
      ((∃ t ∈ S, t ∈ P) ∨ (b ∈ S ∧ Disjoint S P))
  have hbase : ∀ {a}, Q a → pathPrefix a a := by
    intro a ha
    refine ⟨{a}, by simp, ?_, ?_, ?_⟩
    · intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact ha
    · intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact Within.refl (by simp)
    · by_cases haP : a ∈ P
      · exact Or.inl ⟨a, by simp, haP⟩
      · refine Or.inr ⟨by simp, Finset.disjoint_left.mpr ?_⟩
        intro w hw hwP
        rw [Finset.mem_singleton.mp hw] at hwP
        exact haP hwP
  have hstep : ∀ {a b c}, pathPrefix a b → G.graph.Adj b c → Q c → pathPrefix a c := by
    intro a b c hab e hc
    obtain ⟨S, ha, hSQ, hwalk, hdone⟩ := hab
    rcases hdone with hdone | ⟨hb, hdis⟩
    · exact ⟨S, ha, hSQ, hwalk, Or.inl hdone⟩
    · have hlift : ∀ z, z ∈ S → z ∈ insert c S :=
        fun _ hz => Finset.mem_insert.mpr (Or.inr hz)
      refine ⟨insert c S, hlift a ha, ?_, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with he | hw
        · rw [he]
          exact hc
        · exact hSQ w hw
      · intro w hw
        rcases Finset.mem_insert.mp hw with he | hw
        · rw [he]
          exact Within.step ((hwalk b hb).mono hlift) e (Finset.mem_insert_self _ _)
        · exact (hwalk w hw).mono hlift
      · by_cases hcP : c ∈ P
        · exact Or.inl ⟨c, Finset.mem_insert_self _ _, hcP⟩
        · refine Or.inr ⟨Finset.mem_insert_self _ _, Finset.disjoint_left.mpr ?_⟩
          intro w hw hwP
          rcases Finset.mem_insert.mp hw with he | hw
          · rw [he] at hwP
            exact hcP hwP
          · exact Finset.disjoint_left.mp hdis hw hwP
  have hprefix : ∀ {a b}, Within G.graph Q a b → pathPrefix a b := by
    intro a b h
    induction h with
    | refl ha => exact hbase ha
    | step q adj hz ih => exact hstep ih adj hz
  obtain ⟨p, hp, hxp⟩ := hattach
  obtain ⟨S, hxS, hSQ, hwalk, hdone⟩ := hprefix hxp
  obtain ⟨t, htS, htP⟩ : ∃ t ∈ S, t ∈ P := by
    rcases hdone with hdone | ⟨hpS, hdis⟩
    · exact hdone
    · exact (Finset.disjoint_left.mp hdis hpS hp).elim
  let M := P ∪ S
  have hPM : P ⊆ M := fun _ hw => Finset.mem_union.mpr (Or.inl hw)
  have hSM : S ⊆ M := fun _ hw => Finset.mem_union.mpr (Or.inr hw)
  have hMD : M ⊆ D := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact hPD hw
    · exact (hSQ w hw).1
  have hroot : ∀ w ∈ M, Within G.graph (fun z => z ∈ M) x w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact ((hwalk t htS).mono (fun _ hz => hSM hz)).trans
        ((hPconn t htP w hw).mono (fun _ hz => hPM hz))
    · exact (hwalk w hw).mono (fun _ hz => hSM hz)
  have hMconn : conn M := by
    intro a ha b hb
    exact (hroot a ha).reverse.trans (hroot b hb)
  have hfM : ∀ w ∈ M, f w = 1 ∨ f w = 3 ∨ f w = 4 := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · rcases hfP w hw with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact (hSQ w hw).2
  have havoid : ∀ w ∈ M, f w ≠ 2 ∧ f w ∉ ({0, 5} : Finset (Fin 6)) := by
    intro w hw
    rcases hfM w hw with h | h | h <;> rw [h] <;> decide
  have hMT : M ∩ T = V := by
    ext w
    constructor
    · intro hw
      obtain ⟨hwM, hwT⟩ := Finset.mem_inter.mp hw
      rw [hT] at hwT
      rcases Finset.mem_union.mp hwT with hwUV | hwy
      · rcases Finset.mem_union.mp hwUV with hwU | hwV
        · have hc : f w ∈ ({0, 5} : Finset (Fin 6)) := by
            rw [hfU w hwU]
            decide
          exact ((havoid w hwM).2 hc).elim
        · exact hwV
      · have hc : f w = 2 := by rw [Finset.mem_singleton.mp hwy, hfy]
        exact ((havoid w hwM).1 hc).elim
    · intro hwV
      have hwT : w ∈ T := by
        rw [hT]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hwV)))
      refine Finset.mem_inter.mpr ⟨?_, hwT⟩
      by_cases e : w = x
      · rw [e]
        exact hSM hxS
      · have he : w ∈ V.erase x := Finset.mem_erase.mpr ⟨e, hwV⟩
        rw [← hPT] at he
        exact hPM (Finset.mem_inter.mp he).1
  have hFsub : ({0, 5} : Finset (Fin 6)) ⊆ {0, 3, 4, 5} := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  obtain ⟨_, hcard, g, hg, hgV, hgy, hgInj, hgU⟩ :=
    PaperFour.StableMonochromaticTripleContraction.stable_monochromatic_triple_contraction
      G T A B U V M x y f {0, 5} hcrit hsep hpart hT hUV hy hU hV hx hind
      hproper hfU hfV hfy hMD hMT hMconn (by decide) hFsub (by decide) havoid
  refine ⟨M, hPM, hMD, hMT, hMconn, hfM, hcard, g, hg, hgV, Ne.symm hgy, hgInj, ?_⟩
  refine Finset.disjoint_left.mpr ?_
  intro c hcU hcVY
  obtain ⟨u, hu, eu⟩ := Finset.mem_image.mp hcU
  obtain ⟨v, hv, ev⟩ := Finset.mem_image.mp hcVY
  have huv : g u = g v := eu.trans ev.symm
  rcases Finset.mem_union.mp hv with hv | hv
  · exact (hgU u hu).1 (huv.trans (hgV v hv))
  · exact (hgU u hu).2 (huv.trans (congrArg g (Finset.mem_singleton.mp hv)))

end PaperFour.AttachmentFirstContactFreshQuotient

#print axioms PaperFour.AttachmentFirstContactFreshQuotient.attachment_first_contact_fresh_quotient
