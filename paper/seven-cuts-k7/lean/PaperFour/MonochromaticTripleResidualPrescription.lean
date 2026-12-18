import PaperFour.TripleDominate
import PaperFour.Glue
import PaperFour.IntervalSwap

namespace PaperFour.MonochromaticTripleResidualPrescription
open C21 C21.Graph Finset
open scoped Classical
private theorem residual_rename {X : Type*} (U : Finset X) (g : X → Fin 6)
    (a b h : Fin 6) (hU : U.card = 3) (hab : a ≠ b)
    (h₁ : (1 : Fin 6) ≠ h) (h₂ : (2 : Fin 6) ≠ h) :
    ∃ e : Fin 6 ≃ Fin 6, e a = 1 ∧ e b = 2 ∧ ∀ u ∈ U, e (g u) ≠ h := by
  classical
  let S := insert a (insert b (U.image g))
  have hi : (U.image g).card ≤ U.card := Finset.card_image_le
  have hb : (insert b (U.image g)).card ≤ (U.image g).card + 1 :=
    Finset.card_insert_le _ _
  have ha : S.card ≤ (insert b (U.image g)).card + 1 :=
    Finset.card_insert_le _ _
  have hS : S.card ≤ 5 := by omega
  have hex : ∃ c : Fin 6, c ∉ S := by
    by_contra hn
    have hall : (Finset.univ : Finset (Fin 6)) ⊆ S := by
      intro c _
      by_contra hc
      exact hn ⟨c, hc⟩
    have hle := Finset.card_le_card hall
    have hc : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
    omega
  obtain ⟨c, hc⟩ := hex
  have hca : c ≠ a := by
    intro he
    exact hc (by simp [S, he])
  have hcb : c ≠ b := by
    intro he
    exact hc (by simp [S, he])
  let e₁ := Equiv.swap a (1 : Fin 6)
  have he₁ : e₁ a = 1 := Equiv.swap_apply_left _ _
  let e₂ := e₁.trans (Equiv.swap (e₁ b) (2 : Fin 6))
  have he₂a : e₂ a = 1 := by
    change Equiv.swap (e₁ b) 2 (e₁ a) = 1
    rw [he₁]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun he => hab (e₁.injective (he₁.trans he))) (by decide)
  have he₂b : e₂ b = 2 := Equiv.swap_apply_left _ _
  let e := e₂.trans (Equiv.swap (e₂ c) h)
  have hec : e c = h := Equiv.swap_apply_left _ _
  refine ⟨e, ?_, ?_, ?_⟩
  · change Equiv.swap (e₂ c) h (e₂ a) = 1
    rw [he₂a]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun he => hca (e₂.injective (he₂a.trans he).symm)) h₁
  · change Equiv.swap (e₂ c) h (e₂ b) = 2
    rw [he₂b]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun he => hcb (e₂.injective (he₂b.trans he).symm)) h₂
  · intro u hu he
    have hug : g u ∈ U.image g := Finset.mem_image_of_mem g hu
    exact hc (by simpa only [← e.injective (he.trans hec.symm)] using
      (show g u ∈ S from Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hug)))

theorem monochromatic_triple_residual_prescription : ∀ (G : Graph) (T A B U V C : Finset (Fin G.n)) (y : Fin G.n) (h : Fin 6) (f g : Fin G.n → Fin 6), let D := A ∪ T; let N := D \ insert y C; let K := fun u => N.filter (fun v => Within G.graph (fun w => w ∈ N) u v); let proper := fun (E : Finset (Fin G.n)) (d : Fin G.n → Fin 6) => ∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → d a ≠ d b; G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) → T = U ∪ V ∪ {y} → Disjoint U V → y ∉ U ∪ V → U.card = 3 → V.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → h ∈ ({3,4,5} : Finset (Fin 6)) → C ⊆ D → C ∩ T = V → proper A f → proper B g → (∀ u ∈ U, f u = 0) → (∀ v ∈ V, f v = 1) → f y = 2 → (∀ v ∈ C, f v = 1 ∨ f v = h) → (∀ v ∈ V, ∀ w ∈ V, g v = g w) → (∀ u ∈ U, ∀ v ∈ U, K u = K v → g u = g v) → (∀ u ∈ U, (∃ v ∈ K u, G.graph.Adj v y) → g u ≠ g y) → G.graph.Colorable 6 := by
  classical
  intro G T A B U V C y h f g D N K proper
  intro hsep hpart hT hUV hyUV hU hV hα hh _ hCT hf hg hfU hfV hfy hfC hgV hgK hcontact
  have hh' : (0 : Fin 6) ≠ h ∧ (1 : Fin 6) ≠ h ∧ (2 : Fin 6) ≠ h := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with he | he | he <;> rw [he] <;> decide
  have hUT : U ⊆ T := by
    intro u hu
    rw [hT]
    simp [hu]
  have hVT : V ⊆ T := by
    intro v hv
    rw [hT]
    simp [hv]
  have hyT : y ∈ T := by simp [hT]
  have hyV : y ∉ V := fun hv => hyUV (Finset.mem_union_right _ hv)
  have hTD {t : Fin G.n} (ht : t ∈ T) : t ∈ D := Finset.mem_union_right _ ht
  have hTB {t : Fin G.n} (ht : t ∈ T) : t ∈ B ∪ T := Finset.mem_union_right _ ht
  have hVI : G.graph.IsIndepSet (↑V : Set (Fin G.n)) := by
    intro v hv w hw
    have hn : ¬ G.graph.Adj v w := by
      intro he
      exact hf v (hTD (hVT hv)) w (hTD (hVT hw)) he
        ((hfV v hv).trans (hfV w hw).symm)
    first
    | exact fun _ => hn
    | exact fun hne => ⟨hne, hn⟩
    | exact hn
  obtain ⟨v₀, hv₀⟩ : V.Nonempty := Finset.card_pos.mp (by omega)
  have hg_ne (t : Fin G.n) (ht : t ∈ T \ V) : g t ≠ g v₀ := by
    obtain ⟨v, hv, he⟩ :=
      PaperFour.TripleDominate.triple_dominates G T hα V hVT hV hVI t ht
    intro heq
    exact hg t (hTB (Finset.mem_sdiff.mp ht).1) v (hTB (hVT hv)) he
      (heq.trans (hgV v hv v₀ hv₀).symm)
  obtain ⟨e, hev₀, hey, heh⟩ :=
    residual_rename U g (g v₀) (g y) h hU
      (hg_ne y (Finset.mem_sdiff.mpr ⟨hyT, hyV⟩)).symm hh'.2.1 hh'.2.2
  have heU (u : Fin G.n) (hu : u ∈ U) : e (g u) ≠ 1 := by
    intro heq
    exact hg_ne u (Finset.mem_sdiff.mpr
      ⟨hUT hu, fun hv => Finset.disjoint_left.mp hUV hu hv⟩)
      (e.injective (heq.trans hev₀.symm))
  have hUN : U ⊆ N := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨hTD (hUT hu), ?_⟩
    intro huQ
    rcases Finset.mem_insert.mp huQ with huy | huC
    · apply hyUV
      rw [← huy]
      exact Finset.mem_union_left _ hu
    · apply Finset.disjoint_left.mp hUV hu
      rw [← hCT]
      exact Finset.mem_inter.mpr ⟨huC, hUT hu⟩
  let R := fun x u => u ∈ U ∧ Within G.graph (fun w => w ∈ N) x u
  let p : Fin G.n → Fin 6 := fun x =>
    if hx : ∃ u, R x u then e (g (Classical.choose hx)) else 0
  have hKpath (u v : Fin G.n) (q : Within G.graph (fun w => w ∈ N) u v) :
      K u = K v := by
    ext w
    simp only [K, Finset.mem_filter]
    exact ⟨fun ⟨hw, r⟩ => ⟨hw, q.reverse.trans r⟩, fun ⟨hw, r⟩ => ⟨hw, q.trans r⟩⟩
  have hp_eq (x u : Fin G.n) (hu : R x u) : p x = e (g u) := by
    have hx : ∃ w, R x w := ⟨u, hu⟩
    have hw : R x (Classical.choose hx) := Classical.choose_spec hx
    simp only [p, dif_pos hx]
    exact congrArg (fun i => e i) (hgK _ hw.1 u hu.1
      (hKpath _ _ (hw.2.reverse.trans hu.2)))
  have hp_avoid (x : Fin G.n) : p x ≠ 1 ∧ p x ≠ h := by
    by_cases hx : ∃ u, R x u
    · obtain ⟨u, hu⟩ := hx
      rw [hp_eq x u hu]
      exact ⟨heU u hu.1, heh u hu.1⟩
    · simpa only [p, dif_neg hx] using
        (show (0 : Fin 6) ≠ 1 ∧ (0 : Fin 6) ≠ h from ⟨by decide, hh'.1⟩)
  have hp_edge (x z : Fin G.n) (hx : x ∈ N) (hz : z ∈ N)
      (he : G.graph.Adj x z) : p x = p z := by
    have q : Within G.graph (fun w => w ∈ N) x z := .step (.refl hx) he hz
    have hr (u : Fin G.n) : R x u ↔ R z u :=
      ⟨fun hu => ⟨hu.1, q.reverse.trans hu.2⟩, fun hu => ⟨hu.1, q.trans hu.2⟩⟩
    by_cases hex : ∃ u, R x u
    · obtain ⟨u, hu⟩ := hex
      exact (hp_eq x u hu).trans (hp_eq z u ((hr u).mp hu)).symm
    · have hez : ¬ ∃ u, R z u := fun ⟨u, hu⟩ => hex ⟨u, (hr u).mpr hu⟩
      simp only [p, dif_neg hex, dif_neg hez]
  have hp_contact (x : Fin G.n) (hx : x ∈ N) (he : G.graph.Adj x y) : p x ≠ 2 := by
    by_cases hex : ∃ u, R x u
    · obtain ⟨u, hu⟩ := hex
      have hxK : x ∈ K u := by
        simp only [K, Finset.mem_filter]
        exact ⟨hx, hu.2.reverse⟩
      rw [hp_eq x u hu]
      intro heq
      exact hcontact u hu.1 ⟨x, hxK, he⟩ (e.injective (heq.trans hey.symm))
    · simp only [p, dif_neg hex]
      decide
  let d : Fin G.n → Fin 6 := fun x =>
    if x ∈ N then Equiv.swap 0 (p x) (f x) else f x
  have hd_in (x : Fin G.n) (hx : x ∈ N) :
      d x = Equiv.swap 0 (p x) (f x) := by simp [d, hx]
  have hd_out (x : Fin G.n) (hx : x ∉ N) : d x = f x := by simp [d, hx]
  have hcross (x z : Fin G.n) (hxd : x ∈ D) (hzd : z ∈ D)
      (hx : x ∈ N) (hz : z ∉ N) (he : G.graph.Adj x z) : d x ≠ d z := by
    have hzQ : z ∈ insert y C := by
      by_contra hn
      exact hz (Finset.mem_sdiff.mpr ⟨hzd, hn⟩)
    have hfix : Equiv.swap 0 (p x) (f z) = f z := by
      rcases Finset.mem_insert.mp hzQ with hzy | hzC
      · have hxy : G.graph.Adj x y := by rwa [hzy] at he
        rw [hzy, hfy]
        exact Equiv.swap_apply_of_ne_of_ne (by decide) (hp_contact x hx hxy).symm
      · rcases hfC z hzC with heq | heq
        · rw [heq]
          exact Equiv.swap_apply_of_ne_of_ne (by decide) (hp_avoid x).1.symm
        · rw [heq]
          exact Equiv.swap_apply_of_ne_of_ne hh'.1.symm (hp_avoid x).2.symm
    intro heq
    rw [hd_in x hx, hd_out z hz] at heq
    exact hf x hxd z hzd he ((Equiv.swap 0 (p x)).injective (heq.trans hfix.symm))
  have hd : proper A d := by
    intro x hxd z hzd he
    by_cases hx : x ∈ N <;> by_cases hz : z ∈ N
    · intro heq
      rw [hd_in x hx, hd_in z hz, ← hp_edge x z hx hz he] at heq
      exact hf x hxd z hzd he ((Equiv.swap 0 (p x)).injective heq)
    · exact hcross x z hxd hzd hx hz he
    · exact (hcross z x hzd hxd hz hx he.symm).symm
    · rw [hd_out x hx, hd_out z hz]
      exact hf x hxd z hzd he
  have hboundary (x : Fin G.n) (hx : x ∈ T) : d x = e (g x) := by
    rw [hT] at hx
    rcases Finset.mem_union.mp hx with hxUV | hxy
    · rcases Finset.mem_union.mp hxUV with hu | hv
      · have huN := hUN hu
        rw [hd_in x huN, hfU x hu, hp_eq x x ⟨hu, .refl huN⟩]
        exact Equiv.swap_apply_left _ _
      · have hxCT : x ∈ C ∩ T := by rwa [hCT]
        have hxQ : x ∈ insert y C :=
          Finset.mem_insert_of_mem (Finset.mem_inter.mp hxCT).1
        have hxN : x ∉ N := fun hn => (Finset.mem_sdiff.mp hn).2 hxQ
        rw [hd_out x hxN, hfV x hv, hgV x hv v₀ hv₀, hev₀]
    · have heq := Finset.mem_singleton.mp hxy
      have hyN : y ∉ N := fun hn => (Finset.mem_sdiff.mp hn).2 (by simp)
      rw [heq, hd_out y hyN, hfy, hey]
  have hleft (x : Fin G.n) (hx : x ∉ B) : x ∈ A ∪ T := by
    by_cases hxa : x ∈ A
    · exact Finset.mem_union_left _ hxa
    · exact hTD ((hpart x).mpr ⟨hxa, hx⟩)
  have hright (x : Fin G.n) (hx : x ∉ A) : x ∈ B ∪ T := by
    by_cases hxb : x ∈ B
    · exact Finset.mem_union_left _ hxb
    · exact hTB ((hpart x).mpr ⟨hx, hxb⟩)
  refine PaperFour.Glue.partition_glue G 6 A B d (fun x => e (g x)) hsep ?_ ?_ ?_
  · intro x hx z hz he
    exact hd x (hleft x hx) z (hleft z hz) he
  · intro x hx z hz he heq
    exact hg x (hright x hx) z (hright z hz) he (e.injective heq)
  · intro x hxa hxb z hza hzb
    change d x = d z ↔ e (g x) = e (g z)
    rw [hboundary x ((hpart x).mpr ⟨hxa, hxb⟩),
      hboundary z ((hpart z).mpr ⟨hza, hzb⟩)]

end PaperFour.MonochromaticTripleResidualPrescription

#print axioms PaperFour.MonochromaticTripleResidualPrescription.monochromatic_triple_residual_prescription
