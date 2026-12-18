import PaperFour.FixedContract
import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.MonochromaticTripleResidualPrescription

namespace PaperFour.MonochromaticTripleNoSpanningSpare
open C21 C21.Graph Finset
open scoped Classical
private noncomputable def reachBag (G : Graph) (N : Finset (Fin G.n))
    (a : Fin G.n) : Finset (Fin G.n) := by
  classical
  exact N.filter (fun z => Within G.graph (fun w => w ∈ N) a z)

private theorem mem_reachBag {G : Graph} {N : Finset (Fin G.n)} {a z : Fin G.n} :
    z ∈ reachBag G N a ↔ Within G.graph (fun w => w ∈ N) a z := by
  classical
  rw [reachBag, Finset.mem_filter]
  exact ⟨And.right, fun p => ⟨p.finish, p⟩⟩

private theorem within_reachBag {G : Graph} {N : Finset (Fin G.n)} {a x z : Fin G.n}
    (hx : x ∈ reachBag G N a) (hz : z ∈ reachBag G N a) :
    Within G.graph (fun w => w ∈ reachBag G N a) x z := by
  have lift : ∀ {b}, Within G.graph (fun w => w ∈ N) a b →
      Within G.graph (fun w => w ∈ reachBag G N a) a b := by
    intro b p
    induction p with
    | refl ha => exact .refl (mem_reachBag.mpr (.refl ha))
    | step q e hb ih => exact .step ih e (mem_reachBag.mpr (.step q e hb))
  exact (lift (mem_reachBag.mp hx)).reverse.trans (lift (mem_reachBag.mp hz))

private theorem reachBag_eq_of_common_mem {G : Graph} {N : Finset (Fin G.n)}
    {a b z : Fin G.n} (ha : z ∈ reachBag G N a) (hb : z ∈ reachBag G N b) :
    reachBag G N a = reachBag G N b := by
  have p := mem_reachBag.mp ha
  have q := mem_reachBag.mp hb
  ext w
  simp only [mem_reachBag]
  exact ⟨fun r => q.trans (p.reverse.trans r), fun r => p.trans (q.reverse.trans r)⟩

theorem monochromatic_triple_no_spanning_spare : ∀ (G : Graph) (T A B U V : Finset (Fin G.n)) (y : Fin G.n) (h : Fin 6) (f : Fin G.n → Fin 6), let D := A ∪ T; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) → A.Nonempty → T = U ∪ V ∪ {y} → Disjoint U V → y ∉ U ∪ V → U.card = 3 → V.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → h ∈ ({3,4,5} : Finset (Fin 6)) → (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b) → (∀ u ∈ U, f u = 0) → (∀ v ∈ V, f v = 1) → f y = 2 → ¬ (∀ v ∈ V, ∀ w ∈ V, Within G.graph (fun a => a ∈ D ∧ (f a = 1 ∨ f a = h)) v w) := by
  classical
  intro G T A B U V y h f D hcrit hsep hT hA hpart hUV hyUV hUcard hVcard
    hind hh hf hfU hfV hfy hspan
  have hUT : U ⊆ T := by
    intro x hx
    rw [hpart]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))
  have hVT : V ⊆ T := by
    intro x hx
    rw [hpart]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx)))
  have hyT : y ∈ T := by rw [hpart]; simp
  have hyV : y ∉ V := fun hv => hyUV (Finset.mem_union.mpr (Or.inr hv))
  have hUy : ∀ u ∈ U, u ≠ y := by
    intro u hu e
    rw [e] at hu
    exact hyUV (Finset.mem_union.mpr (Or.inl hu))
  have htype : ∀ x ∈ T, x ∈ U ∨ x ∈ V ∨ x = y := by
    intro x hx
    rw [hpart, Finset.mem_union, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with (hu | hv) | e
    · exact Or.inl hu
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr e)
  have hTD : T ⊆ D := fun _ hx => Finset.mem_union.mpr (Or.inr hx)
  have hh0 : h ≠ 0 := by
    intro e
    rw [e] at hh
    exact (by decide : (0 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6))) hh
  have hh2 : h ≠ 2 := by
    intro e
    rw [e] at hh
    exact (by decide : (2 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6))) hh
  have hVne : V.Nonempty := Finset.card_pos.mp (by rw [hVcard]; decide)
  obtain ⟨v₀, hv₀⟩ := hVne
  let P := D.filter (fun x => f x = 1 ∨ f x = h)
  let C := reachBag G P v₀
  have hCP : ∀ x ∈ C, x ∈ D ∧ (f x = 1 ∨ f x = h) := by
    intro x hx
    change x ∈ reachBag G P v₀ at hx
    have hp := (mem_reachBag.mp hx).finish
    exact Finset.mem_filter.mp hp
  have hVC : V ⊆ C := by
    intro x hx
    change x ∈ reachBag G P v₀
    exact mem_reachBag.mpr
      ((hspan v₀ hv₀ x hx).mono (fun z hz => Finset.mem_filter.mpr hz))
  have hUC : ∀ u ∈ U, u ∉ C := by
    intro u hu hc
    have e := (hCP u hc).2
    rw [hfU u hu] at e
    exact e.elim (by decide) (fun he => hh0 he.symm)
  have hyC : y ∉ C := by
    intro hc
    have e := (hCP y hc).2
    rw [hfy] at e
    exact e.elim (by decide) (fun he => hh2 he.symm)
  have hCT : C ∩ T = V := by
    ext x
    constructor
    · intro hx
      obtain ⟨hc, ht⟩ := Finset.mem_inter.mp hx
      rcases htype x ht with hu | hv | e
      · exact (hUC x hu hc).elim
      · exact hv
      · rw [e] at hc
        exact (hyC hc).elim
    · intro hx
      exact Finset.mem_inter.mpr ⟨hVC hx, hVT hx⟩
  let N := D \ insert y C
  let K := reachBag G N
  have hKN : ∀ a x, x ∈ K a → x ∈ N := by
    intro a x hx
    change x ∈ reachBag G N a at hx
    exact (mem_reachBag.mp hx).finish
  have hnC : ∀ x ∈ N, x ∉ C := by
    intro x hx hc
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert.mpr (Or.inr hc))
  have hnY : ∀ x ∈ N, x ≠ y := by
    intro x hx e
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert.mpr (Or.inl e))
  have hUK : ∀ u ∈ U, u ∈ K u := by
    intro u hu
    change u ∈ reachBag G N u
    apply mem_reachBag.mpr
    exact .refl (Finset.mem_sdiff.mpr ⟨hTD (hUT hu), by
      intro hm
      exact (Finset.mem_insert.mp hm).elim (hUy u hu) (hUC u hu)⟩)
  have hKT : ∀ a x, x ∈ K a ∩ T → x ∈ U := by
    intro a x hx
    obtain ⟨hk, ht⟩ := Finset.mem_inter.mp hx
    have hn := hKN a x hk
    rcases htype x ht with hu | hv | e
    · exact hu
    · exact (hnC x hn (hVC hv)).elim
    · exact (hnY x hn e).elim
  let F : Fin G.n → Finset (Fin G.n) :=
    fun x => if x ∈ V then C else if x = y then {y} else K x
  have hFU : ∀ u ∈ U, F u = K u := by
    intro u hu
    have huv : u ∉ V := fun hv => Finset.disjoint_left.mp hUV hu hv
    simp [F, huv, hUy u hu]
  have hFV : ∀ v ∈ V, F v = C := by
    intro v hv
    simp [F, hv]
  have hFy : F y = {y} := by simp [F, hyV]
  have hFclass : ∀ x ∈ T, F x = K x ∨ F x = C ∨ F x = {y} := by
    intro x hx
    rcases htype x hx with hu | hv | e
    · exact Or.inl (hFU x hu)
    · exact Or.inr (Or.inl (hFV x hv))
    · exact Or.inr (Or.inr (by rw [e, hFy]))
  have hFself : ∀ x ∈ T, x ∈ F x := by
    intro x hx
    rcases htype x hx with hu | hv | e
    · rw [hFU x hu]
      exact hUK x hu
    · rw [hFV x hv]
      exact hVC hv
    · rw [e, hFy]
      simp
  have hFsub : ∀ x ∈ T, F x ⊆ D := by
    intro x hx
    rcases hFclass x hx with e | e | e <;> rw [e]
    · exact fun z hz => (Finset.mem_sdiff.mp (hKN x z hz)).1
    · exact fun z hz => (hCP z hz).1
    · intro z hz
      rw [Finset.mem_singleton.mp hz]
      exact hTD hyT
  have hFmeet : ∀ a ∈ T, ∀ b ∈ T, ∀ z ∈ F a, z ∈ F b → F a = F b := by
    intro a ha b hb z hza hzb
    rcases hFclass a ha with ea | ea | ea <;>
      rcases hFclass b hb with eb | eb | eb <;>
      rw [ea] at hza <;> rw [eb] at hzb <;> rw [ea, eb]
    · exact reachBag_eq_of_common_mem hza hzb
    · exact (hnC z (hKN a z hza) hzb).elim
    · exact (hnY z (hKN a z hza) (Finset.mem_singleton.mp hzb)).elim
    · exact (hnC z (hKN b z hzb) hza).elim
    · exact (hyC ((Finset.mem_singleton.mp hzb) ▸ hza)).elim
    · exact (hnY z (hKN b z hzb) (Finset.mem_singleton.mp hza)).elim
    · exact (hyC ((Finset.mem_singleton.mp hza) ▸ hzb)).elim
  have hFconn : ∀ a ∈ T, ∀ x ∈ F a, ∀ z ∈ F a,
      Within G.graph (fun w => w ∈ F a) x z := by
    intro a ha
    rcases hFclass a ha with e | e | e <;> rw [e]
    · exact fun x hx z hz => within_reachBag hx hz
    · exact fun x hx z hz => within_reachBag hx hz
    · intro x hx z hz
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hz]
      exact .refl (by simp)
  have hFind : ∀ a ∈ T, G.graph.IsIndepSet (↑(F a ∩ T) : Set (Fin G.n)) := by
    intro a ha
    rcases hFclass a ha with e | e | e <;> rw [e]
    · intro x hx z hz _ hadj
      exact hf x (hTD (Finset.mem_inter.mp hx).2) z (hTD (Finset.mem_inter.mp hz).2)
        hadj ((hfU x (hKT a x hx)).trans (hfU z (hKT a z hz)).symm)
    · rw [hCT]
      intro x hx z hz _ hadj
      exact hf x (hTD (hVT hx)) z (hTD (hVT hz)) hadj
        ((hfV x hx).trans (hfV z hz).symm)
    · intro x hx z hz hne
      have ex : x = y := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
      have ez : z = y := Finset.mem_singleton.mp (Finset.mem_inter.mp hz).1
      exact (hne (ex.trans ez.symm)).elim
  let pick (S : Finset (Fin G.n)) : Fin G.n :=
    if hs : (S ∩ T).Nonempty then hs.choose else y
  let r : Fin G.n → Fin G.n := fun x => pick (F x)
  let R := T.image r
  have hrmem : ∀ x ∈ T, r x ∈ F x ∩ T := by
    intro x hx
    have hs : (F x ∩ T).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hFself x hx, hx⟩⟩
    change (if ht : (F x ∩ T).Nonempty then ht.choose else y) ∈ F x ∩ T
    split
    · rename_i ht
      exact ht.choose_spec
    · rename_i ht
      exact (ht hs).elim
  have hrF : ∀ x ∈ T, F (r x) = F x := by
    intro x hx
    obtain ⟨hm, ht⟩ := Finset.mem_inter.mp (hrmem x hx)
    exact hFmeet (r x) ht x hx (r x) (hFself (r x) ht) hm
  have hrEq : ∀ x ∈ T, ∀ z ∈ T, r x = r z ↔ F x = F z := by
    intro x hx z hz
    constructor
    · intro e
      exact (hrF x hx).symm.trans ((congrArg F e).trans (hrF z hz))
    · exact congrArg pick
  have hRsub : R ⊆ T := by
    intro i hi
    obtain ⟨x, hx, e⟩ := Finset.mem_image.mp (show i ∈ T.image r from hi)
    rw [← e]
    exact (Finset.mem_inter.mp (hrmem x hx)).2
  have hrR : ∀ x ∈ T, r x ∈ R := by
    intro x hx
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hrfix : ∀ i ∈ R, r i = i := by
    intro i hi
    obtain ⟨x, hx, e⟩ := Finset.mem_image.mp (show i ∈ T.image r from hi)
    rw [← e]
    exact (hrEq (r x) (hRsub (hrR x hx)) x hx).mpr (hrF x hx)
  have htrace : ∀ i ∈ R, ∀ x ∈ T, x ∈ F i ↔ r x = i := by
    intro i hi x hx
    have hiT := hRsub hi
    constructor
    · intro hm
      exact ((hrEq x hx i hiT).mpr (hFmeet x hx i hiT x (hFself x hx) hm)).trans
        (hrfix i hi)
    · intro e
      have ef := (hrEq x hx i hiT).mp (e.trans (hrfix i hi).symm)
      rw [← ef]
      exact hFself x hx
  have hFdis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (F i) (F j) := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    have e := hFmeet i (hRsub hi) j (hRsub hj) z hzi hzj
    exact hne ((hrfix i hi).symm.trans
      (((hrEq i (hRsub hi) j (hRsub hj)).mpr e).trans (hrfix j hj)))
  have hABT : Disjoint A (B ∪ T) := by
    apply Finset.disjoint_left.mpr
    intro x ha hx
    rcases Finset.mem_union.mp hx with hb | ht
    · exact Finset.disjoint_left.mp hsep.1 ha hb
    · exact (hT x).mp ht |>.1 ha
  have hBT : Disjoint B T := by
    apply Finset.disjoint_left.mpr
    intro x hb ht
    exact (hT x).mp ht |>.2 hb
  obtain ⟨g, hg, hgeq, hgcontact⟩ :=
    RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T R r F hcrit hABT hBT hA hRsub hrR hrfix
      (fun i hi => ⟨hFsub i (hRsub hi), htrace i hi, hFconn i (hRsub hi),
        hFind i (hRsub hi)⟩) hFdis
  have hgV : ∀ v ∈ V, ∀ w ∈ V, g v = g w := by
    intro v hv w hw
    exact hgeq v (hVT hv) w (hVT hw)
      ((hrEq v (hVT hv) w (hVT hw)).mpr ((hFV v hv).trans (hFV w hw).symm))
  have hgK : ∀ u ∈ U, ∀ v ∈ U, K u = K v → g u = g v := by
    intro u hu v hv e
    apply hgeq u (hUT hu) v (hUT hv)
    apply (hrEq u (hUT hu) v (hUT hv)).mpr
    rw [hFU u hu, hFU v hv, e]
  have hgy : ∀ u ∈ U, (∃ z ∈ K u, G.graph.Adj z y) → g u ≠ g y := by
    intro u hu hz
    have hne : r u ≠ r y := by
      intro e
      have ef := (hrEq u (hUT hu) y hyT).mp e
      rw [hFU u hu, hFy] at ef
      have hm := hUK u hu
      rw [ef] at hm
      exact hUy u hu (Finset.mem_singleton.mp hm)
    apply hgcontact u (hUT hu) y hyT hne
    obtain ⟨z, hzK, hadj⟩ := hz
    refine ⟨z, ?_, y, ?_, hadj⟩
    · rw [hrF u (hUT hu), hFU u hu]
      exact hzK
    · rw [hrF y hyT, hFy]
      simp
  have hcol : G.graph.Colorable 6 :=
    MonochromaticTripleResidualPrescription.monochromatic_triple_residual_prescription
      G T A B U V C y h f g hsep hT hpart hUV hyUV hUcard hVcard hind hh
      (fun x hx => (hCP x hx).1) hCT hf hg hfU hfV hfy
      (fun x hx => (hCP x hx).2) hgV hgK hgy
  first
  | exact hcrit.1 hcol
  | exact hcrit.not_colorable hcol
  | unfold SevenColour.CriticalAt at hcrit
    aesop

end PaperFour.MonochromaticTripleNoSpanningSpare

#print axioms PaperFour.MonochromaticTripleNoSpanningSpare.monochromatic_triple_no_spanning_spare
