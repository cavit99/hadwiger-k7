import PaperFour.PairPrescription
import PaperFour.SpareBlocks
import PaperFour.SideContract
import PaperFour.Quotient

namespace PaperFour.PaletteCanonicalSpareQuotient
open C21 C21.Graph Finset
open scoped Classical
theorem palette_canonical_spare_quotient : ∀ (G : Graph) (q : ℕ) (A B T U C R : Finset (Fin G.n)) (x y z : Fin G.n) (a b s h : Fin q) (f : Fin G.n → Fin q), let good := fun (D : Finset (Fin G.n)) (d : Fin G.n → Fin q) => ∀ u ∉ D, ∀ v ∉ D, G.graph.Adj u v → d u ≠ d v; let off := fun v => v ∉ B ∧ v ∉ C ∧ v ∉ R; let left := fun v => v ∉ B ∧ (f v = a ∨ f v = h); let right := fun v => v ∉ B ∧ v ∉ C ∧ (f v = b ∨ f v = h); SevenColour.CriticalAt q G → A.Nonempty → B.Nonempty → G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) → T = U ∪ {x,y,z} → Disjoint U {x,y,z} → [x,y,z].Nodup → [a,b,s,h].Nodup → good B f → (∀ u ∈ U, f u = s) → f x = a → f y = a → f z = b → (∀ v, v ∈ C ↔ Within G.graph left x v) → (∀ v, v ∈ R ↔ Within G.graph right z v) → (∀ (d : Fin G.n → Fin q) (i : Fin q), good B d → (∀ v ∈ T, d v = i ↔ v ∈ U) → ¬ Set.InjOn d (↑({x,y,z} : Finset (Fin G.n)) : Set (Fin G.n))) → C ∩ T = {x,y} ∧ R ∩ T = {z} ∧ (∀ u ∈ U, off u) ∧ ∃ g : Fin G.n → Fin q, good A g ∧ (∀ v ∈ C, g v = g x) ∧ (∀ v ∈ R, g v = g z) ∧ (∀ u ∈ U, ∀ v, Within G.graph off u v → g u = g v) ∧ ∀ u v, (u ∈ C ∧ (v ∈ R ∨ off v) ∨ u ∈ R ∧ off v) → G.graph.Adj u v → g u ≠ g v := by
  classical
  intro G q A B T U C R x y z a b s h f good off L P
  intro hcrit _ _ _ hT hset hdis hpts hpal hf hfU hfx hfy hfz hC hR hforce
  simp [List.nodup_cons, List.mem_cons] at hpts hpal
  have hxy : x ≠ y := by tauto
  have hab : a ≠ b := by tauto
  have has : a ≠ s := by tauto
  have hah : a ≠ h := by tauto
  have hbs : b ≠ s := by tauto
  have hbh : b ≠ h := by tauto
  have hsh : s ≠ h := by tauto
  have htCases {v : Fin G.n} (hv : v ∈ T) :
      v ∈ U ∨ v = x ∨ v = y ∨ v = z := by
    simpa only [hset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] using hv
  have hxT : x ∈ T := by simp [hset]
  have hyT : y ∈ T := by simp [hset]
  have hzT : z ∈ T := by simp [hset]
  have htB {v : Fin G.n} (hv : v ∈ T) : v ∉ B := ((hT v).1 hv).2
  have htU {v : Fin G.n} (hv : v ∈ U) : v ∈ T := by simp [hset, hv]
  have hnU {v : Fin G.n} (hv : v ∈ ({x,y,z} : Finset (Fin G.n))) : v ∉ U :=
    fun hu => Finset.disjoint_left.mp hdis hu hv
  have hcL {v : Fin G.n} (hv : v ∈ C) : L v := ((hC v).1 hv).finish
  have hrP {v : Fin G.n} (hv : v ∈ R) : P v := ((hR v).1 hv).finish
  have hxC : x ∈ C := (hC x).2 (.refl ⟨htB hxT, Or.inl hfx⟩)
  have hzC : z ∉ C := by
    intro hz
    rcases (hcL hz).2 with e | e
    · exact hab (e.symm.trans hfz)
    · exact hbh (hfz.symm.trans e)
  have hzR : z ∈ R := (hR z).2 (.refl ⟨htB hzT, hzC, Or.inl hfz⟩)
  have hUoff : ∀ u ∈ U, off u := by
    intro u hu
    refine ⟨htB (htU hu), ?_, ?_⟩
    · intro hc
      rcases (hcL hc).2 with e | e
      · exact has (e.symm.trans (hfU u hu))
      · exact hsh ((hfU u hu).symm.trans e)
    · intro hr
      rcases (hrP hr).2.2 with e | e
      · exact hbs (e.symm.trans (hfU u hu))
      · exact hsh ((hfU u hu).symm.trans e)
  have hyC : y ∈ C := by
    by_contra hyn
    let d : Fin G.n → Fin q := fun v =>
      if v ∈ C then Equiv.swap a h (f v) else f v
    have hfix {u v : Fin G.n} (hu : u ∈ C) (hv : v ∉ C) (hvB : v ∉ B)
        (e : G.graph.Adj u v) : Equiv.swap a h (f v) = f v := by
      have hn : ¬ (f v = a ∨ f v = h) := fun hvcol =>
        hv ((hC v).2 (.step ((hC u).1 hu) e ⟨hvB, hvcol⟩))
      exact Equiv.swap_apply_of_ne_of_ne (fun he => hn (Or.inl he))
        (fun he => hn (Or.inr he))
    have hdgood : good B d := by
      intro u hu v hv e
      by_cases huc : u ∈ C <;> by_cases hvc : v ∈ C
      · simp only [d, if_pos huc, if_pos hvc]
        exact fun he => hf u hu v hv e ((Equiv.swap a h).injective he)
      · simp only [d, if_pos huc, if_neg hvc]
        intro he
        exact hf u hu v hv e
          ((Equiv.swap a h).injective (he.trans (hfix huc hvc hv e).symm))
      · simp only [d, if_neg huc, if_pos hvc]
        intro he
        exact hf u hu v hv e
          ((Equiv.swap a h).injective ((hfix hvc huc hu e.symm).trans he))
      · simpa only [d, if_neg huc, if_neg hvc] using hf u hu v hv e
    have hdx : d x = h := by simp [d, hxC, hfx, Equiv.swap_apply_left]
    have hdy : d y = a := by simp [d, hyn, hfy]
    have hdz : d z = b := by simp [d, hzC, hfz]
    have hdU : ∀ v ∈ T, d v = s ↔ v ∈ U := by
      intro v hv
      rcases htCases hv with hu | rfl | rfl | rfl
      · have hdv : d v = s := by simp [d, (hUoff v hu).2.1, hfU v hu]
        exact iff_of_true hdv hu
      · exact iff_of_false (by simpa only [hdx] using hsh.symm) (hnU (by simp))
      · exact iff_of_false (by simpa only [hdy] using has) (hnU (by simp))
      · exact iff_of_false (by simpa only [hdz] using hbs) (hnU (by simp))
    apply hforce d s hdgood hdU
    intro u hu v hv he
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with eu | eu | eu <;> rcases hv with ev | ev | ev <;>
      subst u <;> subst v <;>
      first
      | rfl
      | simp [hdx, hdy, hdz, hab, hab.symm, hah, hah.symm, hbh, hbh.symm] at he
  have hxR : x ∉ R := fun hr => (hrP hr).2.1 hxC
  have hyR : y ∉ R := fun hr => (hrP hr).2.1 hyC
  have hCT : C ∩ T = {x,y} := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, ht⟩
      rcases htCases ht with hu | rfl | rfl | rfl
      · exact False.elim ((hUoff v hu).2.1 hc)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hzC hc)
    · rintro (rfl | rfl)
      · exact ⟨hxC, hxT⟩
      · exact ⟨hyC, hyT⟩
  have hRT : R ∩ T = {z} := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, ht⟩
      rcases htCases ht with hu | rfl | rfl | rfl
      · exact False.elim ((hUoff v hu).2.2 hr)
      · exact False.elim (hxR hr)
      · exact False.elim (hyR hr)
      · rfl
    · rintro rfl
      exact ⟨hzR, hzT⟩
  have hlabel {v : Fin G.n} (hv : v ∈ T) :
      f v = if v ∈ C then a else if v ∈ R then b else s := by
    rcases htCases hv with hu | rfl | rfl | rfl
    · simpa only [if_neg (hUoff v hu).2.1, if_neg (hUoff v hu).2.2] using hfU v hu
    · simpa only [if_pos hxC] using hfx
    · simpa only [if_pos hyC] using hfy
    · simpa only [if_neg hzC, if_pos hzR] using hfz
  let bag : Fin G.n → Fin G.n → Prop := fun u v =>
    (u ∈ C ∧ v ∈ C) ∨ (u ∈ R ∧ v ∈ R) ∨
      ∃ w ∈ U, Within G.graph off w u ∧ Within G.graph off w v
  have hsymm {u v : Fin G.n} (he : G.graph.Adj u v ∧ bag u v) :
      G.graph.Adj v u ∧ bag v u := by
    refine ⟨he.1.symm, ?_⟩
    rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨w, hw, pu, pv⟩
    · exact Or.inl ⟨hv, hu⟩
    · exact Or.inr (Or.inl ⟨hv, hu⟩)
    · exact Or.inr (Or.inr ⟨w, hw, pv, pu⟩)
  have hloop (u : Fin G.n) : ¬ (G.graph.Adj u u ∧ bag u u) :=
    fun he => he.1.ne rfl
  let J : SimpleGraph (Fin G.n) :=
    { Adj := fun u v => G.graph.Adj u v ∧ bag u v
      symm := by
        first
        | exact @hsymm
        | exact ⟨@hsymm⟩
      loopless := by
        first
        | exact hloop
        | exact ⟨hloop⟩ }
  have hJ : J ≤ G.graph := fun _ _ e => e.1
  have hlift {D : Fin G.n → Prop}
      (hb : ∀ u v, D u → D v → bag u v) {u v : Fin G.n}
      (p : Within G.graph D u v) : J.Reachable u v := by
    induction p with
    | refl _ => exact ⟨SimpleGraph.Walk.nil⟩
    | step p e hv ih =>
        obtain ⟨w⟩ := ih
        exact ⟨w.append (.cons ⟨e, hb _ _ p.finish hv⟩ .nil)⟩
  have hreachC {v : Fin G.n} (hv : v ∈ C) : J.Reachable x v := by
    apply hlift (D := fun w => w ∈ C) (fun _ _ hu hw => Or.inl ⟨hu, hw⟩)
    exact (SpareBlocks.within_inComponent ((hC v).1 hv)).mono
      (fun w hw => (hC w).2 hw)
  have hreachR {v : Fin G.n} (hv : v ∈ R) : J.Reachable z v := by
    apply hlift (D := fun w => w ∈ R) (fun _ _ hu hw => Or.inr (Or.inl ⟨hu, hw⟩))
    exact (SpareBlocks.within_inComponent ((hR v).1 hv)).mono
      (fun w hw => (hR w).2 hw)
  have hreachOff {u v : Fin G.n} (hu : u ∈ U)
      (p : Within G.graph off u v) : J.Reachable u v :=
    hlift (D := fun w => Within G.graph off u w)
      (fun _ _ p₁ p₂ => Or.inr (Or.inr ⟨u, hu, p₁, p₂⟩))
      (SpareBlocks.within_inComponent p)
  have hedge {u v : Fin G.n} (e : J.Adj u v) :
      u ∉ B ∧ v ∉ B ∧ (u ∈ C ↔ v ∈ C) ∧ (u ∈ R ↔ v ∈ R) := by
    rcases (show bag u v from e.2) with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨w, hw, pu, pv⟩
    · exact ⟨(hcL hu).1, (hcL hv).1, iff_of_true hu hv,
        iff_of_false (fun hr => (hrP hr).2.1 hu) (fun hr => (hrP hr).2.1 hv)⟩
    · exact ⟨(hrP hu).1, (hrP hv).1, iff_of_false (hrP hu).2.1 (hrP hv).2.1,
        iff_of_true hu hv⟩
    · have hu := pu.finish
      have hv := pv.finish
      exact ⟨hu.1, hv.1, iff_of_false hu.2.1 hv.2.1, iff_of_false hu.2.2 hv.2.2⟩
  have hreach {u v : Fin G.n} (p : J.Reachable u v) :
      u = v ∨ (u ∉ B ∧ v ∉ B ∧ (u ∈ C ↔ v ∈ C) ∧ (u ∈ R ↔ v ∈ R)) := by
    obtain ⟨p⟩ := p
    induction p with
    | nil => exact Or.inl rfl
    | cons e p ih =>
        obtain ⟨hu, hm, hc₁, hr₁⟩ := hedge e
        rcases ih with rfl | ⟨_, hv, hc₂, hr₂⟩
        · exact Or.inr ⟨hu, hm, hc₁, hr₁⟩
        · exact Or.inr ⟨hu, hv, hc₁.trans hc₂, hr₁.trans hr₂⟩
  obtain ⟨g, hconst, hdiff⟩ :=
    Quotient.colour_components G q hcrit J hJ x y (hreachC hyC) hxy
  refine ⟨hCT, hRT, hUoff, g, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv e
    apply hdiff u v e
    intro p
    rcases hreach p with huv | ⟨huB, hvB, hc, hr⟩
    · exact e.ne huv
    · apply hf u huB v hvB e
      rw [hlabel ((hT u).2 ⟨hu, huB⟩), hlabel ((hT v).2 ⟨hv, hvB⟩)]
      simp only [hc, hr]
  · intro v hv
    exact (hconst x v (hreachC hv)).symm
  · intro v hv
    exact (hconst z v (hreachR hv)).symm
  · intro u hu v p
    exact hconst u v (hreachOff hu p)
  · intro u v huv e
    apply hdiff u v e
    intro p
    rcases hreach p with he | ⟨_, _, hc, hr⟩
    · exact e.ne he
    · rcases huv with ⟨huC, hvR | hvOff⟩ | ⟨huR, hvOff⟩
      · exact (hrP hvR).2.1 (hc.mp huC)
      · exact hvOff.2.1 (hc.mp huC)
      · exact hvOff.2.2 (hr.mp huR)

end PaperFour.PaletteCanonicalSpareQuotient

#print axioms PaperFour.PaletteCanonicalSpareQuotient.palette_canonical_spare_quotient
