import PaperFour.ReversibleEndpointBagsAlongRim
import PaperFour.FixedContract
import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.ResidualGlue
import PaperFour.Glue

namespace PaperFour.ReversibleCrossedRoutePaletteConflict
open C21 C21.Graph Finset
open scoped Classical
theorem reversible_crossed_route_palette_conflict : ∀ (G : Graph) (T A B U P R X Y F K : Finset (Fin G.n)) (y t : Fin G.n) (l : G.graph.Walk y t) (f g : Fin G.n → Fin 6), let D := A ∪ T; let L := l.support.toFinset; let conn := fun (J : Finset (Fin G.n)) => ∀ a ∈ J, ∀ b ∈ J, Within G.graph (fun v => v ∈ J) a b; let touch := fun (J J' : Finset (Fin G.n)) => ∃ a ∈ J, ∃ b ∈ J', G.graph.Adj a b; let proper := fun (c : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → c a ≠ c b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) → T = U ∪ P ∪ {y,t} → Disjoint U (P ∪ {y,t}) → Disjoint P {y,t} → y ≠ t → U.card = 3 → P.card = 2 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → touch {y} P → proper f → proper g → (∀ u ∈ U, g u = 0) → (∀ p ∈ P, g p = 1 ∧ f p = 1) → g y = 2 → g t = 3 → f t = 1 → (∀ v ∈ D, f v = g v ∨ f v = Equiv.swap (1 : Fin 6) 3 (g v)) → R ⊆ D → R ∩ T = P → conn R → (∀ v ∈ R, g v = 1 ∨ g v = 4) → L ⊆ D \ (R ∪ X ∪ Y) → (∀ v ∈ L, g v = 2 ∨ g v = 3) → Disjoint X Y → U ⊆ X ∪ Y → (∀ J ∈ [X,Y], J ⊆ D \ (R ∪ L) ∧ (J ∩ U).Nonempty ∧ conn J ∧ ∀ a ∈ J, ∀ b ∈ D \ (R ∪ L), G.graph.Adj a b → b ∈ J) → F ∪ K ⊆ D \ (R ∪ X ∪ Y) → Disjoint F K → y ∈ F → t ∈ K → conn F → conn K → touch F X → touch K Y → touch X {t} → touch Y {y} → False := by
  classical
  intro G T A B U P R X Y F K y t l f g D L conn touch proper
    hcrit hab hcut hT _ _ hyt _ hPcard _ hyP hf hg hgU hgP hgy hgt hft hrest
    hRD hRT hRc hRg hLN hLg hXY hUXY hbags hFN hFK hyF htK hFc hKc
    hFX hKY hXt hYy
  let N := D \ (R ∪ X ∪ Y)
  let H := D \ (R ∪ L)
  have nmem (v : Fin G.n) : v ∈ N ↔ v ∈ D ∧ v ∉ R ∧ v ∉ X ∧ v ∉ Y := by
    simp [N, not_or, and_assoc]
  have hmem (v : Fin G.n) : v ∈ H ↔ v ∈ D ∧ v ∉ R ∧ v ∉ L := by
    simp [H, not_or]
  have tD : T ⊆ D := fun _ hv => mem_union_right _ hv
  have tU : U ⊆ T := by
    intro v hv
    rw [hT]
    exact mem_union_left _ (mem_union_left _ hv)
  have tP : P ⊆ T := by
    intro v hv
    rw [hT]
    exact mem_union_left _ (mem_union_right _ hv)
  have ytT : ({y,t} : Finset (Fin G.n)) ⊆ T := by
    intro v hv
    rw [hT]
    exact mem_union_right _ hv
  have hyT : y ∈ T := ytT (by simp)
  have htT : t ∈ T := ytT (by simp)
  have tc (v : Fin G.n) (hv : v ∈ T) : v ∈ U ∨ v ∈ P ∨ v = y ∨ v = t := by
    simpa only [hT, mem_union, mem_insert, mem_singleton, or_assoc] using hv
  have rP (v : Fin G.n) (hv : v ∈ T) : v ∈ R ↔ v ∈ P := by
    rw [← hRT]
    simp [hv]
  have walkEnds {a b : Fin G.n} (w : G.graph.Walk a b) :
      a ∈ w.support ∧ b ∈ w.support := by
    induction w <;> simp_all [SimpleGraph.Walk.support]
  have hyL : y ∈ L := by simpa [L] using (walkEnds l).1
  have htL : t ∈ L := by simpa [L] using (walkEnds l).2
  have hyN := hLN hyL
  have htN := hLN htL
  have nT : N ∩ T = {y,t} := by
    ext v
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hvN, hvT⟩
      obtain ⟨_, nr, nx, ny⟩ := (nmem v).1 hvN
      rcases tc v hvT with hu | hp | ey | et
      · exact ((mem_union.mp (hUXY hu)).elim nx ny).elim
      · exact (nr ((rP v hvT).2 hp)).elim
      · exact Or.inl ey
      · exact Or.inr et
    · rintro (ey | et)
      · rw [ey]
        exact ⟨hyN, hyT⟩
      · rw [et]
        exact ⟨htN, htT⟩
  obtain ⟨W, hFW, hWN, hWK, hWc, hWT, hKT, hWKtouch⟩ :=
    PaperFour.ReversibleEndpointBagsAlongRim.reversible_endpoint_bags_along_rim
      G T N F K y t l hyt nT hLN hFN hyF htK hFK hFc hKc
  have hKN : K ⊆ N := fun _ hv => hFN (mem_union_right _ hv)
  obtain ⟨hXH, hxne, hXc, hXclosed⟩ := hbags X (by simp)
  obtain ⟨hYH, hzne, hYc, hYclosed⟩ := hbags Y (by simp)
  obtain ⟨x, hx⟩ := hxne
  obtain ⟨z, hz⟩ := hzne
  obtain ⟨p, hp⟩ : P.Nonempty := by
    apply Finset.card_pos.mp
    rw [hPcard]
    decide
  obtain ⟨hxX, hxU⟩ := mem_inter.mp hx
  obtain ⟨hzY, hzU⟩ := mem_inter.mp hz
  have hpR := (rP p (tP hp)).2 hp
  have hyW := hFW hyF
  have hAne : A.Nonempty := by
    by_contra hn
    have hconst (v : Fin G.n) (hv : v ∈ R) : g v = 1 := by
      rcases mem_union.mp (hRD hv) with ha | ht
      · exact (hn ⟨v, ha⟩).elim
      · exact (hgP v ((rP v ht).1 hv)).1
    have huniq (v : Fin G.n)
        (path : Within G.graph (fun w => w ∈ R) p v) : p = v := by
      induction path with
      | refl => rfl
      | step q adj hz ih =>
        rw [← ih] at adj
        exact (hg p (hRD hpR) _ (hRD hz) adj
          ((hconst p hpR).trans (hconst _ hz).symm)).elim
    have hsub : P ⊆ {p} := by
      intro v hv
      exact mem_singleton.mpr (huniq v (hRc p hpR v ((rP v (tP hv)).2 hv))).symm
    have hle := Finset.card_le_card hsub
    rw [hPcard, Finset.card_singleton] at hle
    omega
  have hHU (J : Finset (Fin G.n)) (hJ : J ⊆ H)
      (v : Fin G.n) (hv : v ∈ J) (hvT : v ∈ T) : v ∈ U := by
    obtain ⟨_, hnr, hnl⟩ := (hmem v).1 (hJ hv)
    rcases tc v hvT with hu | hp' | ey | et
    · exact hu
    · exact (hnr ((rP v hvT).2 hp')).elim
    · exact (hnl (ey.symm ▸ hyL)).elim
    · exact (hnl (et.symm ▸ htL)).elim
  let J : Fin 5 → Finset (Fin G.n) := ![W,K,R,X,Y]
  let a : Fin 5 → Fin G.n := ![y,t,p,x,z]
  have hNdis (Q : Finset (Fin G.n)) (hQ : Q ⊆ N) :
      Disjoint Q R ∧ Disjoint Q X ∧ Disjoint Q Y :=
    ⟨Finset.disjoint_left.2 (fun {v} hv => ((nmem v).1 (hQ hv)).2.1),
      Finset.disjoint_left.2 (fun {v} hv => ((nmem v).1 (hQ hv)).2.2.1),
      Finset.disjoint_left.2 (fun {v} hv => ((nmem v).1 (hQ hv)).2.2.2)⟩
  obtain ⟨hWR, hWX, hWY⟩ := hNdis W hWN
  obtain ⟨hKR, hKX, hKYdis⟩ := hNdis K hKN
  have hRX : Disjoint R X :=
    Finset.disjoint_left.2 (fun {v} hv hvX => ((hmem v).1 (hXH hvX)).2.1 hv)
  have hRY : Disjoint R Y :=
    Finset.disjoint_left.2 (fun {v} hv hvY => ((hmem v).1 (hYH hvY)).2.1 hv)
  have hdis (i j : Fin 5) (h : i ≠ j) : Disjoint (J i) (J j) := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact (h rfl).elim
      | exact hWK
      | exact hWK.symm
      | exact hWR
      | exact hWR.symm
      | exact hWX
      | exact hWX.symm
      | exact hWY
      | exact hWY.symm
      | exact hKR
      | exact hKR.symm
      | exact hKX
      | exact hKX.symm
      | exact hKYdis
      | exact hKYdis.symm
      | exact hRX
      | exact hRX.symm
      | exact hRY
      | exact hRY.symm
      | exact hXY
      | exact hXY.symm
  have haJ (i : Fin 5) : a i ∈ J i := by
    fin_cases i <;> simp [a, J, hyW, htK, hpR, hxX, hzY]
  have haT (i : Fin 5) : a i ∈ T := by
    fin_cases i <;> simp [a, hyT, htT, tP hp, tU hxU, tU hzU]
  have aInj : Function.Injective a := by
    intro i j e
    by_contra hn
    exact Finset.disjoint_left.mp (hdis i j hn) (haJ i) (e.symm ▸ haJ j)
  have hJD (i : Fin 5) : J i ⊆ D := by
    have wD : W ⊆ D := fun v hv => ((nmem v).1 (hWN hv)).1
    have kD : K ⊆ D := fun v hv => ((nmem v).1 (hKN hv)).1
    have xD : X ⊆ D := fun v hv => ((hmem v).1 (hXH hv)).1
    have zD : Y ⊆ D := fun v hv => ((hmem v).1 (hYH hv)).1
    fin_cases i
    · simpa [J] using wD
    · simpa [J] using kD
    · simpa [J] using hRD
    · simpa [J] using xD
    · simpa [J] using zD
  have hJC (i : Fin 5) : conn (J i) := by
    fin_cases i
    · exact hWc
    · exact hKc
    · exact hRc
    · exact hXc
    · exact hYc
  have wT (v : Fin G.n) (hv : v ∈ W) (hvT : v ∈ T) : v = y := by
    have hm : v ∈ W ∩ T := mem_inter.mpr ⟨hv, hvT⟩
    simpa [hWT] using hm
  have kT (v : Fin G.n) (hv : v ∈ K) (hvT : v ∈ T) : v = t := by
    have hm : v ∈ K ∩ T := mem_inter.mpr ⟨hv, hvT⟩
    simpa [hKT] using hm
  have hJg (i : Fin 5) (v : Fin G.n) (hv : v ∈ J i) (hvT : v ∈ T) :
      g v = g (a i) := by
    fin_cases i
    · exact congrArg g (wT v hv hvT)
    · exact congrArg g (kT v hv hvT)
    · exact (hgP v ((rP v hvT).1 hv)).1.trans (hgP p hp).1.symm
    · exact (hgU v (hHU X hXH v hv hvT)).trans (hgU x hxU).symm
    · exact (hgU v (hHU Y hYH v hv hvT)).trans (hgU z hzU).symm
  have cover (v : Fin G.n) (hv : v ∈ T) : ∃ i, v ∈ J i := by
    rcases tc v hv with hu | hp' | ey | et
    · rcases mem_union.mp (hUXY hu) with hvX | hvY
      · exact ⟨3, hvX⟩
      · exact ⟨4, hvY⟩
    · exact ⟨2, (rP v hv).2 hp'⟩
    · exact ⟨0, ey.symm ▸ hyW⟩
    · exact ⟨1, et.symm ▸ htK⟩
  let idx (v : Fin G.n) : Fin 5 := if h : ∃ i, v ∈ J i then h.choose else 0
  have idxMem (v : Fin G.n) (h : ∃ i, v ∈ J i) : v ∈ J (idx v) := by
    simpa only [idx, dif_pos h] using h.choose_spec
  have idxEq (i : Fin 5) (v : Fin G.n) (hv : v ∈ J i) : idx v = i := by
    by_contra hn
    exact Finset.disjoint_left.mp (hdis (idx v) i hn) (idxMem v ⟨i, hv⟩) hv
  let S := Finset.univ.image a
  let r := fun v => a (idx v)
  let M := fun v => J (idx v)
  have ownT : ∀ v ∈ T, r v ∈ S := fun v _ =>
    mem_image.mpr ⟨idx v, mem_univ _, rfl⟩
  have ownFix : ∀ v ∈ S, r v = v := by
    intro v hv
    obtain ⟨i, _, e⟩ := mem_image.mp hv
    rw [← e]
    change a (idx (a i)) = a i
    rw [idxEq i (a i) (haJ i)]
  have ownBags : ∀ v ∈ S, M v ⊆ D ∧
      (∀ u ∈ T, u ∈ M v ↔ r u = v) ∧ conn (M v) ∧
      G.graph.IsIndepSet (↑(M v ∩ T) : Set (Fin G.n)) := by
    intro v hv
    obtain ⟨i, _, e⟩ := mem_image.mp hv
    rw [← e]
    have hm : M (a i) = J i := by
      change J (idx (a i)) = J i
      rw [idxEq i (a i) (haJ i)]
    rw [hm]
    refine ⟨hJD i, ?_, hJC i, ?_⟩
    · intro u hu
      constructor
      · intro huJ
        change a (idx u) = a i
        rw [idxEq i u huJ]
      · intro he
        change a (idx u) = a i at he
        have hi := idxMem u (cover u hu)
        rwa [aInj he] at hi
    · intro u hu v hv huv adj
      obtain ⟨huJ, huT⟩ := mem_inter.mp (Finset.mem_coe.mp hu)
      obtain ⟨hvJ, hvT⟩ := mem_inter.mp (Finset.mem_coe.mp hv)
      exact hg u (tD huT) v (tD hvT) adj
        ((hJg i u huJ huT).trans (hJg i v hvJ hvT).symm)
  have ownDis : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (M u) (M v) := by
    intro u hu v hv hn
    obtain ⟨i, _, ei⟩ := mem_image.mp hu
    obtain ⟨j, _, ej⟩ := mem_image.mp hv
    rw [← ei, ← ej]
    change Disjoint (J (idx (a i))) (J (idx (a j)))
    rw [idxEq i (a i) (haJ i), idxEq j (a j) (haJ j)]
    exact hdis i j (fun e => hn (ei.symm.trans ((congrArg a e).trans ej)))
  have hABT : Disjoint A (B ∪ T) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    rcases mem_union.mp hv' with hb | ht
    · exact Finset.disjoint_left.mp hab.1 hv hb
    · exact ((hcut v).1 ht).1 hv
  have hBT : Disjoint B T :=
    Finset.disjoint_left.mpr (fun {v} hv ht => ((hcut v).1 ht).2 hv)
  have hST : S ⊆ T := by
    intro v hv
    obtain ⟨i, _, e⟩ := mem_image.mp hv
    exact e ▸ haT i
  obtain ⟨b, hbproper, hbSame, hbDiff⟩ :=
    PaperFour.RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T S r M hcrit hABT hBT hAne hST ownT ownFix ownBags ownDis
  have same (i : Fin 5) (v : Fin G.n) (hv : v ∈ J i) (hvT : v ∈ T) :
      b v = b (a i) := by
    apply hbSame v hvT (a i) (haT i)
    change a (idx v) = a (idx (a i))
    rw [idxEq i v hv, idxEq i (a i) (haJ i)]
  have bagRep (i : Fin 5) : M (r (a i)) = J i := by
    have hi := idxEq i (a i) (haJ i)
    change J (idx (a (idx (a i)))) = J i
    rw [hi, hi]
  have diff (i j : Fin 5) (hn : i ≠ j) (htouch : touch (J i) (J j)) :
      b (a i) ≠ b (a j) := by
    apply hbDiff (a i) (haT i) (a j) (haT j)
    · change a (idx (a i)) ≠ a (idx (a j))
      rw [idxEq i (a i) (haJ i), idxEq j (a j) (haJ j)]
      exact fun e => hn (aInj e)
    · rw [bagRep i, bagRep j]
      exact htouch
  have byt : b y ≠ b t := diff 0 1 (by decide) hWKtouch
  have byp : b y ≠ b p := by
    obtain ⟨u, hu, v, hv, hadj⟩ := hyP
    have e : u = y := mem_singleton.mp hu
    exact diff 0 2 (by decide) ⟨u, e.symm ▸ hyW, v, (rP v (tP hv)).2 hv, hadj⟩
  have bxy : b x ≠ b y := by
    obtain ⟨u, hu, v, hv, hadj⟩ := hFX
    exact (diff 0 3 (by decide) ⟨u, hFW hu, v, hv, hadj⟩).symm
  have bzt : b z ≠ b t := (diff 1 4 (by decide) hKY).symm
  have bxt : b x ≠ b t := by
    obtain ⟨u, hu, v, hv, hadj⟩ := hXt
    have e : v = t := mem_singleton.mp hv
    exact diff 3 1 (by decide) ⟨u, hu, v, e.symm ▸ htK, hadj⟩
  have bzy : b z ≠ b y := by
    obtain ⟨u, hu, v, hv, hadj⟩ := hYy
    have e : v = y := mem_singleton.mp hv
    exact diff 4 0 (by decide) ⟨u, hu, v, e.symm ▸ hyW, hadj⟩
  let e (i : Fin 6) : Fin 6 :=
    if i = b y then 2 else if i = b t then (if b t = b p then 1 else 3)
    else if i = b p then 1 else if i = b x then 0 else 5
  let back (i : Fin 6) : Fin 6 :=
    if i = 2 then b y else if i = 3 then b t else if i = 1 then b p
    else if i = 0 then b x else b z
  have ey : e (b y) = 2 := by simp [e]
  have et : e (b t) = if b t = b p then 1 else 3 := by simp [e, byt.symm]
  have ep : e (b p) = 1 := by
    by_cases h : b t = b p
    · rw [← h, et, if_pos h]
    · simp [e, byp.symm, Ne.symm h]
  have ex : e (b x) = if b x = b p then 1 else 0 := by simp [e, bxy, bxt]
  have ez : e (b z) = if b z = b p then 1 else if b z = b x then 0 else 5 := by
    simp [e, bzy, bzt]
  have backY : back (e (b y)) = b y := by simp [ey, back]
  have backT : back (e (b t)) = b t := by
    by_cases h : b t = b p
    · rw [et, if_pos h]
      simpa [back] using h.symm
    · simp [et, h, back]
  have backP : back (e (b p)) = b p := by simp [ep, back]
  have backX : back (e (b x)) = b x := by
    by_cases h : b x = b p
    · rw [ex, if_pos h]
      simpa [back] using h.symm
    · simp [ex, h, back]
  have backZ : back (e (b z)) = b z := by
    rw [ez]
    by_cases h : b z = b p
    · rw [if_pos h]
      simpa [back] using h.symm
    · rw [if_neg h]
      by_cases h' : b z = b x
      · rw [if_pos h']
        simpa [back] using h'.symm
      · simp [h', back]
  let c := if b t = b p then f else g
  have hc : proper c := by
    by_cases h : b t = b p
    · simpa only [c, if_pos h] using hf
    · simpa only [c, if_neg h] using hg
  have cfix (v : Fin G.n) (hv : v ∈ D) (k : Fin 6) (h1 : k ≠ 1) (h3 : k ≠ 3) :
      c v = k ↔ g v = k := by
    by_cases h : b t = b p
    · simp only [c, if_pos h]
      rcases hrest v hv with he | he
      · rw [he]
      · have hk : Equiv.swap (1 : Fin 6) 3 k = k :=
          Equiv.swap_apply_of_ne_of_ne h1 h3
        constructor
        · intro he'
          exact (Equiv.swap (1 : Fin 6) 3).injective ((he.symm.trans he').trans hk.symm)
        · intro he'
          rw [he, he', hk]
    · simp only [c, if_neg h]
  have cU (v : Fin G.n) (hv : v ∈ U) : c v = 0 :=
    (cfix v (tD (tU hv)) 0 (by decide) (by decide)).2 (hgU v hv)
  have cy : c y = e (b y) := by
    rw [ey]
    exact (cfix y (tD hyT) 2 (by decide) (by decide)).2 hgy
  have ct : c t = e (b t) := by
    rw [et]
    by_cases h : b t = b p
    · simpa only [c, if_pos h] using hft
    · simpa only [c, if_neg h] using hgt
  have cP (v : Fin G.n) (hv : v ∈ P) : c v = 1 := by
    by_cases h : b t = b p
    · simpa only [c, if_pos h] using (hgP v hv).2
    · simpa only [c, if_neg h] using (hgP v hv).1
  have xpal : e (b x) = 0 ∨ e (b x) = 5 ∨ (e (b x) = 1 ∧ b x = b p) := by
    by_cases h : b x = b p
    · exact Or.inr (Or.inr ⟨ex.trans (if_pos h), h⟩)
    · exact Or.inl (ex.trans (if_neg h))
  have zpal : e (b z) = 0 ∨ e (b z) = 5 ∨ (e (b z) = 1 ∧ b z = b p) := by
    by_cases h : b z = b p
    · exact Or.inr (Or.inr ⟨ez.trans (if_pos h), h⟩)
    · by_cases h' : b z = b x
      · exact Or.inl ((ez.trans (if_neg h)).trans (if_pos h'))
      · exact Or.inr (Or.inl ((ez.trans (if_neg h)).trans (if_neg h')))
  let d (v : Fin G.n) : Fin 6 :=
    if v ∈ X then Equiv.swap 0 (e (b x)) (c v)
    else if v ∈ Y then Equiv.swap 0 (e (b z)) (c v) else c v
  have dX (v : Fin G.n) (hv : v ∈ X) : d v = Equiv.swap 0 (e (b x)) (c v) := by
    simp [d, hv]
  have dY (v : Fin G.n) (hv : v ∈ Y) : d v = Equiv.swap 0 (e (b z)) (c v) := by
    have hn : v ∉ X := fun hx' => Finset.disjoint_left.mp hXY hx' hv
    simp [d, hv, hn]
  have dOut (v : Fin G.n) (hvX : v ∉ X) (hvY : v ∉ Y) : d v = c v := by
    simp [d, hvX, hvY]
  have cross (i : Fin 5) (Hclose : ∀ u ∈ J i, ∀ v ∈ H, G.graph.Adj u v → v ∈ J i)
      (hneq : b (a i) ≠ b t) (hi : i ≠ 2)
      (pal : e (b (a i)) = 0 ∨ e (b (a i)) = 5 ∨
        (e (b (a i)) = 1 ∧ b (a i) = b p))
      (u : Fin G.n) (hu : u ∈ J i) (v : Fin G.n) (hv : v ∈ D)
      (hvo : v ∉ J i) (hadj : G.graph.Adj u v) :
      Equiv.swap 0 (e (b (a i))) (c u) ≠ c v := by
    have hRL : v ∈ R ∨ v ∈ L := by
      by_contra hn
      exact hvo (Hclose u hu v ((hmem v).2
        ⟨hv, fun hr => hn (Or.inl hr), fun hl => hn (Or.inr hl)⟩) hadj)
    have hg05 : g v ≠ 0 ∧ g v ≠ 5 := by
      rcases hRL with hr | hl
      · rcases hRg v hr with he | he <;> rw [he] <;> decide
      · rcases hLg v hl with he | he <;> rw [he] <;> decide
    have h0 : c v ≠ 0 := fun he => hg05.1 ((cfix v hv 0 (by decide) (by decide)).1 he)
    have hk : c v ≠ e (b (a i)) := by
      rcases pal with he | he | ⟨he, hep⟩
      · rwa [he]
      · rw [he]
        exact fun hc5 => hg05.2 ((cfix v hv 5 (by decide) (by decide)).1 hc5)
      · have htp : b t ≠ b p := fun hh => hneq (hep.trans hh.symm)
        have hnR : v ∉ R := fun hr =>
          diff i 2 hi ⟨u, hu, v, hr, hadj⟩ hep
        have hl := hRL.resolve_left hnR
        have hcv : c v = g v := by simp only [c, if_neg htp]
        rw [he, hcv]
        rcases hLg v hl with hh | hh <;> rw [hh] <;> decide
    have hfix : Equiv.swap 0 (e (b (a i))) (c v) = c v :=
      Equiv.swap_apply_of_ne_of_ne h0 hk
    intro he
    exact hc u (hJD i hu) v hv hadj
      ((Equiv.swap 0 (e (b (a i)))).injective (he.trans hfix.symm))
  have noXY (u : Fin G.n) (hu : u ∈ X) (v : Fin G.n) (hv : v ∈ Y) :
      ¬ G.graph.Adj u v :=
    fun hadj => Finset.disjoint_left.mp hXY (hXclosed u hu v (hYH hv) hadj) hv
  have hdproper : proper d := by
    have fromX (u : Fin G.n) (hu : u ∈ X) (v : Fin G.n) (hv : v ∈ D)
        (hadj : G.graph.Adj u v) : d u ≠ d v := by
      by_cases hvX : v ∈ X
      · rw [dX u hu, dX v hvX]
        exact fun he => hc u ((hmem u).1 (hXH hu)).1 v hv hadj
          ((Equiv.swap 0 (e (b x))).injective he)
      · have hvY : v ∉ Y := fun hm => noXY u hu v hm hadj
        rw [dX u hu, dOut v hvX hvY]
        exact cross 3 hXclosed bxt (by decide) xpal u hu v hv hvX hadj
    have fromY (u : Fin G.n) (hu : u ∈ Y) (v : Fin G.n) (hv : v ∈ D)
        (hadj : G.graph.Adj u v) : d u ≠ d v := by
      by_cases hvY : v ∈ Y
      · rw [dY u hu, dY v hvY]
        exact fun he => hc u ((hmem u).1 (hYH hu)).1 v hv hadj
          ((Equiv.swap 0 (e (b z))).injective he)
      · have hvX : v ∉ X := fun hm => noXY v hm u hu hadj.symm
        rw [dY u hu, dOut v hvX hvY]
        exact cross 4 hYclosed bzt (by decide) zpal u hu v hv hvY hadj
    intro u hu v hv hadj
    by_cases huX : u ∈ X
    · exact fromX u huX v hv hadj
    by_cases huY : u ∈ Y
    · exact fromY u huY v hv hadj
    by_cases hvX : v ∈ X
    · exact (fromX v hvX u hu hadj.symm).symm
    by_cases hvY : v ∈ Y
    · exact (fromY v hvY u hu hadj.symm).symm
    rw [dOut u huX huY, dOut v hvX hvY]
    exact hc u hu v hv hadj
  have dOn (v : Fin G.n) (hv : v ∈ T) : d v = e (b v) := by
    rcases tc v hv with hu | hp' | hy | ht
    · rcases mem_union.mp (hUXY hu) with hvX | hvY
      · rw [dX v hvX, cU v hu, same 3 v hvX hv]
        exact Equiv.swap_apply_left _ _
      · rw [dY v hvY, cU v hu, same 4 v hvY hv]
        exact Equiv.swap_apply_left _ _
    · have hr := (rP v hv).2 hp'
      rw [dOut v (fun hx' => ((hmem v).1 (hXH hx')).2.1 hr)
        (fun hy' => ((hmem v).1 (hYH hy')).2.1 hr), cP v hp', same 2 v hr hv]
      exact ep.symm
    · rw [hy, dOut y ((nmem y).1 hyN).2.2.1 ((nmem y).1 hyN).2.2.2]
      exact cy
    · rw [ht, dOut t ((nmem t).1 htN).2.2.1 ((nmem t).1 htN).2.2.2]
      exact ct
  have backOn (v : Fin G.n) (hv : v ∈ T) : back (e (b v)) = b v := by
    obtain ⟨i, hi⟩ := cover v hv
    rw [same i v hi hv]
    fin_cases i
    · exact backY
    · exact backT
    · exact backP
    · exact backX
    · exact backZ
  have toD (v : Fin G.n) (hv : v ∉ B) : v ∈ D := by
    by_cases ha : v ∈ A
    · exact mem_union_left _ ha
    · exact tD ((hcut v).2 ⟨ha, hv⟩)
  have toBT (v : Fin G.n) (hv : v ∉ A) : v ∈ B ∪ T := by
    by_cases hb : v ∈ B
    · exact mem_union_left _ hb
    · exact mem_union_right _ ((hcut v).2 ⟨hv, hb⟩)
  have hcolor : G.graph.Colorable 6 := by
    apply PaperFour.Glue.partition_glue G 6 A B d b hab
    · exact fun u hu v hv hadj => hdproper u (toD u hu) v (toD v hv) hadj
    · exact fun u hu v hv hadj => hbproper u (toBT u hu) v (toBT v hv) hadj
    · intro u hua hub v hva hvb
      have hu := (hcut u).2 ⟨hua, hub⟩
      have hv := (hcut v).2 ⟨hva, hvb⟩
      rw [dOn u hu, dOn v hv]
      constructor
      · intro he
        simpa only [backOn u hu, backOn v hv] using congrArg back he
      · exact congrArg e
  first
  | exact hcrit.1 hcolor
  | exact hcrit.not_colorable hcolor
  | unfold SevenColour.CriticalAt at hcrit
    aesop

end PaperFour.ReversibleCrossedRoutePaletteConflict

#print axioms PaperFour.ReversibleCrossedRoutePaletteConflict.reversible_crossed_route_palette_conflict
