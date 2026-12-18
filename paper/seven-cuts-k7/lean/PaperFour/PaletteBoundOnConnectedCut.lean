import PaperFour.PaletteSetup
import PaperFour.PaletteFixedReversal
import PaperFour.PaletteSpareSeparationWitness
import PaperFour.PaletteSimultaneousFromFrame

namespace PaperFour.PaletteBoundOnConnectedCut
open C21 C21.Graph Finset
open scoped Classical
private theorem palette_frame_masks
    (G : Graph) (q : ℕ) (A B T U : Finset (Fin G.n))
    (x y z : Fin G.n) (a b s : Fin q) (f : Fin G.n → Fin q) :
    let good := fun (D : Finset (Fin G.n)) (d : Fin G.n → Fin q) =>
      ∀ u ∉ D, ∀ v ∉ D, G.graph.Adj u v → d u ≠ d v
    let exactU := fun (d : Fin G.n → Fin q) (i : Fin q) =>
      ∀ v ∈ T, d v = i ↔ v ∈ U
    let W : Finset (Fin G.n) := {x, y, z}
    let reversal := ∃ J : Finset (Fin G.n), z ∈ J ∧ x ∉ J ∧ y ∉ J ∧
      (∀ v ∈ J, v ∉ B ∧ (f v = a ∨ f v = b)) ∧
      ∀ v ∈ J, ∀ w ∉ B, G.graph.Adj v w → f w = a ∨ f w = b → w ∈ J
    6 ≤ q → SevenColour.CriticalAt q G → A.Nonempty → B.Nonempty →
    G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) →
    T = U ∪ W → Disjoint U W → [x, y, z].Nodup → [a, b, s].Nodup →
    U.card + 2 ≤ q → good B f → exactU f s →
    f x = a → f y = a → f z = b →
    (∀ (d : Fin G.n → Fin q) (i : Fin q), good B d → exactU d i →
      ¬ Set.InjOn d (↑W : Set (Fin G.n))) →
    ((∃ d i, good B d ∧ exactU d i ∧ ∀ u ∈ W, ∀ v ∈ W, d u = d v) →
      reversal) →
    ∃ D : Fin q → Finset (Fin G.n), U.card + 2 = q ∧
      (∀ h ∉ ({a, b, s} : Finset (Fin q)),
        (∀ v ∈ D h, f v = a ∨ f v = b ∨ f v = h) ∧
        (∀ u ∈ U, ∀ v ∈ U, u ≠ v →
          ¬ Within G.graph (fun w => w ∉ B ∧ w ∉ D h) u v)) ∧
      ∃ g : Fin G.n → Fin q, good A g ∧ Set.InjOn g (↑U : Set (Fin G.n)) ∧
        (∀ u ∈ U, ∀ v ∈ W, g u ≠ g v) ∧ g x = g y ∧
        (g x = g z → reversal) := by
  classical
  intro good exactU W reversal hq hcrit hA hB hsep hT hTU hdis hxyz habs
    hbound hf hex hx hy hz hforce hrev
  let C (h : Fin q) : Finset (Fin G.n) :=
    Finset.univ.filter (fun v =>
      Within G.graph (fun w => w ∉ B ∧ (f w = a ∨ f w = h)) x v)
  let R (h : Fin q) : Finset (Fin G.n) :=
    Finset.univ.filter (fun v =>
      Within G.graph (fun w => w ∉ B ∧ w ∉ C h ∧ (f w = b ∨ f w = h)) z v)
  have hU (u : Fin G.n) (hu : u ∈ U) : f u = s :=
    (hex u (hTU.symm ▸ Finset.mem_union.mpr (Or.inl hu))).mpr hu
  have hw (h : Fin q) (hh : h ∉ ({a, b, s} : Finset (Fin q))) := by
    have hah : a ≠ h := fun e => hh (by simp [e])
    have hbh : b ≠ h := fun e => hh (by simp [e])
    have hsh : s ≠ h := fun e => hh (by simp [e])
    have hn : [a, b, s, h].Nodup := by
      simpa [List.nodup_cons, hah, hbh, hsh] using habs
    exact PaperFour.PaletteSpareSeparationWitness.palette_spare_separation_witness
      G q A B T U (C h) (R h) x y z a b s h f hq hcrit hA hB hsep
      hT hTU hdis hxyz hn hbound hf hU hx hy hz
      (fun v => by simp [C]) (fun v => by simp [R]) hforce
  have hab : a ≠ b := by
    intro he
    have hn := habs
    rw [he] at hn
    simp [List.nodup_cons] at hn
  have has : a ≠ s := by
    intro he
    have hn := habs
    rw [he] at hn
    simp [List.nodup_cons] at hn
  have hbs : b ≠ s := by
    intro he
    have hn := habs
    rw [he] at hn
    simp [List.nodup_cons] at hn
  have hthree : ({a, b, s} : Finset (Fin q)).card = 3 := by
    have ha : a ∉ ({b, s} : Finset (Fin q)) := by simp [hab, has]
    have hb : b ∉ ({s} : Finset (Fin q)) := by simp [hbs]
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb]
    simp
  have hspare : ∃ h : Fin q, h ∉ ({a, b, s} : Finset (Fin q)) := by
    by_contra hn
    have hs : (Finset.univ : Finset (Fin q)) ⊆ {a, b, s} := by
      intro h _
      by_contra hm
      exact hn ⟨h, hm⟩
    have hc := Finset.card_le_card hs
    simp only [Finset.card_univ, Fintype.card_fin, hthree] at hc
    omega
  obtain ⟨h, hh⟩ := hspare
  obtain ⟨hcard, _, _, g, hg, hginj, hgavoid, hgxy, hgmono⟩ := hw h hh
  refine ⟨fun i => C i ∪ R i, hcard, ?_, g, hg, hginj, hgavoid, hgxy, ?_⟩
  · intro i hi
    exact ⟨(hw i hi).2.1, (hw i hi).2.2.1⟩
  · intro he
    obtain ⟨d, hd, hdU, hdxy, hdxz⟩ := hgmono he
    have hall (v : Fin G.n) (hv : v ∈ W) : d v = d x := by
      change v ∈ ({x, y, z} : Finset (Fin G.n)) at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv | hv
      · rw [hv]
      · rw [hv]
        exact hdxy.symm
      · rw [hv]
        exact hdxz.symm
    exact hrev ⟨d, s, hd, hdU, fun u hu v hv => (hall u hu).trans (hall v hv).symm⟩
private theorem palette_bound_on_connected_cut_of_frame
    (G : Graph) (q : ℕ) (T I : Finset (Fin G.n)) :
    let good := fun (D : Finset (Fin G.n)) (d : Fin G.n → Fin q) =>
      ∀ u ∉ D, ∀ v ∉ D, G.graph.Adj u v → d u ≠ d v
    6 ≤ q → SevenColour.CriticalAt q G → KConnected 7 G →
    PaperFour.Cut G T → T.card ≤ q + 1 → I ⊆ T →
    G.graph.IsIndepSet (↑I : Set (Fin G.n)) →
    (∀ (S U W A B : Finset (Fin G.n)) (x y z : Fin G.n) (a b s : Fin q)
        (f g : Fin G.n → Fin q) (D : Fin q → Finset (Fin G.n)),
      S ⊆ T → PaperFour.Cut G S → (∀ S' ⊂ S, ¬ PaperFour.Cut G S') →
      U ∪ W = S → Disjoint U W → W.card = 3 → 4 ≤ U.card →
      U.card + 2 = q → (∀ u ∈ U, ∀ v ∈ U, ¬ G.graph.Adj u v) →
      A.Nonempty → B.Nonempty → G.Separated A B →
      (∀ v, v ∈ S ↔ v ∉ A ∧ v ∉ B) →
      [x, y, z].Nodup → W = {x, y, z} → [a, b, s].Nodup →
      good B f → (∀ v ∈ S, f v = s ↔ v ∈ U) →
      f x = a → f y = a → f z = b →
      (∀ (d : Fin G.n → Fin q) (i : Fin q), good B d →
        (∀ v ∈ S, d v = i ↔ v ∈ U) → ¬ Set.InjOn d (↑W : Set (Fin G.n))) →
      (∀ h ∉ ({a, b, s} : Finset (Fin q)),
        (∀ v ∈ D h, f v = a ∨ f v = b ∨ f v = h) ∧
        (∀ u ∈ U, ∀ v ∈ U, u ≠ v →
          ¬ Within G.graph (fun w => w ∉ B ∧ w ∉ D h) u v)) →
      good A g → Set.InjOn g (↑U : Set (Fin G.n)) →
      (∀ u ∈ U, ∀ v ∈ W, g u ≠ g v) → g x = g y →
      (g x = g z → ∃ J : Finset (Fin G.n), z ∈ J ∧ x ∉ J ∧ y ∉ J ∧
        (∀ v ∈ J, v ∉ B ∧ (f v = a ∨ f v = b)) ∧
        ∀ v ∈ J, ∀ w ∉ B, G.graph.Adj v w →
          f w = a ∨ f w = b → w ∈ J) →
      False) →
    I.card + 4 ≤ T.card := by
  classical
  intro good hq hcrit hconn hcut hsize hIT hI hframe
  by_contra hn
  have hlt : T.card < I.card + 4 := by omega
  have hI' : ∀ u ∈ I, ∀ v ∈ I, ¬ G.graph.Adj u v := by
    intro u hu v hv e
    have huv : u ≠ v := by
      intro he
      simp [he] at e
    exact hI hu hv huv e
  obtain ⟨S, hST, hcutS, hmin, U, W, hUW, hdis, hWcard, hUcard, hbound,
    hUind, A, B, hA, hB, hsep, hS, hexists, hrepeat⟩ :=
    PaperFour.PaletteSetup.palette_setup G q T I hcrit hconn hcut hsize hIT hI' hlt
  have hforce (d : Fin G.n → Fin q) (i : Fin q) (hd : good B d)
      (hex : ∀ v ∈ S, d v = i ↔ v ∈ U) :
      ¬ Set.InjOn d (↑W : Set (Fin G.n)) := by
    intro hinj
    obtain ⟨u, hu, v, hv, huv, he⟩ := hrepeat d i hd hex
    exact huv (hinj hu hv he)
  obtain ⟨x, y, z, a, b, s, f, hxyz, hW, habs, hf, hex, hx, hy, hz, hrev⟩ :=
    PaperFour.PaletteFixedReversal.palette_fixed_reversal
      G q A B S U W hq hcrit hA hB hsep hS hUW hdis hWcard hbound hexists hforce
  obtain ⟨D, hcard, hD, g, hg, hginj, hgavoid, hgxy, hgrev⟩ :=
    palette_frame_masks G q A B S U x y z a b s f hq hcrit hA hB hsep hS
      (by simpa only [hW] using hUW.symm) (by simpa only [hW] using hdis)
      hxyz habs hbound hf hex hx hy hz
      (by simpa only [hW] using hforce) (by simpa only [hW] using hrev)
  exact hframe S U W A B x y z a b s f g D hST hcutS hmin hUW hdis hWcard
    hUcard hcard hUind hA hB hsep hS hxyz hW habs hf hex hx hy hz hforce hD
    hg hginj (by simpa only [hW] using hgavoid) hgxy hgrev
theorem palette_bound_on_connected_cut : ∀ (G : Graph) (q : ℕ) (T U : Finset (Fin G.n)), 6 ≤ q → SevenColour.CriticalAt q G → KConnected 7 G → PaperFour.Cut G T → T.card ≤ q + 1 → U ⊆ T → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → U.card + 4 ≤ T.card := by
  classical
  intro G q T I hq hcrit hconn hcut hsize hIT hI
  refine palette_bound_on_connected_cut_of_frame
    G q T I hq hcrit hconn hcut hsize hIT hI ?_
  intro S U W A B x y z a b s f g D hST hcutS hmin hUW hdis hWcard
    hUcard hcard hUind hA hB hsep hS hxyz hW habs hf hex hx hy hz hforce
    hD hg hginj hgavoid hgxy hgrev
  have hpairs : a ≠ b ∧ a ≠ s ∧ b ≠ s := by
    simpa [List.nodup_cons, not_or, and_assoc] using habs
  obtain ⟨hab, has, hbs⟩ := hpairs
  have hthree : ({a, b, s} : Finset (Fin q)).card = 3 := by
    have ha : a ∉ ({b, s} : Finset (Fin q)) := by simp [hab, has]
    have hb : b ∉ ({s} : Finset (Fin q)) := by simp [hbs]
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb]
    simp
  let P := (Finset.univ : Finset (Fin q)) \ {a, b, s}
  have hP : P.card = q - 3 := by
    have hsub : ({a, b, s} : Finset (Fin q)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hdiff : P.card =
        (Finset.univ : Finset (Fin q)).card - ({a, b, s} : Finset (Fin q)).card := by
      change ((Finset.univ : Finset (Fin q)) \ {a, b, s}).card = _
      first
      | exact Finset.card_sdiff hsub
      | exact?
    simpa only [Finset.card_univ, Fintype.card_fin, hthree] using hdiff
  have hUP : U.card = P.card + 1 := by omega
  have hPmin : 3 ≤ P.card := by omega
  have hpart (v : Fin G.n) :
      v ∈ U ∪ ({x, y, z} : Finset (Fin G.n)) ↔ v ∉ A ∧ v ∉ B := by
    rw [← hW, hUW]
    exact hS v
  have hfU (u : Fin G.n) (hu : u ∈ U) : f u = s := by
    have huS : u ∈ S := by
      rw [← hUW]
      exact Finset.mem_union.mpr (Or.inl hu)
    exact (hex u huS).mpr hu
  exact PaperFour.PaletteSimultaneousFromFrame.palette_simultaneous_from_frame
    G q A B U x y z a b s f g D hcrit hsep hpart habs hUP hPmin hf hg hfU hx hy hz
    (fun h hh => (hD h (Finset.mem_sdiff.mp hh).2).1)
    (fun h hh => (hD h (Finset.mem_sdiff.mp hh).2).2)
    hginj (by simpa only [hW] using hgavoid) hgxy hgrev

end PaperFour.PaletteBoundOnConnectedCut

#print axioms PaperFour.PaletteBoundOnConnectedCut.palette_bound_on_connected_cut
