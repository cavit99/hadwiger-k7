import PaperFour.JointExceptions
import PaperFour.DiskLink
import PaperFour.CriticalSixTriangleRemainderBlocksOppositeLinks

namespace PaperFour.CriticalSixCliqueDiskConfigurationsFromOwnedExceptions
open C21 C21.Graph Finset
open scoped Classical
private theorem align_disk_colours {V : Type*} (S : Finset V) (f g : V → Fin 6)
    (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ g x = g y) :
    ∃ p : Equiv.Perm (Fin 6), ∀ x ∈ S, p (f x) = g x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨Equiv.refl _, by simp⟩
  | @insert a S ha ih =>
      obtain ⟨p, hp⟩ := ih (fun x hx y hy =>
        h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      refine ⟨p.trans (Equiv.swap (p (f a)) (g a)), ?_⟩
      intro x hx
      change Equiv.swap (p (f a)) (g a) (p (f x)) = g x
      rcases Finset.mem_insert.mp hx with hxa | hxS
      · subst x
        exact Equiv.swap_apply_left _ _
      · have hxa' := h x (Finset.mem_insert_of_mem hxS) a (Finset.mem_insert_self a S)
        by_cases he : p (f a) = g a
        · rw [hp x hxS, he]
          simp
        · rw [hp x hxS]
          apply Equiv.swap_apply_of_ne_of_ne
          · intro eq
            have hf : f x = f a := p.injective ((hp x hxS).trans eq)
            exact he (eq.symm.trans (hxa'.mp hf))
          · intro eq
            have hf := hxa'.mpr eq
            exact he (by rw [← hf, hp x hxS, eq])

theorem critical_six_clique_disk_configurations_from_owned_exceptions : ∀ (G : Graph) (T A B W : Finset (Fin G.n)) (a b c : Fin G.n), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → W.card = 4 → (∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.graph.Adj x y) → [a,b,c].Nodup → Disjoint W ({a,b,c} : Finset (Fin G.n)) → T = W ∪ {a,b,c} → ¬ G.graph.Adj a b → (∀ x ∈ W, ¬ G.graph.Adj c x) → let linked := fun (U : Finset (Fin G.n)) (d : Fin G.n) => ∃ X Y : Finset (Fin G.n), X ⊆ U ∪ T ∧ Y ⊆ U ∪ T ∧ Disjoint X Y ∧ X ∩ T = {a,b} ∧ Y ∩ T = {c,d} ∧ (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y); let F := fun U : Finset (Fin G.n) => W.filter (fun d => ¬ linked U d); (∀ U ∈ [A,B], (F U).card ≤ 2) → (∀ U ∈ [A,B], (F U).card = 2 → ∃ J ⊆ U, 3 ≤ J.card ∧ ∀ z ∈ J, G.deg z = 7 ∧ ∃ K : Finset (Fin G.n), K.card = 5 ∧ z ∈ K ∧ (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.graph.Adj x y) ∧ (∀ v ∈ K, v ∉ W → G.deg v = 7 → v = z)) → ((univ : Finset (Finset (Fin G.n))).filter (fun K => K.card = 5 ∧ (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.graph.Adj x y))).card ≤ 4 → False := by
  classical
  intro G T A B W a b c hcrit hsep hT hα hW hcl hnod hdW hTW hab hcW
  intro linked F hcap howned hbudget
  have hAT : Disjoint A T :=
    Finset.disjoint_left.mpr (fun x hx ht => ((hT x).mp ht).1 hx)
  have hBT : Disjoint B T :=
    Finset.disjoint_left.mpr (fun x hx ht => ((hT x).mp ht).2 hx)
  have hWT : W ⊆ T := by
    intro x hx
    rw [hTW]
    exact Finset.mem_union.mpr (Or.inl hx)
  by_cases hcommon : ∃ d ∈ W, linked A d ∧ linked B d
  · obtain ⟨d, hd, hlinkA, hlinkB⟩ := hcommon
    have hab' : a ≠ b :=
      fun e => (List.nodup_cons.mp hnod).1 (by simp [e])
    have hac' : a ≠ c :=
      fun e => (List.nodup_cons.mp hnod).1 (by simp [e])
    have hbc' : b ≠ c :=
      fun e => (List.nodup_cons.mp (List.nodup_cons.mp hnod).2).1 (by simp [e])
    have haT : a ∈ T := by simp [hTW]
    have hbT : b ∈ T := by simp [hTW]
    have hcT : c ∈ T := by simp [hTW]
    let R := W.erase d
    have hRT : R ⊆ T := fun _ hx => hWT (Finset.mem_erase.mp hx).2
    have htouch (z : Fin G.n) (hz : z ∈ T) (hza : z ≠ a) (hzb : z ≠ b) :
        G.graph.Adj a z ∨ G.graph.Adj b z := by
      by_contra! hn
      have hs : ({a,b,z} : Finset (Fin G.n)) ⊆ T := by
        intro u hu
        rcases (show u = a ∨ u = b ∨ u = z by simpa using hu) with e | e | e
        · exact e.symm ▸ haT
        · exact e.symm ▸ hbT
        · exact e.symm ▸ hz
      have hi : G.graph.IsIndepSet (↑({a,b,z} : Finset (Fin G.n)) : Set (Fin G.n)) := by
        intro x hx y hy hxy
        change x ∈ ({a,b,z} : Finset (Fin G.n)) at hx
        change y ∈ ({a,b,z} : Finset (Fin G.n)) at hy
        have hx' : x = a ∨ x = b ∨ x = z := by simpa using hx
        have hy' : y = a ∨ y = b ∨ y = z := by simpa using hy
        rcases hx' with ex | ex | ex <;>
          rcases hy' with ey | ey | ey <;>
          rw [ex, ey] at hxy ⊢ <;>
          first
          | exact (hxy rfl).elim
          | exact hab
          | exact hn.1
          | exact hn.2
          | exact fun e => hab e.symm
          | exact fun e => hn.1 e.symm
          | exact fun e => hn.2 e.symm
      have hcard := hα _ hs hi
      simp [hab', hza.symm, hzb.symm] at hcard
    have hpair (x y : Fin G.n) (hxy : ¬ G.graph.Adj x y) :
        G.graph.IsIndepSet (↑({x,y} : Finset (Fin G.n)) : Set (Fin G.n)) := by
      intro u hu v hv huv
      change u ∈ ({x,y} : Finset (Fin G.n)) at hu
      change v ∈ ({x,y} : Finset (Fin G.n)) at hv
      have hu' : u = x ∨ u = y := by simpa using hu
      have hv' : v = x ∨ v = y := by simpa using hv
      rcases hu' with eu | eu <;>
        rcases hv' with ev | ev <;>
        rw [eu, ev] at huv ⊢ <;>
        first
        | exact (huv rfl).elim
        | exact hxy
        | exact fun e => hxy e.symm
    have hcolours (U V : Finset (Fin G.n)) (hUV : Disjoint U (V ∪ T))
        (hl : linked U d) :
        ∃ f : Fin G.n → Fin 6,
          (∀ x ∈ V ∪ T, ∀ y ∈ V ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
          f a = f b ∧ f c = f d ∧ (∀ z ∈ insert c R, f a ≠ f z) := by
      obtain ⟨X, Y, hX, hY, hXY, hXT, hYT, hconnX, hconnY⟩ := hl
      have haX : a ∈ X ∩ T := by rw [hXT]; simp
      have hbX : b ∈ X ∩ T := by rw [hXT]; simp
      have hcY : c ∈ Y ∩ T := by rw [hYT]; simp
      have hdY : d ∈ Y ∩ T := by rw [hYT]; simp
      have hsizeX : 2 ≤ X.card := by
        have hh : X ∩ T ⊆ X := fun _ hx => (Finset.mem_inter.mp hx).1
        have hh' := Finset.card_le_card hh
        simpa [hXT, hab'] using hh'
      have hblocks : ∀ L ∈ [X,Y],
          (∀ x ∈ L, ∀ y ∈ L, Within G.graph (fun z => z ∈ L) x y) ∧
            G.graph.IsIndepSet (↑(L ∩ T) : Set (Fin G.n)) := by
        intro L hL
        have hh : L = X ∨ L = Y := by simpa using hL
        rcases hh with h | h
        · subst L
          exact ⟨hconnX, by rw [hXT]; exact hpair a b hab⟩
        · subst L
          exact ⟨hconnY, by rw [hYT]; exact hpair c d (hcW d hd)⟩
      obtain ⟨f, hf, hblocks'⟩ :=
        PaperFour.TwoBlockRetainedColour.two_block_retained_colour G T U V X Y
          hcrit hUV hX hY hXY hsizeX ⟨c, (Finset.mem_inter.mp hcY).1⟩ hblocks
      have hfX := hblocks' X (by simp) a haX
      have hfY := hblocks' Y (by simp) c hcY
      refine ⟨f, hf, hfX.1 b hbX, hfY.1 d hdY, ?_⟩
      intro z hz
      have hzdata : z ∈ T ∧ z ≠ a ∧ z ≠ b := by
        rcases Finset.mem_insert.mp hz with h | h
        · subst z
          exact ⟨hcT, hac'.symm, hbc'.symm⟩
        · have hzW : z ∈ W := (Finset.mem_erase.mp h).2
          exact ⟨hRT h,
            fun e => Finset.disjoint_left.mp hdW hzW (by simp [e]),
            fun e => Finset.disjoint_left.mp hdW hzW (by simp [e])⟩
      rcases hzdata with ⟨hzT, hza, hzb⟩
      have hzX : z ∉ X := by
        intro hzX
        have hz' : z ∈ ({a,b} : Finset (Fin G.n)) :=
          hXT ▸ Finset.mem_inter.mpr ⟨hzX, hzT⟩
        simp [hza, hzb] at hz'
      apply hfX.2 z (Finset.mem_union.mpr (Or.inr hzT)) hzX
      rcases htouch z hzT hza hzb with e | e
      · exact ⟨a, (Finset.mem_inter.mp haX).1, e⟩
      · exact ⟨b, (Finset.mem_inter.mp hbX).1, e⟩
    obtain ⟨f, hf, hfab, hfcd, hfa⟩ :=
      hcolours A B (Finset.disjoint_union_right.mpr ⟨hsep.1, hAT⟩) hlinkA
    obtain ⟨g, hg, hgab, hgcd, hga⟩ :=
      hcolours B A (Finset.disjoint_union_right.mpr ⟨hsep.1.symm, hBT⟩) hlinkB
    let S := insert a (insert c R)
    have hinj (V : Finset (Fin G.n)) (k : Fin G.n → Fin 6)
        (hk : ∀ x ∈ V ∪ T, ∀ y ∈ V ∪ T, G.graph.Adj x y → k x ≠ k y)
        (hkcd : k c = k d) (hka : ∀ z ∈ insert c R, k a ≠ k z) :
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → k x ≠ k y := by
      have hkR (z : Fin G.n) (hz : z ∈ R) : k c ≠ k z := by
        rw [hkcd]
        exact hk d (Finset.mem_union.mpr (Or.inr (hWT hd))) z
          (Finset.mem_union.mpr (Or.inr (hRT hz)))
          (hcl d hd z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1.symm)
      intro x hx y hy hxy
      change x ∈ insert a (insert c R) at hx
      change y ∈ insert a (insert c R) at hy
      rcases Finset.mem_insert.mp hx with ex | hx'
      · subst x
        rcases Finset.mem_insert.mp hy with ey | hy'
        · exact (hxy ey.symm).elim
        · exact hka y hy'
      · rcases Finset.mem_insert.mp hy with ey | hy'
        · subst y
          exact (hka x hx').symm
        · rcases Finset.mem_insert.mp hx' with ex | hxR
          · subst x
            rcases Finset.mem_insert.mp hy' with ey | hyR
            · exact (hxy ey.symm).elim
            · exact hkR y hyR
          · rcases Finset.mem_insert.mp hy' with ey | hyR
            · subst y
              exact (hkR x hxR).symm
            · exact hk x (Finset.mem_union.mpr (Or.inr (hRT hxR))) y
                (Finset.mem_union.mpr (Or.inr (hRT hyR)))
                (hcl x (Finset.mem_erase.mp hxR).2 y (Finset.mem_erase.mp hyR).2 hxy)
    obtain ⟨p, hp⟩ := align_disk_colours S f g (by
      intro x hx y hy
      by_cases hxy : x = y
      · subst y
        simp
      · exact ⟨fun e => (hinj B f hf hfcd hfa x hx y hy hxy e).elim,
          fun e => (hinj A g hg hgcd hga x hx y hy hxy e).elim⟩)
    have hpT : ∀ x ∈ T, p (f x) = g x := by
      intro x hx
      rw [hTW] at hx
      rcases Finset.mem_union.mp hx with hx | hx
      · by_cases e : x = d
        · rw [e, ← hfcd, ← hgcd]
          exact hp c (by simp [S])
        · exact hp x (by
            have hxR : x ∈ R := Finset.mem_erase.mpr ⟨e, hx⟩
            simp [S, hxR])
      · rcases (show x = a ∨ x = b ∨ x = c by simpa using hx) with e | e | e
        · rw [e]
          exact hp a (by simp [S])
        · rw [e, ← hfab, ← hgab]
          exact hp a (by simp [S])
        · rw [e]
          exact hp c (by simp [S])
    let k : Fin G.n → Fin 6 := fun x => if x ∈ B then p (f x) else g x
    have hkA (x : Fin G.n) (hx : x ∈ A ∪ T) : k x = g x := by
      have hn : x ∉ B := by
        intro hb
        rcases Finset.mem_union.mp hx with ha | ht
        · exact Finset.disjoint_left.mp hsep.1 ha hb
        · exact Finset.disjoint_left.mp hBT hb ht
      simp [k, hn]
    have hkB (x : Fin G.n) (hx : x ∈ B ∪ T) : k x = p (f x) := by
      by_cases hb : x ∈ B
      · simp [k, hb]
      · have ht := (Finset.mem_union.mp hx).resolve_left hb
        simpa [k, hb] using (hpT x ht).symm
    have hleft (x : Fin G.n) (hx : x ∉ B) : x ∈ A ∪ T := by
      by_cases ha : x ∈ A
      · exact Finset.mem_union.mpr (Or.inl ha)
      · exact Finset.mem_union.mpr (Or.inr ((hT x).mpr ⟨ha, hx⟩))
    have hright (x : Fin G.n) (hx : x ∉ A) : x ∈ B ∪ T := by
      by_cases hb : x ∈ B
      · exact Finset.mem_union.mpr (Or.inl hb)
      · exact Finset.mem_union.mpr (Or.inr ((hT x).mpr ⟨hx, hb⟩))
    have hk : ∀ x y, G.graph.Adj x y → k x ≠ k y := by
      intro x y e
      by_cases hx : x ∈ A
      · have hx' := hleft x (fun hb => Finset.disjoint_left.mp hsep.1 hx hb)
        have hy' := hleft y (fun hb => hsep.2 x hx y hb e)
        rw [hkA x hx', hkA y hy']
        exact hg x hx' y hy' e
      · by_cases hy : y ∈ A
        · have hx' := hleft x (fun hb => hsep.2 y hy x hb e.symm)
          have hy' := hleft y (fun hb => Finset.disjoint_left.mp hsep.1 hy hb)
          rw [hkA x hx', hkA y hy']
          exact hg x hx' y hy' e
        · have hx' := hright x hx
          have hy' := hright y hy
          rw [hkB x hx', hkB y hy']
          exact fun eq => hf x hx' y hy' e (p.injective eq)
    have hcolourable : G.graph.Colorable 6 := by
      refine ⟨⟨k, ?_⟩⟩
      intro x y e
      exact hk x y e
    have hcritical :=
      (C21.Graph.critical_iff_paper2 G).mp ((SevenColour.six_critical G).mp hcrit)
    first
    | exact hcritical.1 hcolourable
    | exact hcritical.1 ⟨k, by intros; apply hk; assumption⟩
    | exact hcritical.1 ⟨⟨k, by intros; apply hk; assumption⟩⟩
    | exact hcrit.1 hcolourable
    | exact?
  · have hcover : F A ∪ F B = W := by
      ext d
      constructor
      · intro hm
        rcases Finset.mem_union.mp hm with hm | hm
        · exact (Finset.mem_filter.mp hm).1
        · exact (Finset.mem_filter.mp hm).1
      · intro hd
        by_cases hA : linked A d
        · have hB : ¬ linked B d := fun hB => hcommon ⟨d, hd, hA, hB⟩
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hd, hB⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hd, hA⟩))
    have hsum : 4 ≤ (F A).card + (F B).card := by
      simpa only [hcover, hW] using Finset.card_union_le (F A) (F B)
    have hA := hcap A (by simp)
    have hB := hcap B (by simp)
    have heA : (F A).card = 2 := by omega
    have heB : (F B).card = 2 := by omega
    obtain ⟨J, hJA, hJcard, hJ⟩ := howned A (by simp) heA
    obtain ⟨H, hHB, hHcard, hH⟩ := howned B (by simp) heB
    have hWJ : Disjoint W J :=
      Finset.disjoint_left.mpr (fun x hx hj =>
        Finset.disjoint_left.mp hAT (hJA hj) (hWT hx))
    have hWH : Disjoint W H :=
      Finset.disjoint_left.mpr (fun x hx hh =>
        Finset.disjoint_left.mp hBT (hHB hh) (hWT hx))
    have hJH : Disjoint J H :=
      Finset.disjoint_left.mpr (fun x hj hh =>
        Finset.disjoint_left.mp hsep.1 (hJA hj) (hHB hh))
    exact PaperFour.JointExceptions.joint_exceptions G W J H
      hWJ hWH hJH hJ hH hbudget hJcard hHcard

end PaperFour.CriticalSixCliqueDiskConfigurationsFromOwnedExceptions

#print axioms PaperFour.CriticalSixCliqueDiskConfigurationsFromOwnedExceptions.critical_six_clique_disk_configurations_from_owned_exceptions
