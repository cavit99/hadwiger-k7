import PaperFour.TwoVertexCutSaturation
import PaperFour.DenseCutSixVertexFourMinor
import PaperFour.CutEquiv
import PaperFour.JoinSeven
import PaperFour.TwoBlockRetainedColour
import PaperFour.NoSeven

namespace PaperFour.ExcludeTwoVertexCutComponent
open C21 C21.Graph Finset
open scoped Classical
private theorem colourable_of_stable_triple_and_pair
    (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n)
    (hcrit : SevenColour.CriticalAt 6 G) (hconn : KConnected 7 G)
    (hT : T.card = 7) (hcut : PaperFour.Cut G T)
    (huv : u ≠ v) (huT : u ∉ T) (hvT : v ∉ T)
    (hcomp : ∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v)
    (I : Finset (Fin G.n)) (hIT : I ⊆ T) (hI : I.card = 3)
    (hIind : G.graph.IsIndepSet ↑I)
    (p q : Fin G.n) (hpT : p ∈ T) (hqT : q ∈ T)
    (hpI : p ∉ I) (hqI : q ∉ I) (hpq : p ≠ q)
    (hnpq : ¬ G.graph.Adj p q) : G.graph.Colorable 6 := by
  classical
  have hsat := PaperFour.TwoVertexCutSaturation.two_vertex_cut_saturation
    G T u v hcrit hconn hT hcut huv huT hvT hcomp
  let P : Finset (Fin G.n) := {p, q}
  let A : Finset (Fin G.n) := {u, v}
  let B : Finset (Fin G.n) := Finset.univ \ A
  let X := insert u I
  let Y := insert v P
  have hA (a : Fin G.n) : a ∈ A ↔ a = u ∨ a = v := by simp [A]
  have hP (a : Fin G.n) : a ∈ P ↔ a = p ∨ a = q := by simp [P]
  have hPT : P ⊆ T := by
    intro a ha
    rcases (hP a).mp ha with h | h
    · simpa only [h] using hpT
    · simpa only [h] using hqT
  have hIP : Disjoint I P := by
    refine Finset.disjoint_left.mpr ?_
    intro a haI haP
    rcases (hP a).mp haP with h | h
    · exact hpI (h ▸ haI)
    · exact hqI (h ▸ haI)
  have hPno : ∀ a ∈ P, ∀ b ∈ P, ¬ G.graph.Adj a b := by
    intro a ha b hb
    rcases (hP a).mp ha with h | h <;>
      rcases (hP b).mp hb with k | k <;> rw [h, k]
    · exact fun e => e.ne rfl
    · exact hnpq
    · exact fun e => hnpq e.symm
    · exact fun e => e.ne rfl
  have hPind : G.graph.IsIndepSet ↑P := by
    intro a ha b hb
    first
    | exact hPno a ha b hb
    | intro h
      first
      | exact hPno a ha b hb
      | exact ⟨h, hPno a ha b hb⟩
  have hdis : Disjoint A (B ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    rcases Finset.mem_union.mp hb with hb | hb
    · exact (Finset.mem_sdiff.mp hb).2 ha
    · rcases (hA a).mp ha with h | h
      · exact huT (h ▸ hb)
      · exact hvT (h ▸ hb)
  have hsub (a : Fin G.n) (ha : a ∈ A) (S : Finset (Fin G.n)) (hST : S ⊆ T) :
      insert a S ⊆ A ∪ T := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · exact Finset.mem_union.mpr (Or.inl (h.symm ▸ ha))
    · exact Finset.mem_union.mpr (Or.inr (hST h))
  have hXY : Disjoint X Y := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    rcases Finset.mem_insert.mp ha with hau | haI
    · rcases Finset.mem_insert.mp hb with hav | haP
      · exact huv (hau.symm.trans hav)
      · exact huT (hau ▸ hPT haP)
    · rcases Finset.mem_insert.mp hb with hav | haP
      · exact hvT (hav ▸ hIT haI)
      · exact Finset.disjoint_left.mp hIP haI haP
  have hblock (a : Fin G.n) (ha : a ∉ T) (S : Finset (Fin G.n))
      (hST : S ⊆ T) (hS : G.graph.IsIndepSet ↑S)
      (hadj : ∀ z ∈ T, G.graph.Adj a z) :
      (∀ x ∈ insert a S, ∀ y ∈ insert a S,
        Within G.graph (fun z => z ∈ insert a S) x y) ∧
        G.graph.IsIndepSet ↑(insert a S ∩ T) := by
    have hr (z : Fin G.n) (hz : z ∈ insert a S) :
        Within G.graph (fun w => w ∈ insert a S) a z := by
      rcases Finset.mem_insert.mp hz with h | h
      · rw [h]
        exact Within.refl (Finset.mem_insert_self _ _)
      · exact Within.step (Within.refl (Finset.mem_insert_self _ _)) (hadj z (hST h)) hz
    refine ⟨fun x hx y hy => (hr x hx).reverse.trans (hr y hy), ?_⟩
    have heq : insert a S ∩ T = S := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, hzT⟩
        · exact (ha (h ▸ hzT)).elim
        · exact h
      · exact fun hz => ⟨Or.inr hz, hST hz⟩
    rwa [heq]
  have hXcard : 2 ≤ X.card := by
    have hle := Finset.card_le_card
      (show I ⊆ X from fun _ h => Finset.mem_insert_of_mem h)
    omega
  obtain ⟨f, hf, hret⟩ :=
    PaperFour.TwoBlockRetainedColour.two_block_retained_colour G T A B X Y
      hcrit hdis (hsub u ((hA u).mpr (Or.inl rfl)) I hIT)
      (hsub v ((hA v).mpr (Or.inr rfl)) P hPT) hXY hXcard
      ⟨v, Finset.mem_insert_self _ _⟩ (by
        intro W hW
        simp only [List.mem_cons] at hW
        rcases hW with h | h | h
        · rw [h]
          exact hblock u huT I hIT hIind (fun z hz => (hsat z hz).1)
        · rw [h]
          exact hblock v hvT P hPT hPind (fun z hz => (hsat z hz).2)
        · simp at h)
  have hIn : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hIn
  let D := T \ (I ∪ P)
  let L := insert (f i) (insert (f p) (D.image f))
  have hD : D.card = 2 := by
    have hPc : P.card = 2 := Finset.card_pair hpq
    have hUP : I ∪ P ⊆ T := by
      intro a ha
      exact (Finset.mem_union.mp ha).elim (fun h => hIT h) (fun h => hPT h)
    change (T \ (I ∪ P)).card = 2
    rw [Finset.card_sdiff_of_subset hUP, Finset.card_union_of_disjoint hIP, hT, hI, hPc]
  have hLc : L.card ≤ 4 := by
    have h₁ : (D.image f).card ≤ D.card := Finset.card_image_le
    have h₂ : (insert (f p) (D.image f)).card ≤ (D.image f).card + 1 := by
      first | exact Finset.card_insert_le _ _ | exact Finset.card_insert_le
    have h₃ : L.card ≤ (insert (f p) (D.image f)).card + 1 := by
      first | exact Finset.card_insert_le _ _ | exact Finset.card_insert_le
    omega
  have hL (a : Fin G.n) (ha : a ∈ T) : f a ∈ L := by
    by_cases haI : a ∈ I
    · have hiX : i ∈ X ∩ T :=
        Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hi, hIT hi⟩
      have haX : a ∈ X ∩ T :=
        Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem haI, ha⟩
      rw [← (hret X (by simp) i hiX).1 a haX]
      exact Finset.mem_insert_self _ _
    by_cases haP : a ∈ P
    · have hpY : p ∈ Y ∩ T :=
        Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem ((hP p).mpr (Or.inl rfl)), hpT⟩
      have haY : a ∈ Y ∩ T :=
        Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem haP, ha⟩
      rw [← (hret Y (by simp) p hpY).1 a haY]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · have haD : a ∈ D := Finset.mem_sdiff.mpr
        ⟨ha, fun h => (Finset.mem_union.mp h).elim haI haP⟩
      exact Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, haD, rfl⟩))
  have hmissing (F : Finset (Fin 6)) (hF : F.card < 6) : ∃ a, a ∉ F := by
    by_contra! hall
    have hle := Finset.card_le_card
      (show (Finset.univ : Finset (Fin 6)) ⊆ F from fun a _ => hall a)
    simp at hle
    omega
  obtain ⟨c, hc⟩ := hmissing L (by omega)
  have hins : (insert c L).card ≤ L.card + 1 := by
    first | exact Finset.card_insert_le _ _ | exact Finset.card_insert_le
  obtain ⟨d, hd⟩ := hmissing (insert c L) (by omega)
  have hcd : c ≠ d := fun h => hd (h ▸ Finset.mem_insert_self c L)
  have hdL : d ∉ L := fun h => hd (Finset.mem_insert_of_mem h)
  let g (a : Fin G.n) := if a ∈ A then if a = u then c else d else f a
  have hg (a : Fin G.n) (ha : a ∈ A) : g a ∉ L := by
    simp only [g, ite_eq_left ha]
    split <;> assumption
  have haway (a b : Fin G.n) (ha : a ∈ A) (hb : b ∉ A) (hbT : b ∉ T) :
      ¬ G.graph.Adj a b := by
    intro e
    have hw := (hcomp a).mpr ((hA a).mp ha)
    exact hb ((hA b).mpr ((hcomp b).mp (Within.step hw e hbT)))
  have hmix (a b : Fin G.n) (ha : a ∈ A) (hb : b ∉ A) (e : G.graph.Adj a b) :
      g a ≠ g b := by
    have hbT : b ∈ T := by
      by_contra h
      exact haway a b ha hb h e
    intro he
    apply hg a ha
    rw [he]
    simpa only [g, ite_eq_right hb] using hL b hbT
  have hB (a : Fin G.n) (ha : a ∉ A) : a ∈ B ∪ T :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩))
  refine ⟨⟨g, ?_⟩⟩
  intro a b e
  change g a ≠ g b
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · simp only [g, ite_eq_left ha, ite_eq_left hb]
    rcases (hA a).mp ha with hau | hav <;> rcases (hA b).mp hb with hbu | hbv
    · exact (e.ne (hau.trans hbu.symm)).elim
    · simpa [hau, hbv, huv.symm] using hcd
    · simpa [hav, hbu, huv.symm] using hcd.symm
    · exact (e.ne (hav.trans hbv.symm)).elim
  · exact hmix a b ha hb e
  · exact (hmix b a hb ha e.symm).symm
  · simpa only [g, ite_eq_right ha, ite_eq_right hb] using hf a (hB a ha) b (hB b hb) e
private theorem exists_other_full_boundary_component
    (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n)
    (hconn : KConnected 7 G) (hT : T.card = 7) (hcut : PaperFour.Cut G T)
    (huT : u ∉ T)
    (hcomp : ∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) :
    ∃ D : Finset (Fin G.n), D.Nonempty ∧
      (∀ x ∈ D, x ∉ T ∧ x ≠ u ∧ x ≠ v) ∧
      (∀ x ∈ D, ∀ y ∈ D, Within G.graph (fun z => z ∈ D) x y) ∧
      ∀ t ∈ T, ∃ d ∈ D, G.graph.Adj t d := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := (PaperFour.CutEquiv.cut_equiv G T).mp hcut
  obtain ⟨r, hr, hru⟩ : ∃ r ∉ T, ¬ Within G.graph (fun z => z ∉ T) r u := by
    by_cases hau : Within G.graph (fun z => z ∉ T) a u
    · exact ⟨b, hb, fun hbu => hab (hau.trans hbu.reverse)⟩
    · exact ⟨a, ha, hau⟩
  let D : Finset (Fin G.n) :=
    Finset.univ.filter (fun x => Within G.graph (fun z => z ∉ T) r x)
  have hD (x : Fin G.n) : x ∈ D ↔ Within G.graph (fun z => z ∉ T) r x := by
    simp [D]
  have hDn : D.Nonempty := ⟨r, (hD r).mpr (Within.refl hr)⟩
  have huv := (hcomp v).mpr (Or.inr rfl)
  have hoff (x : Fin G.n) (hx : x ∈ D) : x ∉ T ∧ x ≠ u ∧ x ≠ v := by
    have hreach := (hD x).mp hx
    refine ⟨?_, fun h => hru (h ▸ hreach), fun h => hru ((h ▸ hreach).trans huv.reverse)⟩
    first
    | exact hreach.finish
    | cases hreach <;> assumption
  have hstrengthen {x y : Fin G.n}
      (p : Within G.graph (fun z => z ∉ T) x y) :
      Within G.graph (fun z => Within G.graph (fun w => w ∉ T) x z) x y := by
    induction p with
    | refl h => exact Within.refl (Within.refl h)
    | step p e hz ih => exact Within.step ih e (Within.step p e hz)
  have hroot (x : Fin G.n) (hx : x ∈ D) : Within G.graph (fun z => z ∈ D) r x :=
    (hstrengthen ((hD x).mp hx)).mono (fun z hz => (hD z).mpr hz)
  have hsep : G.Separated D {u} := by
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro x hx hx'
      exact (hoff x hx).2.1 (Finset.mem_singleton.mp hx')
    · intro x hx y hy e
      rw [Finset.mem_singleton.mp hy] at e
      exact hru (Within.step ((hD x).mp hx) e huT)
  have hmem (x : Fin G.n) :
      x ∈ G.boundary D ↔ x ∉ D ∧ ∃ d ∈ D, G.graph.Adj d x := by
    first
    | exact mem_vertexBoundary G.graph D x
    | exact C21.mem_vertexBoundary G.graph D x
    | exact PaperFour.mem_vertexBoundary G.graph D x
    | exact?
    | simp [C21.Graph.boundary, vertexBoundary, C21.Graph.mem_neighbours,
        SimpleGraph.adj_comm, and_left_comm, and_comm]
  have hsub : G.boundary D ⊆ T := by
    intro t ht
    obtain ⟨htD, d, hd, e⟩ := (hmem t).mp ht
    by_contra htT
    exact htD ((hD t).mpr (Within.step ((hD d).mp hd) e htT))
  have hle : 7 ≤ (G.boundary D).card :=
    hconn.2 D {u} hDn ⟨u, Finset.mem_singleton.mpr rfl⟩ hsep
  have heq : G.boundary D = T :=
    Finset.eq_of_subset_of_card_le hsub (by rwa [hT])
  refine ⟨D, hDn, hoff, fun x hx y hy => (hroot x hx).reverse.trans (hroot y hy), ?_⟩
  intro t ht
  have ht' : t ∈ G.boundary D := by rwa [heq]
  obtain ⟨_, d, hd, e⟩ := (hmem t).mp ht'
  exact ⟨d, hd, e.symm⟩
private theorem stable_triple_colourable_or_seven_minor
    (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n)
    (hcrit : SevenColour.CriticalAt 6 G) (hconn : KConnected 7 G)
    (hT : T.card = 7) (hcut : PaperFour.Cut G T)
    (huv : u ≠ v) (huT : u ∉ T) (hvT : v ∉ T)
    (hcomp : ∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v)
    (I : Finset (Fin G.n)) (hIT : I ⊆ T) (hI : I.card = 3)
    (hIind : G.graph.IsIndepSet ↑I) :
    G.graph.Colorable 6 ∨ IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  let R := T \ I
  have hRT (x : Fin G.n) (hx : x ∈ R) : x ∈ T := (Finset.mem_sdiff.mp hx).1
  by_cases hcl : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.graph.Adj x y
  · right
    have hR : R.card = 4 := by
      change (T \ I).card = 4
      rw [Finset.card_sdiff_of_subset hIT, hT, hI]
    obtain ⟨t, ht⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
    have htT := hIT ht
    have hsat := PaperFour.TwoVertexCutSaturation.two_vertex_cut_saturation
      G T u v hcrit hconn hT hcut huv huT hvT hcomp
    obtain ⟨D, _, hDoff, hDconn, hDT⟩ :=
      exists_other_full_boundary_component G T u v hconn hT hcut huT hcomp
    have huvAdj : G.graph.Adj u v := by
      have h := (hcomp v).mpr (Or.inr rfl)
      cases h with
      | refl _ => exact (huv rfl).elim
      | step p e _ =>
        rcases (hcomp _).mp p with he | he
        · rwa [he] at e
        · exact (e.ne he).elim
    let S := insert u R
    let B : Finset (Fin G.n) := {v}
    let C := insert t D
    have hS : S.card = 5 := by
      have huR : u ∉ R := fun h => huT (hRT u h)
      change (insert u R).card = 5
      rw [Finset.card_insert_of_notMem huR, hR]
    have hScl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.graph.Adj x y := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hxu | hxR <;>
        rcases Finset.mem_insert.mp hy with hyu | hyR
      · exact (hxy (hxu.trans hyu.symm)).elim
      · rw [hxu]
        exact (hsat y (hRT y hyR)).1
      · rw [hyu]
        exact (hsat x (hRT x hxR)).1.symm
      · exact hcl x hxR y hyR hxy
    have hSB : Disjoint S B := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      have hxv : x = v := Finset.mem_singleton.mp hy
      rcases Finset.mem_insert.mp hx with hxu | hxR
      · exact huv (hxu.symm.trans hxv)
      · exact hvT (hxv ▸ hRT x hxR)
    have hSC : Disjoint S C := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      rcases Finset.mem_insert.mp hx with hxu | hxR <;>
        rcases Finset.mem_insert.mp hy with hxt | hxD
      · exact huT (hxu ▸ hxt.symm ▸ htT)
      · exact (hDoff x hxD).2.1 hxu
      · exact (Finset.mem_sdiff.mp hxR).2 (hxt.symm ▸ ht)
      · exact (hDoff x hxD).1 (hRT x hxR)
    have hBC : Disjoint B C := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      have hxv : x = v := Finset.mem_singleton.mp hx
      rcases Finset.mem_insert.mp hy with hxt | hxD
      · exact hvT (hxv ▸ hxt.symm ▸ htT)
      · exact (hDoff x hxD).2.2 hxv
    have hBconn : ∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y := by
      intro x hx y hy
      have hxy := (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
      rw [← hxy]
      exact Within.refl hx
    obtain ⟨d, hd, htd⟩ := hDT t htT
    have htC : t ∈ C := Finset.mem_insert_self _ _
    have hroot (x : Fin G.n) (hx : x ∈ C) :=
      show Within G.graph (fun z => z ∈ C) t x from by
        rcases Finset.mem_insert.mp hx with hxt | hxD
        · rw [hxt]
          exact Within.refl htC
        · have htd' : Within G.graph (fun z => z ∈ C) t d :=
            Within.step (Within.refl htC) htd (Finset.mem_insert_of_mem hd)
          exact htd'.trans ((hDconn d hd x hxD).mono
            (fun _ hz => Finset.mem_insert_of_mem hz))
    have hCconn : ∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun z => z ∈ C) x y :=
      fun x hx y hy => (hroot x hx).reverse.trans (hroot y hy)
    have hvB : v ∈ B := Finset.mem_singleton.mpr rfl
    have hSBadj : ∀ x ∈ S, ∃ y ∈ B, G.graph.Adj x y := by
      intro x hx
      refine ⟨v, hvB, ?_⟩
      rcases Finset.mem_insert.mp hx with hxu | hxR
      · rwa [hxu]
      · exact (hsat x (hRT x hxR)).2.symm
    have hSCadj : ∀ x ∈ S, ∃ y ∈ C, G.graph.Adj x y := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxu | hxR
      · exact ⟨t, htC, hxu.symm ▸ (hsat t htT).1⟩
      · obtain ⟨y, hy, e⟩ := hDT x (hRT x hxR)
        exact ⟨y, Finset.mem_insert_of_mem hy, e⟩
    have hBCadj : ∃ x ∈ B, ∃ y ∈ C, G.graph.Adj x y :=
      ⟨v, hvB, t, htC, (hsat t htT).2⟩
    first
    | exact PaperFour.JoinSeven.clique_plus_two_indexed G S B C hS hScl hSB hSC hBC
        hBconn hCconn hSBadj hSCadj hBCadj
    | exact PaperFour.JoinSeven.clique_plus_two G S B C hS hScl hSB hSC hBC
        hBconn hCconn hSBadj hSCadj hBCadj
  · left
    push_neg at hcl
    obtain ⟨p, hp, q, hq, hpq, hnpq⟩ := hcl
    exact colourable_of_stable_triple_and_pair G T u v hcrit hconn hT hcut huv huT hvT
      hcomp I hIT hI hIind p q (hRT p hp) (hRT q hq)
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).2 hpq hnpq
private theorem extend_supported_four_bags
    (G : Graph) (T R : Finset (Fin G.n)) (u v : Fin G.n)
    (hconn : KConnected 7 G) (hT : T.card = 7) (hcut : PaperFour.Cut G T)
    (huv : u ≠ v) (huT : u ∉ T) (hvT : v ∉ T)
    (hcomp : ∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v)
    (hsat : ∀ t ∈ T, G.graph.Adj u t ∧ G.graph.Adj v t)
    (hRT : R ⊆ T) (hR : R.card ≤ 6)
    (F : Fin 4 → Fin G.n → Prop)
    (hFsub : ∀ i x, F i x → x ∈ R)
    (hFn : ∀ i, ∃ x, F i x)
    (hFdis : ∀ i j x, F i x → F j x → i = j)
    (hFc : ∀ i x y, F i x → F i y → Within G.graph (F i) x y)
    (hFa : ∀ i j, i ≠ j → ∃ x y, F i x ∧ F j y ∧ G.graph.Adj x y) :
    ∃ B : Fin 4 ⊕ Fin 3 → Fin G.n → Prop,
      (∀ i, ∃ x, B i x) ∧
      (∀ i j x, B i x → B j x → i = j) ∧
      (∀ i x y, B i x → B i y → Within G.graph (B i) x y) ∧
      (∀ i j, i ≠ j → ∃ x y, B i x ∧ B j y ∧ G.graph.Adj x y) := by
  classical
  obtain ⟨t, htT, htR⟩ : ∃ t ∈ T, t ∉ R := by
    by_contra! h
    have hc := Finset.card_le_card (show T ⊆ R from fun x hx => h x hx)
    omega
  obtain ⟨D, _, hDoff, hDc, hDa⟩ :=
    exists_other_full_boundary_component G T u v hconn hT hcut huT hcomp
  have huvAdj : G.graph.Adj u v := by
    have p := (hcomp v).mpr (Or.inr rfl)
    cases p with
    | refl _ => exact (huv rfl).elim
    | step q e _ =>
      rcases (hcomp _).mp q with h | h
      · rwa [h] at e
      · exact (e.ne h).elim
  let C := insert t D
  have htC : t ∈ C := Finset.mem_insert_self _ _
  have huC : u ∉ C := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact huT (h.symm ▸ htT)
    · exact (hDoff u h).2.1 rfl
  have hvC : v ∉ C := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hvT (h.symm ▸ htT)
    · exact (hDoff v h).2.2 rfl
  have hCR (x : Fin G.n) (hx : x ∈ C) : x ∉ R := by
    rcases Finset.mem_insert.mp hx with h | h
    · simpa only [h] using htR
    · exact fun hxR => (hDoff x h).1 (hRT hxR)
  obtain ⟨d, hd, htd⟩ := hDa t htT
  have hroot (x : Fin G.n) (hx : x ∈ C) : Within G.graph (fun z => z ∈ C) t x := by
    rcases Finset.mem_insert.mp hx with h | hxD
    · rw [h]
      exact Within.refl htC
    · have p : Within G.graph (fun z => z ∈ C) t d :=
        Within.step (Within.refl htC) htd (Finset.mem_insert_of_mem hd)
      exact p.trans ((hDc d hd x hxD).mono (fun _ hh => Finset.mem_insert_of_mem hh))
  let H : Fin 3 → Fin G.n → Prop := ![fun x => x = u, fun x => x = v, fun x => x ∈ C]
  have hHn (i : Fin 3) : ∃ x, H i x := by
    fin_cases i
    · exact ⟨u, rfl⟩
    · exact ⟨v, rfl⟩
    · exact ⟨t, htC⟩
  have hHdis (i j : Fin 3) (x : Fin G.n) (hx : H i x) (hy : H j x) : i = j := by
    fin_cases i <;> fin_cases j
    all_goals
      first
      | rfl
      | exact (huv ((show x = u from hx).symm.trans (show x = v from hy))).elim
      | exact (huv ((show x = u from hy).symm.trans (show x = v from hx))).elim
      | exact (huC ((show x = u from hx) ▸ (show x ∈ C from hy))).elim
      | exact (huC ((show x = u from hy) ▸ (show x ∈ C from hx))).elim
      | exact (hvC ((show x = v from hx) ▸ (show x ∈ C from hy))).elim
      | exact (hvC ((show x = v from hy) ▸ (show x ∈ C from hx))).elim
  have hsingle (a x y : Fin G.n) (hx : x = a) (hy : y = a) :
      Within G.graph (fun z => z = a) x y := by
    rw [hx, hy]
    exact Within.refl rfl
  have hHc (i : Fin 3) (x y : Fin G.n) (hx : H i x) (hy : H i y) :
      Within G.graph (H i) x y := by
    fin_cases i
    · exact hsingle u x y hx hy
    · exact hsingle v x y hx hy
    · exact (hroot x hx).reverse.trans (hroot y hy)
  have hHa (i j : Fin 3) (hij : i ≠ j) :
      ∃ x y, H i x ∧ H j y ∧ G.graph.Adj x y := by
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact (hij rfl).elim
      | exact ⟨u, v, rfl, rfl, huvAdj⟩
      | exact ⟨v, u, rfl, rfl, huvAdj.symm⟩
      | exact ⟨u, t, rfl, htC, (hsat t htT).1⟩
      | exact ⟨t, u, htC, rfl, (hsat t htT).1.symm⟩
      | exact ⟨v, t, rfl, htC, (hsat t htT).2⟩
      | exact ⟨t, v, htC, rfl, (hsat t htT).2.symm⟩
  have hcrossDis (i : Fin 4) (j : Fin 3) (x : Fin G.n) (hx : F i x) (hy : H j x) :
      False := by
    have hxR := hFsub i x hx
    have hxT := hRT hxR
    fin_cases j
    · exact huT ((show x = u from hy) ▸ hxT)
    · exact hvT ((show x = v from hy) ▸ hxT)
    · exact hCR x hy hxR
  have hcrossAdj (i : Fin 4) (j : Fin 3) :
      ∃ x y, F i x ∧ H j y ∧ G.graph.Adj x y := by
    obtain ⟨x, hx⟩ := hFn i
    have hxT := hRT (hFsub i x hx)
    fin_cases j
    · exact ⟨x, u, hx, rfl, (hsat x hxT).1.symm⟩
    · exact ⟨x, v, hx, rfl, (hsat x hxT).2.symm⟩
    · obtain ⟨y, hy, e⟩ := hDa x hxT
      exact ⟨x, y, hx, Finset.mem_insert_of_mem hy, e⟩
  refine ⟨Sum.elim F H, ?_, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact hFn i
    · exact hHn i
  · rintro (i | i) (j | j) x hx hy
    · exact congrArg Sum.inl (hFdis i j x hx hy)
    · exact (hcrossDis i j x hx hy).elim
    · exact (hcrossDis j i x hy hx).elim
    · exact congrArg Sum.inr (hHdis i j x hx hy)
  · rintro (i | i) x y hx hy
    · exact hFc i x y hx hy
    · exact hHc i x y hx hy
  · rintro (i | i) (j | j) hij
    · exact hFa i j (fun h => hij (congrArg Sum.inl h))
    · exact hcrossAdj i j
    · obtain ⟨x, y, hx, hy, e⟩ := hcrossAdj j i
      exact ⟨y, x, hy, hx, e.symm⟩
    · exact hHa i j (fun h => hij (congrArg Sum.inr h))
private theorem dense_cut_has_seven_minor
    (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n)
    (hcrit : SevenColour.CriticalAt 6 G) (hconn : KConnected 7 G)
    (hT : T.card = 7) (hcut : PaperFour.Cut G T)
    (huv : u ≠ v) (huT : u ∉ T) (hvT : v ∉ T)
    (hcomp : ∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v)
    (hdense : ∀ I ⊆ T, G.graph.IsIndepSet ↑I → I.card ≤ 2) :
    IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  obtain ⟨R, hRT, hR, M, hM⟩ :=
    PaperFour.DenseCutSixVertexFourMinor.dense_cut_six_vertex_four_minor G T hT hdense
  obtain ⟨F, h₁, h₂, h₃, h₄⟩ := M
  have hFsub : ∀ i x, F i x → x ∈ R := hM
  have hFn (i : Fin 4) : ∃ x, F i x := by
    solve_by_elim
  have hFdis (i j : Fin 4) (x : Fin G.n) (hi : F i x) (hj : F j x) : i = j := by
    first
    | solve_by_elim
    | by_contra hij
      first
      | solve_by_elim
      | have h : Disjoint {y | F i y} {y | F j y} := by solve_by_elim
        exact Set.disjoint_left.mp h hi hj
      | have h : ¬ (F i x ∧ F j x) := by solve_by_elim
        exact h ⟨hi, hj⟩
      | exact?
  have hFc (i : Fin 4) (x y : Fin G.n) (hx : F i x) (hy : F i y) :
      Within G.graph (F i) x y := by
    solve_by_elim
  have hFa (i j : Fin 4) (hij : i ≠ j) :
      ∃ x y, F i x ∧ F j y ∧ G.graph.Adj x y := by
    have e : (⊤ : SimpleGraph (Fin 4)).Adj i j := hij
    first
    | solve_by_elim
    | have h : ∃ x, F i x ∧ ∃ y, F j y ∧ G.graph.Adj x y := by solve_by_elim
      obtain ⟨x, hx, y, hy, hxy⟩ := h
      exact ⟨x, y, hx, hy, hxy⟩
    | have h : ∃ x y, G.graph.Adj x y ∧ F i x ∧ F j y := by solve_by_elim
      obtain ⟨x, y, hxy, hx, hy⟩ := h
      exact ⟨x, y, hx, hy, hxy⟩
  have hsat := PaperFour.TwoVertexCutSaturation.two_vertex_cut_saturation
    G T u v hcrit hconn hT hcut huv huT hvT hcomp
  obtain ⟨B, hBn, hBdis, hBc, hBa⟩ :=
    extend_supported_four_bags G T R u v hconn hT hcut huv huT hvT hcomp hsat
      hRT hR F hFsub hFn hFdis hFc hFa
  have hm : IsMinor (⊤ : SimpleGraph (Fin 4 ⊕ Fin 3)) G.graph := by
    refine ⟨⟨B, ?_, ?_, ?_, ?_⟩⟩
    all_goals
      first
      | intro i
        exact hBn i
      | intro i x y hx hy
        exact hBc i x y hx hy
      | intro i j x hx hy
        exact hBdis i j x hx hy
      | intro i j hij x hx hy
        exact hij (hBdis i j x hx hy)
      | intro i j hij x h
        exact hij (hBdis i j x h.1 h.2)
      | intro i j hij
        exact Set.disjoint_left.mpr (fun x hx hy => hij (hBdis i j x hx hy))
      | intro i j hij
        exact hBa i j hij
      | intro i j hij
        obtain ⟨x, y, hx, hy, hxy⟩ := hBa i j hij
        first
        | exact ⟨x, hx, y, hy, hxy⟩
        | exact ⟨x, y, hxy, hx, hy⟩
  let e : Fin 4 ⊕ Fin 3 ≃ Fin 7 :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sum])
  exact PaperFour.JoinSeven.isMinor_reindex e
    (PaperFour.JoinSeven.top_equiv_adj e) hm
theorem exclude_two_vertex_cut_component : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → PaperFour.Cut G T → u ≠ v → u ∉ T → v ∉ T → (∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) → False := by
  classical
  intro G T u v hcrit hconn hT hcut huv huT hvT hcomp
  have hcases : G.graph.Colorable 6 ∨ IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
    by_cases hdense : ∀ I ⊆ T, G.graph.IsIndepSet ↑I → I.card ≤ 2
    · exact Or.inr (dense_cut_has_seven_minor G T u v hcrit hconn hT hcut
        huv huT hvT hcomp hdense)
    · push_neg at hdense
      obtain ⟨J, hJT, hJind, hJc⟩ := hdense
      have hthree : 3 ≤ J.card := by omega
      obtain ⟨I, hIJ, hI⟩ := Finset.exists_subset_card_eq hthree
      have hIind : G.graph.IsIndepSet ↑I := by
        first
        | exact hJind.mono (fun _ hx => hIJ hx)
        | intro x hx y hy
          exact hJind (hIJ hx) (hIJ hy)
      exact stable_triple_colourable_or_seven_minor G T u v hcrit hconn hT hcut
        huv huT hvT hcomp I (fun _ hx => hJT (hIJ hx)) hI hIind
  have hnot : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | unfold SevenColour.CriticalAt at hcrit
      exact hcrit.1
  have hm := hcases.resolve_left hnot
  have hsize : 7 < G.n := hconn.1
  have hcard : Fintype.card (Fin 7) < Fintype.card (Fin G.n) := by
    simpa only [Fintype.card_fin] using hsize
  have htop : ¬ (⊤ : SimpleGraph (Fin 7)).Colorable 6 := by
    rintro ⟨c⟩
    have hinj : Function.Injective c := by
      intro x y he
      by_contra hn
      have e : (⊤ : SimpleGraph (Fin 7)).Adj x y := hn
      have hne : c x ≠ c y := by
        first
        | exact c.valid e
        | exact c.map_rel' e
        | exact c.map_rel e
      exact hne he
    have hle := Fintype.card_le_of_injective c hinj
    simp at hle
  have hIso : IsEmpty ((⊤ : SimpleGraph (Fin 7)) ≃g G.graph) := by
    refine ⟨fun e => (Nat.ne_of_lt hsize) ?_⟩
    simpa only [Fintype.card_fin] using Fintype.card_congr e.toEquiv
  have hIso' : IsEmpty (G.graph ≃g (⊤ : SimpleGraph (Fin 7))) :=
    ⟨fun e => hIso.false e.symm⟩
  have hNoIso : ¬ Nonempty ((⊤ : SimpleGraph (Fin 7)) ≃g G.graph) :=
    fun ⟨e⟩ => hIso.false e
  have hNoIso' : ¬ Nonempty (G.graph ≃g (⊤ : SimpleGraph (Fin 7))) :=
    fun ⟨e⟩ => hIso'.false e
  have hrev : ¬ IsMinor G.graph (⊤ : SimpleGraph (Fin 7)) := by
    rintro ⟨⟨B, h₁, h₂, h₃, h₄⟩⟩
    have hn (i : Fin G.n) : ∃ x, B i x := by solve_by_elim
    choose f hf using hn
    have hinj : Function.Injective f := by
      intro i j hij
      have hi := hf i
      have hj : B j (f i) := hij.symm ▸ hf j
      first
      | solve_by_elim
      | by_contra hne
        first
        | solve_by_elim
        | have hd : Disjoint {x | B i x} {x | B j x} := by solve_by_elim
          exact Set.disjoint_left.mp hd hi hj
        | have hd : ¬ (B i (f i) ∧ B j (f i)) := by solve_by_elim
          exact hd ⟨hi, hj⟩
    have hle : G.n ≤ 7 := by simpa using Fintype.card_le_of_injective f hinj
    omega
  apply htop
  unfold SevenColour.CriticalAt at hcrit
  obtain ⟨_, hmin⟩ := hcrit
  first
  | solve_by_elim
  | apply hmin <;> first
    | assumption
    | exact le_of_lt hsize
    | exact le_of_lt hcard
    | exact Or.inl hsize
    | exact Or.inl hcard
    | simpa [Paper2.order] using hsize
    | exact ⟨hm, Or.inl hsize⟩
    | exact ⟨hm, Or.inl hcard⟩
    | constructor <;> assumption
    | solve_by_elim [Or.inl, Or.inr, And.intro]
    | exact?
  | let K : Graph := by
      first
      | exact ⟨7, ⊤⟩
      | exact ⟨7, ⊤, inferInstance⟩
    change K.graph.Colorable 6
    apply hmin K <;> first
      | assumption
      | exact hm
      | exact hsize
      | exact le_of_lt hsize
      | exact Or.inl hsize
      | exact ⟨hm, Or.inl hsize⟩
      | constructor <;> assumption
  | apply hmin

end PaperFour.ExcludeTwoVertexCutComponent

#print axioms PaperFour.ExcludeTwoVertexCutComponent.exclude_two_vertex_cut_component
