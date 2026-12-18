import PaperFour.FixedContract
import PaperFour.Quotient
import PaperFour.Glue
import PaperFour.TripleDominate

namespace PaperFour.ReversibleRimPartitionPaint
open C21 C21.Graph Finset
open scoped Classical
private inductive RimPaintBag
  | rim | left | right | first | second

private def rimPaintLabel (p y t x c : Fin 6) : Fin 6 :=
  if c = p then 1 else if c = y then 2 else if c = t then 3 else if c = x then 0 else 5

private theorem rimPaintLabel_spec (p y t x c : Fin 6) :
    (rimPaintLabel p y t x c ≠ 4) ∧
    (rimPaintLabel p y t x c = 1 → c = p) ∧
    (rimPaintLabel p y t x c = 2 → c = y) ∧
    (rimPaintLabel p y t x c = 3 → c = t ∧ c ≠ p) := by
  classical
  unfold rimPaintLabel
  split_ifs <;> simp_all (config := { decide := true })

private theorem rimPaintLabel_inj (p y t x z c d : Fin 6)
    (hc : c = p ∨ c = y ∨ c = t ∨ c = x ∨ c = z)
    (hd : d = p ∨ d = y ∨ d = t ∨ d = x ∨ d = z)
    (h : rimPaintLabel p y t x c = rimPaintLabel p y t x d) : c = d := by
  classical
  unfold rimPaintLabel at h
  split_ifs at h <;> simp (config := { decide := true }) at h <;> aesop

private def rimPaintSwap {V : Type*} [DecidableEq V] (S : Finset V)
    (i : Fin 6) (c : V → Fin 6) (v : V) : Fin 6 :=
  if v ∈ S then Equiv.swap 0 i (c v) else c v

private theorem rimPaintSwap_proper {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (D E S : Finset V) (i : Fin 6) (c : V → Fin 6)
    (hp : ∀ a ∈ D, ∀ b ∈ D, G.Adj a b → c a ≠ c b)
    (hclosed : ∀ a ∈ S, ∀ b ∈ D \ E, G.Adj a b → b ∈ S)
    (havoid : ∀ a ∈ S, ∀ b ∈ E, G.Adj a b → c b ≠ 0 ∧ c b ≠ i) :
    ∀ a ∈ D, ∀ b ∈ D, G.Adj a b → rimPaintSwap S i c a ≠ rimPaintSwap S i c b := by
  have cross : ∀ a ∈ D, ∀ b ∈ D, a ∈ S → b ∉ S → G.Adj a b →
      rimPaintSwap S i c a ≠ rimPaintSwap S i c b := by
    intro a ha b hb haS hbS e
    have hbE : b ∈ E := by
      by_contra hn
      exact hbS (hclosed a haS b (Finset.mem_sdiff.mpr ⟨hb, hn⟩) e)
    obtain ⟨h0, hi⟩ := havoid a haS b hbE e
    simp only [rimPaintSwap, if_pos haS, if_neg hbS]
    rw [← Equiv.swap_apply_of_ne_of_ne h0 hi]
    exact fun he => hp a ha b hb e ((Equiv.swap 0 i).injective he)
  intro a ha b hb e
  by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
  · simp only [rimPaintSwap, if_pos haS, if_pos hbS]
    exact fun he => hp a ha b hb e ((Equiv.swap 0 i).injective he)
  · exact cross a ha b hb haS hbS e
  · exact (cross b hb a ha hbS haS e.symm).symm
  · simpa only [rimPaintSwap, if_neg haS, if_neg hbS] using hp a ha b hb e

theorem reversible_rim_partition_paint : ∀ (G : Graph) (T A B U P R L X Y J K : Finset (Fin G.n)) (y t : Fin G.n) (f g : Fin G.n → Fin 6), let D := A ∪ T; let conn := fun (S : Finset (Fin G.n)) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun v => v ∈ S) a b; let hit := fun (S W : Finset (Fin G.n)) => ∃ a ∈ S, ∃ b ∈ W, G.graph.Adj a b; let proper := fun (c : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → c a ≠ c b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) → T = U ∪ P ∪ {y,t} → Disjoint U (P ∪ {y,t}) → Disjoint P {y,t} → y ≠ t → U.card = 3 → P.card = 2 → G.graph.IsIndepSet (↑(insert t P) : Set (Fin G.n)) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → hit {y} P → proper f → proper g → (∀ u ∈ U, g u = 0) → (∀ p ∈ P, g p = 1 ∧ f p = 1) → g y = 2 → g t = 3 → f t = 1 → (∀ v ∈ D, f v = g v ∨ f v = Equiv.swap (1 : Fin 6) 3 (g v)) → R ⊆ D → L ⊆ D → R ∩ T = P → L ∩ T = {y,t} → Disjoint R L → conn R → (∀ v ∈ R, g v = 1 ∨ g v = 4) → (∀ v ∈ L, g v = 2 ∨ g v = 3) → Disjoint X Y → U ⊆ X ∪ Y → (∀ S ∈ [X,Y], S ⊆ D \ (R ∪ L) ∧ (S ∩ U).Nonempty ∧ conn S ∧ (∀ a ∈ S, ∀ b ∈ D \ (R ∪ L), G.graph.Adj a b → b ∈ S)) → J ⊆ D \ (R ∪ X ∪ Y) → K ⊆ D \ (R ∪ X ∪ Y) → y ∈ J → t ∈ K → Disjoint J K → conn J → conn K → hit J K → (∀ S ∈ [X,Y], (hit S (L.filter (fun v => g v = 2)) → hit S J) ∧ (hit S (L.filter (fun v => g v = 3)) → hit S K)) → False := by
  classical
  intro G T A B U P R L X Y J K y t f g D conn hit proper
  intro hcrit hsep hT hsplit hUP hPyt hyt hUcard hPcard hind hbound hyP
  intro hf hg hgU hgP hgy hgt hft hflip hRD hLD hRT hLT hRL hRc hgR hgL
  intro hXY hUcover hblocks hJD hKD hyJ htK hJK hJc hKc hhitJK hcontacts
  have hsplit' (v : Fin G.n) (hv : v ∈ T) : v ∈ U ∨ v ∈ P ∨ v = y ∨ v = t := by
    simpa only [hsplit, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc] using hv
  have hUT : U ⊆ T := by
    intro v hv
    rw [hsplit]
    simp [hv]
  have hPT : P ⊆ T := by
    intro v hv
    rw [hsplit]
    simp [hv]
  have hyT : y ∈ T := by rw [hsplit]; simp
  have htT : t ∈ T := by rw [hsplit]; simp
  have hPR : P ⊆ R := by
    intro v hv
    rw [← hRT] at hv
    exact (Finset.mem_inter.mp hv).1
  have hDnotB (v : Fin G.n) (hv : v ∈ D) : v ∉ B := by
    rcases Finset.mem_union.mp hv with ha | ht
    · exact fun hb => Finset.disjoint_left.mp hsep.1 ha hb
    · exact ((hT v).mp ht).2
  have hnotBD (v : Fin G.n) (hv : v ∉ B) : v ∈ D := by
    by_cases ha : v ∈ A
    · exact Finset.mem_union.mpr (Or.inl ha)
    · exact Finset.mem_union.mpr (Or.inr ((hT v).mpr ⟨ha, hv⟩))
  have hXB := hblocks X (by simp)
  have hYB := hblocks Y (by simp)
  obtain ⟨x₀, hx₀⟩ := hXB.2.1
  obtain ⟨z₀, hz₀⟩ := hYB.2.1
  obtain ⟨hxX, hxU⟩ := Finset.mem_inter.mp hx₀
  obtain ⟨hzY, hzU⟩ := Finset.mem_inter.mp hz₀
  obtain ⟨p, p', hpp', hPpair⟩ := Finset.card_eq_two.mp hPcard
  have hpP : p ∈ P := by rw [hPpair]; simp
  have hp'P : p' ∈ P := by rw [hPpair]; simp
  have hpR := hPR hpP
  have hp'R := hPR hp'P
  have hout (S : Finset (Fin G.n)) (hS : S ∈ [X,Y]) {v} (hv : v ∈ S) :
      v ∉ R ∪ L := (Finset.mem_sdiff.mp ((hblocks S hS).1 hv)).2
  have hRX : Disjoint R X := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hx
    exact hout X (by simp) hx (Finset.mem_union.mpr (Or.inl hv))
  have hRY : Disjoint R Y := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hy
    exact hout Y (by simp) hy (Finset.mem_union.mpr (Or.inl hv))
  have hexcl (S : Finset (Fin G.n)) (hS : S ⊆ D \ (R ∪ X ∪ Y)) :
      Disjoint R S ∧ Disjoint S X ∧ Disjoint S Y := by
    refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
      Finset.disjoint_left.mpr ?_⟩
    · intro v hr hs
      exact (Finset.mem_sdiff.mp (hS hs)).2 (by simp [hr])
    · intro v hs hx
      exact (Finset.mem_sdiff.mp (hS hs)).2 (by simp [hx])
    · intro v hs hy
      exact (Finset.mem_sdiff.mp (hS hs)).2 (by simp [hy])
  obtain ⟨hRJ, hJX, hJY⟩ := hexcl J hJD
  obtain ⟨hRK, hKX, hKY⟩ := hexcl K hKD
  let bag : RimPaintBag → Finset (Fin G.n)
    | .rim => R
    | .left => J
    | .right => K
    | .first => X
    | .second => Y
  have hbagD (i : RimPaintBag) : bag i ⊆ D := by
    cases i
    · exact hRD
    · intro v hv
      exact (Finset.mem_sdiff.mp (hJD hv)).1
    · intro v hv
      exact (Finset.mem_sdiff.mp (hKD hv)).1
    · intro v hv
      exact (Finset.mem_sdiff.mp (hXB.1 hv)).1
    · intro v hv
      exact (Finset.mem_sdiff.mp (hYB.1 hv)).1
  have hbagConn (i : RimPaintBag) : conn (bag i) := by
    cases i
    · exact hRc
    · exact hJc
    · exact hKc
    · exact hXB.2.2.1
    · exact hYB.2.2.1
  have hbagDisj (i j : RimPaintBag) (hij : i ≠ j) : Disjoint (bag i) (bag j) := by
    cases i <;> cases j <;>
      first | exact False.elim (hij rfl) | assumption | exact Disjoint.symm (by assumption)
  have huniq (i j : RimPaintBag) {v} (hi : v ∈ bag i) (hj : v ∈ bag j) : i = j := by
    by_contra hn
    exact Finset.disjoint_left.mp (hbagDisj i j hn) hi hj
  have hloop (a : Fin G.n) : ¬ G.graph.Adj a a := by
    intro e
    first
    | exact G.graph.loopless a e
    | exact (G.graph.ne_of_adj e) rfl
    | exact e.ne rfl
  let H : SimpleGraph (Fin G.n) :=
    { Adj := fun a b => G.graph.Adj a b ∧ ∃ i : RimPaintBag, a ∈ bag i ∧ b ∈ bag i
      symm := by
        first
        | rintro a b ⟨e, i, ha, hb⟩
          exact ⟨e.symm, i, hb, ha⟩
        | constructor
          rintro a b ⟨e, i, ha, hb⟩
          exact ⟨e.symm, i, hb, ha⟩
      loopless := by
        first
        | rintro a ⟨e, _⟩
          exact hloop a e
        | constructor
          rintro a ⟨e, _⟩
          exact hloop a e }
  have hHG : H ≤ G.graph := fun _ _ e => e.1
  have hedge {a b : Fin G.n} (e : H.Adj a b) :
      ∃ i : RimPaintBag, a ∈ bag i ∧ b ∈ bag i := e.2
  have hwalk (i : RimPaintBag) {a b : Fin G.n} (w : H.Walk a b) :
      a ∈ bag i → b ∈ bag i := by
    induction w with
    | nil => exact fun ha => ha
    | cons e w ih =>
        obtain ⟨j, hja, hjb⟩ := hedge e
        exact fun ha => ih ((huniq i j ha hja).symm ▸ hjb)
  have hstay (i : RimPaintBag) {a b : Fin G.n} (ha : a ∈ bag i)
      (hr : H.Reachable a b) : b ∈ bag i := by
    obtain ⟨w⟩ := hr
    exact hwalk i w ha
  have hreach {a b : Fin G.n} (hr : H.Reachable a b) :
      a = b ∨ ∃ i : RimPaintBag, a ∈ bag i ∧ b ∈ bag i := by
    obtain ⟨w⟩ := hr
    cases w with
    | nil => exact Or.inl rfl
    | cons e w =>
        obtain ⟨i, ha, hb⟩ := hedge e
        exact Or.inr ⟨i, ha, hwalk i w hb⟩
  have hlift (i : RimPaintBag) {a b : Fin G.n}
      (w : Within G.graph (fun v => v ∈ bag i) a b) : H.Reachable a b := by
    induction w with
    | refl => exact ⟨.nil⟩
    | step q e hz ih =>
        exact ih.trans ⟨.cons ⟨e, i, q.finish, hz⟩ .nil⟩
  have hconn (i : RimPaintBag) {a b : Fin G.n} (ha : a ∈ bag i) (hb : b ∈ bag i) :
      H.Reachable a b := hlift i (hbagConn i a ha b hb)
  obtain ⟨F, hFconn, hFedge⟩ :=
    PaperFour.Quotient.colour_components G 6 hcrit H hHG p p'
      (hconn .rim hpR hp'R) hpp'
  have hconst (i : RimPaintBag) {a b : Fin G.n} (ha : a ∈ bag i) (hb : b ∈ bag i) :
      F a = F b := hFconn a b (hconn i ha hb)
  have hcross (i : RimPaintBag) {a b : Fin G.n} (ha : a ∉ bag i) (hb : b ∈ bag i)
      (e : G.graph.Adj a b) : F a ≠ F b :=
    (hFedge b a e.symm (fun hr => ha (hstay i hb hr))).symm
  have hyFp : F y ≠ F p := by
    obtain ⟨a, ha, b, hb, e⟩ := hyP
    have hey : a = y := Finset.mem_singleton.mp ha
    rw [hey] at e
    have hne : F y ≠ F b := hcross .rim
      (fun hyR => Finset.disjoint_left.mp hRJ hyR hyJ) (hPR hb) e
    rwa [hconst .rim (hPR hb) hpR] at hne
  have hyFt : F y ≠ F t := by
    obtain ⟨a, ha, b, hb, e⟩ := hhitJK
    have hne : F a ≠ F b := hcross .right
      (fun haK => Finset.disjoint_left.mp hJK ha haK) hb e
    rwa [hconst .left ha hyJ, hconst .right hb htK] at hne
  let tag : RimPaintBag → Fin 6
    | .rim => 1
    | .left => 2
    | .right => 3
    | .first => 0
    | .second => 0
  have hrim (v : Fin G.n) (hv : v ∈ T) : ∃ i : RimPaintBag, v ∈ bag i ∧ g v = tag i := by
    rcases hsplit' v hv with hu | hpv | hey | het
    · rcases Finset.mem_union.mp (hUcover hu) with hx | hz
      · exact ⟨.first, hx, hgU v hu⟩
      · exact ⟨.second, hz, hgU v hu⟩
    · exact ⟨.rim, hPR hpv, (hgP v hpv).1⟩
    · rw [hey]
      exact ⟨.left, hyJ, hgy⟩
    · rw [het]
      exact ⟨.right, htK, hgt⟩
  have hFproper : ∀ a ∉ A, ∀ b ∉ A, G.graph.Adj a b → F a ≠ F b := by
    intro a ha b hb e
    apply hFedge a b e
    intro hr
    rcases hreach hr with he | ⟨i, hai, hbi⟩
    · subst b
      exact hloop a e
    · have haD := hbagD i hai
      have hbD := hbagD i hbi
      obtain ⟨j, haj, hga⟩ := hrim a ((hT a).mpr ⟨ha, hDnotB a haD⟩)
      obtain ⟨k, hbk, hgb⟩ := hrim b ((hT b).mpr ⟨hb, hDnotB b hbD⟩)
      rw [← huniq i j hai haj] at hga
      rw [← huniq i k hbi hbk] at hgb
      exact hg a haD b hbD e (hga.trans hgb.symm)
  have htP : t ∉ P := fun ht => Finset.disjoint_left.mp hPyt ht (by simp)
  have hVcard : (insert t P).card = 3 := by
    first
    | rw [Finset.card_insert_of_notMem htP, hPcard]
    | simp [htP, hPcard]
  have hVsub : insert t P ⊆ T := by
    intro v hv
    rcases Finset.mem_insert.mp hv with he | hpv
    · rwa [he]
    · exact hPT hpv
  have hnoP (r : Fin G.n) (hr : r ∈ U) (hm : F t = F p) : F r ≠ F p := by
    have hru : r ∉ P ∪ {y,t} := fun hv => Finset.disjoint_left.mp hUP hr hv
    have hrP : r ∉ P := fun hv => hru (Finset.mem_union.mpr (Or.inl hv))
    have hrt : r ≠ t := fun he => hru (Finset.mem_union.mpr (Or.inr (by simp [he])))
    have hrv : r ∈ T \ insert t P := Finset.mem_sdiff.mpr ⟨hUT hr, by simp [hrt, hrP]⟩
    obtain ⟨v, hv, e⟩ :=
      PaperFour.TripleDominate.triple_dominates G T hbound (insert t P) hVsub hVcard hind r hrv
    have hrR : r ∉ R := by
      intro h
      apply hrP
      rw [← hRT]
      exact Finset.mem_inter.mpr ⟨h, hUT hr⟩
    have hrK : r ∉ K := by
      rcases Finset.mem_union.mp (hUcover hr) with hx | hz
      · exact fun hk => Finset.disjoint_left.mp hKX hk hx
      · exact fun hk => Finset.disjoint_left.mp hKY hk hz
    rcases Finset.mem_insert.mp hv with he | hvP
    · rw [he] at e
      simpa only [hm] using hcross .right hrK htK e
    · have hne := hcross .rim hrR (hPR hvP) e
      rwa [hconst .rim (hPR hvP) hpR] at hne
  let base : Fin G.n → Fin 6 := if F t = F p then f else g
  let label : Fin 6 → Fin 6 := rimPaintLabel (F p) (F y) (F t) (F x₀)
  have hbaseProper : proper base := by
    by_cases hm : F t = F p
    · simpa [base, hm] using hf
    · simpa [base, hm] using hg
  have hbaseFix (v : Fin G.n) (hv : v ∈ D) (h1 : g v ≠ 1) (h3 : g v ≠ 3) :
      base v = g v := by
    have he : f v = g v := by
      rcases hflip v hv with he | he
      · exact he
      · simpa only [Equiv.swap_apply_of_ne_of_ne h1 h3] using he
    by_cases hm : F t = F p <;> simp [base, hm, he]
  have hbaseR (v : Fin G.n) (hv : v ∈ R) :
      base v = 1 ∨ base v = 4 ∨ (F t = F p ∧ base v = 3) := by
    rcases hgR v hv with h1 | h4
    · by_cases hm : F t = F p
      · rcases hflip v (hRD hv) with he | he
        · exact Or.inl (by simpa [base, hm, h1] using he)
        · exact Or.inr (Or.inr ⟨hm, by simpa [base, hm, h1, Equiv.swap_apply_left] using he⟩)
      · exact Or.inl (by simp [base, hm, h1])
    · exact Or.inr (Or.inl
        ((hbaseFix v (hRD hv) (by rw [h4]; decide) (by rw [h4]; decide)).trans h4))
  have hbaseL3 (v : Fin G.n) (hv : v ∈ L) (h3 : g v = 3) :
      base v = 3 ∨ (F t = F p ∧ base v = 1) := by
    by_cases hm : F t = F p
    · rcases hflip v (hLD hv) with he | he
      · exact Or.inl (by simpa [base, hm, h3] using he)
      · exact Or.inr ⟨hm, by simpa [base, hm, h3, Equiv.swap_apply_right] using he⟩
    · exact Or.inl (by simp [base, hm, h3])
  have hblockCover (S : Finset (Fin G.n)) (hS : S ∈ [X,Y]) : S ⊆ X ∪ Y := by
    have hs : S = X ∨ S = Y := by simpa using hS
    intro v hv
    rcases hs with he | he
    · rw [he] at hv
      exact Finset.mem_union.mpr (Or.inl hv)
    · rw [he] at hv
      exact Finset.mem_union.mpr (Or.inr hv)
  have havoid (S : Finset (Fin G.n)) (hS : S ∈ [X,Y]) (r : Fin G.n) (hr : r ∈ U)
      (hconstS : ∀ a ∈ S, F a = F r) :
      ∀ a ∈ S, ∀ b ∈ R ∪ L, G.graph.Adj a b → base b ≠ 0 ∧ base b ≠ label (F r) := by
    obtain ⟨hn4, hn1, hn2, hn3⟩ := rimPaintLabel_spec (F p) (F y) (F t) (F x₀) (F r)
    intro a ha b hb e
    have haR : a ∉ R := fun haR => hout S hS ha (Finset.mem_union.mpr (Or.inl haR))
    have haJ : ∀ v ∈ S, v ∉ J := by
      intro v hv hj
      rcases Finset.mem_union.mp (hblockCover S hS hv) with hx | hz
      · exact Finset.disjoint_left.mp hJX hj hx
      · exact Finset.disjoint_left.mp hJY hj hz
    have haK : ∀ v ∈ S, v ∉ K := by
      intro v hv hk
      rcases Finset.mem_union.mp (hblockCover S hS hv) with hx | hz
      · exact Finset.disjoint_left.mp hKX hk hx
      · exact Finset.disjoint_left.mp hKY hk hz
    rcases Finset.mem_union.mp hb with hbR | hbL
    · rcases hbaseR b hbR with hc | hc | ⟨hm, hc⟩
      · refine ⟨by rw [hc]; decide, ?_⟩
        intro he
        exact hcross .rim haR hbR e
          ((hconstS a ha).trans ((hn1 (he.symm.trans hc)).trans (hconst .rim hbR hpR).symm))
      · exact ⟨by rw [hc]; decide, fun he => hn4 (he.symm.trans hc)⟩
      · refine ⟨by rw [hc]; decide, ?_⟩
        intro he
        obtain ⟨hrt, hrp⟩ := hn3 (he.symm.trans hc)
        exact hrp (hrt.trans hm)
    · rcases hgL b hbL with hg2 | hg3
      · have hc : base b = 2 :=
          (hbaseFix b (hLD hbL) (by rw [hg2]; decide) (by rw [hg2]; decide)).trans hg2
        refine ⟨by rw [hc]; decide, ?_⟩
        intro he
        obtain ⟨u, hu, v, hv, euv⟩ := (hcontacts S hS).1
          ⟨a, ha, b, Finset.mem_filter.mpr ⟨hbL, hg2⟩, e⟩
        exact hcross .left (haJ u hu) hv euv
          ((hconstS u hu).trans ((hn2 (he.symm.trans hc)).trans (hconst .left hv hyJ).symm))
      · rcases hbaseL3 b hbL hg3 with hc | ⟨hm, hc⟩
        · refine ⟨by rw [hc]; decide, ?_⟩
          intro he
          obtain ⟨u, hu, v, hv, euv⟩ := (hcontacts S hS).2
            ⟨a, ha, b, Finset.mem_filter.mpr ⟨hbL, hg3⟩, e⟩
          exact hcross .right (haK u hu) hv euv
            ((hconstS u hu).trans ((hn3 (he.symm.trans hc)).1.trans
              (hconst .right hv htK).symm))
        · exact ⟨by rw [hc]; decide, fun he => hnoP r hr hm (hn1 (he.symm.trans hc))⟩
  let c₁ := rimPaintSwap X (label (F x₀)) base
  let c := rimPaintSwap Y (label (F z₀)) c₁
  have hc₁ : proper c₁ :=
    rimPaintSwap_proper G.graph D (R ∪ L) X (label (F x₀)) base hbaseProper hXB.2.2.2
      (havoid X (by simp) x₀ hxU (fun _ ha => hconst .first ha hxX))
  have hc : proper c := by
    apply rimPaintSwap_proper G.graph D (R ∪ L) Y (label (F z₀)) c₁ hc₁ hYB.2.2.2
    intro a ha b hb e
    have hbx : b ∉ X := fun hx => hout X (by simp) hx hb
    simpa [c₁, rimPaintSwap, hbx] using
      havoid Y (by simp) z₀ hzU (fun _ hv => hconst .second hv hzY) a ha b hb e
  have hunchanged (i : RimPaintBag) (hi : i ≠ .first) (hj : i ≠ .second)
      {v : Fin G.n} (hv : v ∈ bag i) : c v = base v := by
    have hx : v ∉ X := fun hx => hi (huniq i .first hv hx)
    have hy' : v ∉ Y := fun hy' => hj (huniq i .second hv hy')
    simp [c, c₁, rimPaintSwap, hx, hy']
  have hpaint (v : Fin G.n) (hv : v ∈ T) : c v = label (F v) := by
    rcases hsplit' v hv with hu | hpv | hey | het
    · have h0 := hgU v hu
      have hb : base v = 0 :=
        (hbaseFix v (Finset.mem_union.mpr (Or.inr hv))
          (by rw [h0]; decide) (by rw [h0]; decide)).trans h0
      rcases Finset.mem_union.mp (hUcover hu) with hx | hy'
      · have hn : v ∉ Y := fun hy' => Finset.disjoint_left.mp hXY hx hy'
        rw [hconst .first hx hxX]
        simp [c, c₁, rimPaintSwap, hn, hx, hb, Equiv.swap_apply_left]
      · have hn : v ∉ X := fun hx => Finset.disjoint_left.mp hXY hx hy'
        rw [hconst .second hy' hzY]
        simp [c, c₁, rimPaintSwap, hn, hy', hb, Equiv.swap_apply_left]
    · rw [hunchanged .rim (by intro e; cases e) (by intro e; cases e) (hPR hpv),
        hconst .rim (hPR hpv) hpR]
      obtain ⟨h1, h2⟩ := hgP v hpv
      by_cases hm : F t = F p <;> simp [base, hm, h1, h2, label, rimPaintLabel]
    · rw [hey, hunchanged .left (by intro e; cases e) (by intro e; cases e) hyJ]
      have hb : base y = 2 :=
        (hbaseFix y (Finset.mem_union.mpr (Or.inr hyT))
          (by rw [hgy]; decide) (by rw [hgy]; decide)).trans hgy
      simp [hb, label, rimPaintLabel, hyFp]
    · rw [het, hunchanged .right (by intro e; cases e) (by intro e; cases e) htK]
      by_cases hm : F t = F p
      · simp [base, hm, hft, label, rimPaintLabel]
      · simp [base, hm, hgt, label, rimPaintLabel, hyFt.symm]
  have hvalues (v : Fin G.n) (hv : v ∈ T) :
      F v = F p ∨ F v = F y ∨ F v = F t ∨ F v = F x₀ ∨ F v = F z₀ := by
    rcases hsplit' v hv with hu | hpv | hey | het
    · rcases Finset.mem_union.mp (hUcover hu) with hx | hz
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hconst .first hx hxX))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hconst .second hz hzY))))
    · exact Or.inl (hconst .rim (hPR hpv) hpR)
    · exact Or.inr (Or.inl (congrArg F hey))
    · exact Or.inr (Or.inr (Or.inl (congrArg F het)))
  have hcolour : G.graph.Colorable 6 := by
    apply PaperFour.Glue.partition_glue G 6 A B c F hsep
    · intro a ha b hb e
      exact hc a (hnotBD a ha) b (hnotBD b hb) e
    · exact hFproper
    · intro a ha ha' b hb hb'
      have hat := (hT a).mpr ⟨ha, ha'⟩
      have hbt := (hT b).mpr ⟨hb, hb'⟩
      rw [hpaint a hat, hpaint b hbt]
      exact ⟨rimPaintLabel_inj _ _ _ _ _ _ _ (hvalues a hat) (hvalues b hbt), congrArg label⟩
  first
  | exact hcrit.1 hcolour
  | exact hcrit.2 hcolour
  | exact hcrit.not_colorable hcolour
  | exact hcrit.notColorable hcolour
  | unfold SevenColour.CriticalAt at hcrit
    tauto

end PaperFour.ReversibleRimPartitionPaint

#print axioms PaperFour.ReversibleRimPartitionPaint.reversible_rim_partition_paint
