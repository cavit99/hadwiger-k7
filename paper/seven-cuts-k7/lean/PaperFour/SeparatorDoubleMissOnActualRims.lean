import PaperFour.SeparatorThreeBlocksOnActualRims
import PaperFour.OrderingAlternativesOnActualRims
import PaperFour.SeparatorOptionalArmFamilyAndPaint
import PaperFour.SeparatorTerminalLinkageClose
import PaperFour.SeparatorThreeBlockGateClose

namespace PaperFour.SeparatorDoubleMissOnActualRims
open C21 C21.Graph Finset
open scoped Classical
private theorem walk_support_conn {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {s f : V} (w : G.Walk s f) :
    ∀ a ∈ w.support.toFinset, ∀ b ∈ w.support.toFinset,
      Within G (fun v => v ∈ w.support.toFinset) a b := by
  have hfrom : ∀ {x y : V} (p : G.Walk x y),
      ∀ b ∈ p.support.toFinset, Within G (fun v => v ∈ p.support.toFinset) x b := by
    intro x y p
    induction p with
    | nil =>
      intro b hb
      simp only [SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, mem_singleton] at hb
      subst hb
      exact Within.refl (by simp)
    | @cons x u y hadj p ih =>
      intro b hb
      simp only [SimpleGraph.Walk.support_cons, List.toFinset_cons, mem_insert] at hb
      rcases hb with rfl | hb
      · exact Within.refl (by simp)
      · have hw : Within G (fun v => v ∈ (SimpleGraph.Walk.cons hadj p).support.toFinset) u b :=
          Within.mono (fun v hv => by simp [hv]) (ih b hb)
        have hstep : Within G (fun v => v ∈ (SimpleGraph.Walk.cons hadj p).support.toFinset) x u :=
          Within.step (Within.refl (by simp)) hadj (by simp)
        exact Within.trans hstep hw
  intro a ha b hb
  exact Within.trans (Within.reverse (hfrom w a ha)) (hfrom w b hb)


open PaperFour.SeparatorThreeBlocksOnActualRims
private theorem paths_or_gate (G : Graph) (H' R D E : Finset (Fin G.n))
    (z t : Fin G.n) (l : G.graph.Walk z t)
    (hL_H' : l.support.toFinset ⊆ H' \ R)
    (hDE_H' : D ∪ E ⊆ H' \ (R ∪ l.support.toFinset)) (hDE_disj : Disjoint D E)
    (hD_conn : ∀ a ∈ D, ∀ b ∈ D, Within G.graph (fun w => w ∈ D) a b)
    (hE_conn : ∀ a ∈ E, ∀ b ∈ E, Within G.graph (fun w => w ∈ E) a b)
    (linked : ∀ X Y : Finset (Fin G.n), X ∪ Y ⊆ H' \ R → Disjoint X Y →
      (∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b) →
      (∀ a ∈ Y, ∀ b ∈ Y, Within G.graph (fun w => w ∈ Y) a b) →
      ((z ∈ X ∧ t ∈ X ∧ D ∪ E ⊆ Y) ∨ (z ∈ X ∧ t ∈ Y ∧ D ⊆ X ∧ E ⊆ Y)) → False) :
    ∃ w ∈ l.support.toFinset, ∀ a b : Fin G.n, (a = z ∨ a ∈ E) → (b = t ∨ b ∈ D) →
      ¬ Within G.graph (fun v => v ∈ H' \ R ∧ v ≠ w) a b := by
  classical
  let K₀ := H' \ R
  let W_q := (univ : Finset (Fin G.n ⊕ Bool))
  let A_q : Finset (Fin G.n ⊕ Bool) := {Sum.inl z, Sum.inr true}
  let B_q : Finset (Fin G.n ⊕ Bool) := {Sum.inl t, Sum.inr false}
  have hAq_sub : A_q ⊆ W_q := subset_univ _
  have hBq_sub : B_q ⊆ W_q := subset_univ _
  let Q := PaperFour.SeparatorThreeBlocksOnActualRims.rimQuotient G.graph K₀ D E
  by_cases hcb : C21.Linkage.CutBound Q W_q A_q B_q 2
  · obtain ⟨P, hP⟩ := C21.Linkage.menger_paths Q W_q A_q B_q 2 hAq_sub hBq_sub hcb
    let r0 := P.route 0
    let r1 := P.route 1
    have hs0 : r0.start ∈ A_q := P.source 0
    have hs1 : r1.start ∈ A_q := P.source 1
    have ht0 : r0.finish ∈ B_q := P.target 0
    have ht1 : r1.finish ∈ B_q := P.target 1
    have hne_s : r0.start ≠ r1.start := by
      intro h
      have hv0 : r0.visits r0.start := SimpleGraph.Walk.start_mem_support _
      have hv1 : r1.visits r0.start := h ▸ SimpleGraph.Walk.start_mem_support _
      have := P.exclusive 0 1 r0.start hv0 hv1
      omega
    have hne_t : r0.finish ≠ r1.finish := by
      intro h
      have hv0 : r0.visits r0.finish := SimpleGraph.Walk.end_mem_support _
      have hv1 : r1.visits r0.finish := h ▸ SimpleGraph.Walk.end_mem_support _
      have := P.exclusive 0 1 r0.finish hv0 hv1
      omega
    have hlink_XY : ∃ Xq Yq : Finset (Fin G.n ⊕ Bool), Disjoint Xq Yq ∧
        (∀ a ∈ Xq, ∀ b ∈ Xq, Within Q (fun w => w ∈ Xq) a b) ∧
        (∀ a ∈ Yq, ∀ b ∈ Yq, Within Q (fun w => w ∈ Yq) a b) ∧
        ((Sum.inl z ∈ Xq ∧ Sum.inl t ∈ Xq ∧ Sum.inr false ∈ Yq ∧ Sum.inr true ∈ Yq) ∨
         (Sum.inl z ∈ Xq ∧ Sum.inl t ∈ Yq ∧ Sum.inr false ∈ Xq ∧ Sum.inr true ∈ Yq)) := by
      have hfin_disj : ∀ (rz rE : C21.Linkage.Route Q),
          (∀ x, rz.visits x → rE.visits x → False) →
          rz.start = Sum.inl z → rE.start = Sum.inr true →
          rz.finish ∈ B_q → rE.finish ∈ B_q → rz.finish ≠ rE.finish →
          ∃ Xq Yq : Finset (Fin G.n ⊕ Bool), Disjoint Xq Yq ∧
            (∀ a ∈ Xq, ∀ b ∈ Xq, Within Q (fun w => w ∈ Xq) a b) ∧
            (∀ a ∈ Yq, ∀ b ∈ Yq, Within Q (fun w => w ∈ Yq) a b) ∧
            ((Sum.inl z ∈ Xq ∧ Sum.inl t ∈ Xq ∧ Sum.inr false ∈ Yq ∧ Sum.inr true ∈ Yq) ∨
             (Sum.inl z ∈ Xq ∧ Sum.inl t ∈ Yq ∧ Sum.inr false ∈ Xq ∧ Sum.inr true ∈ Yq)) := by
        intro rz rE hdis_v hsz hsE hfz hfE hne_f
        refine ⟨rz.walk.support.toFinset, rE.walk.support.toFinset, ?_,
          walk_support_conn Q rz.walk, walk_support_conn Q rE.walk, ?_⟩
        · rw [disjoint_left]; intro x hx1 hx2
          exact hdis_v x (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
        · have hz_m : Sum.inl z ∈ rz.walk.support.toFinset := by
            rw [← hsz]; exact List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support _)
          have hE_m : Sum.inr true ∈ rE.walk.support.toFinset := by
            rw [← hsE]; exact List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support _)
          have hf_z : rz.finish ∈ rz.walk.support.toFinset := List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support _)
          have hf_E : rE.finish ∈ rE.walk.support.toFinset := List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support _)
          simp only [B_q, mem_insert, mem_singleton] at hfz hfE
          rcases hfz with h1 | h1 <;> rcases hfE with h2 | h2
          · exact absurd (h1.trans h2.symm) hne_f
          · left; exact ⟨hz_m, h1 ▸ hf_z, h2 ▸ hf_E, hE_m⟩
          · right; exact ⟨hz_m, h2 ▸ hf_E, h1 ▸ hf_z, hE_m⟩
          · exact absurd (h1.trans h2.symm) hne_f
      simp only [A_q, mem_insert, mem_singleton] at hs0 hs1
      rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hne_s
      · exact hfin_disj r0 r1 (fun x hx0 hx1 => by have := P.exclusive 0 1 x hx0 hx1; omega) h0 h1 ht0 ht1 hne_t
      · exact hfin_disj r1 r0 (fun x hx1 hx0 => by have := P.exclusive 1 0 x hx1 hx0; omega) h1 h0 ht1 ht0 hne_t.symm
      · exact absurd (h0.trans h1.symm) hne_s
    rcases hlink_XY with ⟨Xq, Yq, hXY_disj, hXq_conn, hYq_conn, hXY_ends⟩
    exfalso
    let K := K₀
    let X := Xq
    let Y := Yq
    have hXY : Disjoint X Y := hXY_disj
    let conn := fun S : Finset (Fin G.n) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b
    let qconn := fun S : Finset (Fin G.n ⊕ Bool) => ∀ a ∈ S, ∀ b ∈ S, Within Q (fun w => w ∈ S) a b
    let π := rimQuotientMap D E
    let pre := fun S : Finset (Fin G.n ⊕ Bool) => K.filter (fun a => π a ∈ S)
    have hm (S : Finset (Fin G.n ⊕ Bool)) (a : Fin G.n) :
        a ∈ pre S ↔ a ∈ K ∧ π a ∈ S := by
      simp [pre]
    have hpreK (S : Finset (Fin G.n ⊕ Bool)) : pre S ⊆ K := by
      intro a ha
      exact ((hm S a).mp ha).1
    have hDEK : D ∪ E ⊆ K := by
      intro a ha
      obtain ⟨haH, haRL⟩ := Finset.mem_sdiff.mp (hDE_H' ha)
      exact Finset.mem_sdiff.mpr ⟨haH, fun h => haRL (Finset.mem_union.mpr (Or.inl h))⟩
    have hDK : D ⊆ K := by
      intro a ha
      exact hDEK (Finset.mem_union.mpr (Or.inl ha))
    have hEK : E ⊆ K := by
      intro a ha
      exact hDEK (Finset.mem_union.mpr (Or.inr ha))
    have hDpre (S : Finset (Fin G.n ⊕ Bool)) (hs : Sum.inr false ∈ S) :
        D ⊆ pre S := by
      intro a ha
      exact (hm S a).mpr ⟨hDK ha, by simpa [π, rimQuotientMap, ha] using hs⟩
    have hEpre (S : Finset (Fin G.n ⊕ Bool)) (hs : Sum.inr true ∈ S) :
        E ⊆ pre S := by
      intro a ha
      have haD : a ∉ D := fun h => Finset.disjoint_left.mp hDE_disj h ha
      exact (hm S a).mpr ⟨hEK ha, by simpa [π, rimQuotientMap, haD, ha] using hs⟩
    have havoidL (a : Fin G.n) (ha : a ∈ l.support.toFinset) : a ∉ D ∪ E :=
      fun h => (Finset.mem_sdiff.mp (hDE_H' h)).2 (Finset.mem_union.mpr (Or.inr ha))
    have hrim {a : Fin G.n} (ha : a ∈ l.support.toFinset) {S : Finset (Fin G.n ⊕ Bool)}
        (hs : Sum.inl a ∈ S) : a ∈ pre S := by
      have haD : a ∉ D := fun h => havoidL a ha (Finset.mem_union.mpr (Or.inl h))
      have haE : a ∉ E := fun h => havoidL a ha (Finset.mem_union.mpr (Or.inr h))
      exact (hm S a).mpr ⟨hL_H' ha, by simpa [π, rimQuotientMap, haD, haE] using hs⟩
    have hconn (S : Finset (Fin G.n ⊕ Bool)) (hs : qconn S) : conn (pre S) := by
      intro a ha b hb
      obtain ⟨haK, haS⟩ := (hm S a).mp ha
      obtain ⟨hbK, hbS⟩ := (hm S b).mp hb
      have hp := rimQuotient_lift_within G.graph K D E hDK hEK hDE_disj hD_conn hE_conn
        (fun w => w ∈ S) (hs _ haS _ hbS) a b haK hbK rfl rfl
      exact hp.mono (fun w hw => (hm S w).mpr hw)
    have hpreDis : Disjoint (pre X) (pre Y) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact Finset.disjoint_left.mp hXY ((hm X a).mp ha).2 ((hm Y a).mp hb).2

    have hz : z ∈ l.support.toFinset := by simp
    have ht : t ∈ l.support.toFinset := by simp
    apply linked (pre X) (pre Y) (union_subset (hpreK X) (hpreK Y)) hpreDis (hconn X hXq_conn) (hconn Y hYq_conn)
    rcases hXY_ends with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
    · exact Or.inl ⟨hrim hz a, hrim ht b, union_subset (hDpre Y c) (hEpre Y d)⟩
    · exact Or.inr ⟨hrim hz a, hrim ht b, hDpre X c, hEpre Y d⟩
  · simp only [C21.Linkage.CutBound, not_forall, not_le] at hcb
    rcases hcb with ⟨L_cut, R_cut, hCut, hcard_lt⟩
    have hgate_ex : ∃ g_q : Fin G.n ⊕ Bool, L_cut ∩ R_cut ⊆ {g_q} := by
      by_cases hne : (L_cut ∩ R_cut).Nonempty
      · rcases hne with ⟨g_q, hgq⟩
        have hcard1 : (L_cut ∩ R_cut).card = 1 := by
          have : 0 < (L_cut ∩ R_cut).card := card_pos.mpr ⟨g_q, hgq⟩
          omega
        rcases card_eq_one.mp hcard1 with ⟨g', hg'⟩
        exact ⟨g', by rw [hg']⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        exact ⟨Sum.inl z, by rw [hne]; exact empty_subset _⟩
    rcases hgate_ex with ⟨g_q, hcut_sub⟩
    have hgate_q : ∀ x y : Fin G.n ⊕ Bool,
        (x = Sum.inl z ∨ x = Sum.inr true) → (y = Sum.inl t ∨ y = Sum.inr false) →
        ¬ Within Q (fun w => w ≠ g_q) x y := by
      intro x y hx hy hw
      have hxL : x ∈ L_cut := hCut.source (by rcases hx with rfl | rfl <;> simp [A_q])
      have hyR : y ∈ R_cut := hCut.target (by rcases hy with rfl | rfl <;> simp [B_q])
      have hx_ne : x ≠ g_q := hw.start
      have hx_notR : x ∉ R_cut := fun hxR => hx_ne (by simpa using hcut_sub (mem_inter.mpr ⟨hxL, hxR⟩))
      have hy_notR : y ∈ L_cut ∧ y ∉ R_cut := by
        clear hy hyR
        induction hw with
        | refl _ => exact ⟨hxL, hx_notR⟩
        | @step u v _ hadj hv_ne ih =>
          rcases ih with ⟨huL, hu_notR⟩
          have hvW : v ∈ W_q := mem_univ _
          rw [← hCut.cover] at hvW
          have hvL : v ∈ L_cut := by
            rcases mem_union.mp hvW with hvL | hvR
            · exact hvL
            · by_cases hvL' : v ∈ L_cut; · exact hvL'
              · exact absurd hadj (hCut.noCross u huL hu_notR v hvR hvL')
          have hv_notR : v ∉ R_cut := fun hvR => hv_ne (by simpa using hcut_sub (mem_inter.mpr ⟨hvL, hvR⟩))
          exact ⟨hvL, hv_notR⟩
      exact hy_notR.2 hyR
    obtain ⟨w, hwL, hgw, hgate⟩ :=
      PaperFour.SeparatorThreeBlocksOnActualRims.rimQuotient_gate_on_rim
        G H' R D E z t l hL_H' hDE_H' hDE_disj g_q hgate_q
    exact ⟨w, hwL, hgate⟩

private theorem blocks (G : Graph) (H T U R L : Finset (Fin G.n)) (f : Fin G.n → Fin 6)
    (hu : U ⊆ H \ (R ∪ L)) (hut : U ⊆ T) (hrest : ∀ x ∈ T, x ∉ R ∪ L → x ∈ U)
    (h0 : ∀ a ∈ U, f a = 0) (hl : ∀ x ∈ L, f x = 2 ∨ f x = 3)
    (hthree : ∀ a b, a ∈ U → b ∈ U → a ≠ b →
      ¬ Within G.graph (fun x => x ∈ H \ (R ∪ L)) a b) :
    let conn := fun S : Finset (Fin G.n) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun x => x ∈ S) a b
    let touch := fun S S' : Finset (Fin G.n) => ∃ a ∈ S, ∃ b ∈ S', G.graph.Adj a b
    ∃ C : Fin G.n → Finset (Fin G.n),
      (∀ a ∈ U, C a ∩ T = {a} ∧ C a ⊆ H \ (R ∪ L) ∧ conn (C a) ∧
        (∀ x ∈ C a, ∀ y ∈ H, y ∉ C a → G.graph.Adj x y → y ∈ R ∪ L)) ∧
      (∀ a ∈ U, ∀ b ∈ U, a ≠ b → G.Separated (C a) (C b)) ∧
      (∀ a ∈ U, 
        (∃ K : Finset (Fin G.n), a ∈ K ∧ K ⊆ C a ∧ conn K ∧ (∀ w ∈ K, f w = 0 ∨ f w = 1) ∧ touch K R) ∨
        ∀ y ∈ R, ¬ Within G.graph (fun w => w ∈ H ∧ (f w = 0 ∨ f w = 1)) a y) := by
  intro conn touch
  let N := H \ (R ∪ L)
  let C := fun a => N.filter (fun x => Within G.graph (fun w => w ∈ N) a x)
  have mem (a x : Fin G.n) : x ∈ C a ↔ Within G.graph (fun w => w ∈ N) a x :=
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨h.finish,h⟩⟩
  have connect (a : Fin G.n) : conn (C a) := by
    intro x hx y hy
    have aux (v) (hv : v ∈ C a) : Within G.graph (fun w => w ∈ C a) a v :=
      ((mem a v).mp hv).inComponent.mono (fun w hw => (mem a w).mpr hw)
    exact (aux x hx).reverse.trans (aux y hy)
  refine ⟨C,?_,?_,?_⟩
  · intro a ha
    refine ⟨?_,filter_subset _ _,connect a,?_⟩
    · ext x
      rw [mem_inter,mem_singleton,mem]
      constructor
      · rintro ⟨h,ht⟩
        exact (Classical.byContradiction fun ne => hthree a x ha (hrest x ht (mem_sdiff.mp h.finish).2) (Ne.symm ne) h)
      · rintro rfl
        exact ⟨.refl (hu ha),hut ha⟩
    · intro x hx y hy hn e
      by_contra ho
      exact hn ((mem a y).mpr (.step ((mem a x).mp hx) e (mem_sdiff.mpr ⟨hy,ho⟩)))
  · intro a ha b hb ne
    constructor
    · apply disjoint_left.mpr
      intro x hx hy
      exact hthree a b ha hb ne (((mem a x).mp hx).trans ((mem b x).mp hy).reverse)
    · intro x hx y hy e
      have h := (mem b y).mp hy
      exact hthree a b ha hb ne ((((mem a x).mp hx).step e h.finish).trans h.reverse)
  · intro a ha
    let P := fun x => x ∈ H ∧ (f x = 0 ∨ f x = 1)
    let K := H.filter (fun x => Within G.graph (fun w => P w ∧ w ∉ R) a x)
    have km (x) : x ∈ K ↔ Within G.graph (fun w => P w ∧ w ∉ R) a x :=
      ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨h.finish.1.1,h⟩⟩
    have ka : a ∈ K := (km a).mpr (.refl ⟨⟨(mem_sdiff.mp (hu ha)).1,Or.inl (h0 a ha)⟩,
      fun h => (mem_sdiff.mp (hu ha)).2 (mem_union_left _ h)⟩)
    by_cases h : touch K R
    · left
      refine ⟨K,ka,?_,?_,fun x hx => ((km x).mp hx).finish.1.2,h⟩
      · intro x hx
        apply (mem a x).mpr
        apply ((km x).mp hx).mono
        rintro y ⟨⟨hy,hf⟩,hr⟩
        refine mem_sdiff.mpr ⟨hy,?_⟩
        intro ho
        have he := hl y ((mem_union.mp ho).resolve_left hr)
        rcases he with he | he <;> rcases hf with hf | hf <;> omega
      · intro x hx y hy
        have aux (v) (hv : v ∈ K) : Within G.graph (fun w => w ∈ K) a v :=
          ((km v).mp hv).inComponent.mono (fun w hw => (km w).mpr hw)
        exact (aux x hx).reverse.trans (aux y hy)
    · right
      intro y hy path
      have reach : ∀ {v}, Within G.graph P a v → v ∈ K := by
        intro v hv
        induction hv with
        | refl => exact ka
        | @step x y _ e hp ih =>
          exact (km y).mpr (.step ((km x).mp ih) e ⟨hp,fun hr => h ⟨x,ih,y,hr,e⟩⟩)
      exact ((km y).mp (reach path)).finish.2 hy
theorem separator_double_miss_on_actual_rims : ∀ (G : Graph) (T A B U R S : Finset (Fin G.n)) (p q z t : Fin G.n) (l : G.graph.Walk z t) (f : Fin G.n → Fin 6), let H := A ∪ T; let L := l.support.toFinset; SevenColour.CriticalAt 6 G → A.Nonempty → B.Nonempty → G.Separated A B → (∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B) → [p,q,z,t].Nodup → T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} → U.card = 3 → (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → l.IsPath → R ∪ S ⊆ H → L ⊆ H \ R → R ∩ T = {p,q} → L ∩ T = {z,t} → (∀ a b : Fin G.n, a ∈ R → b ∈ R → Within G.graph (fun (w : Fin G.n) => w ∈ R) a b) → Within G.graph (fun (w : Fin G.n) => w ∈ S) p q → (G.graph.Adj z p ∨ G.graph.Adj z q) → (G.graph.Adj t p ∨ G.graph.Adj t q) → ¬ G.graph.Adj z t → (∀ a b : Fin G.n, a ∈ H → b ∈ H → G.graph.Adj a b → f a ≠ f b) → (∀ u : Fin G.n, u ∈ U → f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → (∀ w : Fin G.n, w ∈ R → f w = 1 ∨ f w = 4) → (∀ w : Fin G.n, w ∈ S → f w = 1 ∨ f w = 5) → (∀ w : Fin G.n, w ∈ L → f w = 2 ∨ f w = 3) → ∃ a u v : Fin G.n, (a = z ∨ a = t) ∧ u ∈ U ∧ v ∈ U ∧ u ≠ v ∧ ¬ G.graph.Adj a u ∧ ¬ G.graph.Adj a v := by
  intro G T A B U R S p q z t l f H L hcrit hA hB hAB hT hnodup hTU hdisj hcard hind hl hRS hLR hRT hLT hconnR hconnS hzR htR hzt hf hfU hp hq hz ht hfR hfS hfL
  by_contra hno
  have hR : R ⊆ H := subset_trans subset_union_left hRS
  have hS : S ⊆ H := subset_trans subset_union_right hRS
  have hord := PaperFour.OrderingAlternativesOnActualRims.ordering_alternatives_on_actual_rims
    G T A B U R S p q z t l f hcrit hA hB hAB hT hnodup hTU hdisj hcard hind
    hf ⟨hp, hq, hz, ht⟩ hfU hzR hzt (Or.inl htR) hl hRS hLR hRT hLT hconnR hconnS hfR hfS hfL
  rcases hord with ⟨halt, hmisses⟩
  rcases hmisses htR with ⟨u₀, v₀, hu₀U, hv₀U, huv₀, hnzu₀, hntv₀⟩
  have hU3 : ∃ c ∈ U, c ≠ u₀ ∧ c ≠ v₀ ∧ U = {u₀, v₀, c} := by
    have hsub : {u₀, v₀} ⊆ U := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have hcard2 : ({u₀, v₀} : Finset (Fin G.n)).card = 2 := card_pair huv₀
    have hsdiff : (U \ {u₀, v₀}).card = 1 := by rw [card_sdiff, inter_eq_left.mpr hsub, hcard, hcard2]
    rcases card_eq_one.mp hsdiff with ⟨c, hc⟩
    have hcU : c ∈ U := (mem_sdiff.mp (by rw [hc]; exact mem_singleton_self c)).1
    have hcne : c ∉ ({u₀, v₀} : Finset (Fin G.n)) :=
      (mem_sdiff.mp (by rw [hc]; exact mem_singleton_self c)).2
    simp only [mem_insert, mem_singleton, not_or] at hcne
    refine ⟨c, hcU, hcne.1, hcne.2, ?_⟩
    ext x; simp only [mem_insert, mem_singleton]
    constructor
    · intro hx
      by_cases hxu : x = u₀; · exact Or.inl hxu
      · by_cases hxv : x = v₀; · exact Or.inr (Or.inl hxv)
        · right; right
          have : x ∈ U \ {u₀, v₀} := mem_sdiff.mpr ⟨hx, by simp [hxu, hxv]⟩
          rw [hc, mem_singleton] at this; exact this
    · rintro (rfl | rfl | rfl) <;> assumption
  rcases hU3 with ⟨c, hcU, hcu₀, hcv₀, hUeq⟩
  have hnzu₀' : ¬ G.graph.Adj z u₀ := fun h => hnzu₀ h.symm
  have hntv₀' : ¬ G.graph.Adj t v₀ := fun h => hntv₀ h.symm
  have hzv₀ : G.graph.Adj z v₀ := by
    by_contra h; exact hno ⟨z, u₀, v₀, Or.inl rfl, hu₀U, hv₀U, huv₀, hnzu₀', h⟩
  have hzc : G.graph.Adj z c := by
    by_contra h; exact hno ⟨z, u₀, c, Or.inl rfl, hu₀U, hcU, hcu₀.symm, hnzu₀', h⟩
  have htu₀ : G.graph.Adj t u₀ := by
    by_contra h; exact hno ⟨t, u₀, v₀, Or.inr rfl, hu₀U, hv₀U, huv₀, h, hntv₀'⟩
  have htc : G.graph.Adj t c := by
    by_contra h; exact hno ⟨t, c, v₀, Or.inr rfl, hcU, hv₀U, hcv₀, h, hntv₀'⟩
  have hpqW : {p, q, z, t} ⊆ T := by rw [hTU]; exact subset_union_right
  have hpT : p ∈ T := hpqW (by simp)
  have hqT : q ∈ T := hpqW (by simp)
  have hzT : z ∈ T := hpqW (by simp)
  have htT : t ∈ T := hpqW (by simp)
  have hu₀T : u₀ ∈ T := by rw [hTU]; exact mem_union_left _ hu₀U
  have hv₀T : v₀ ∈ T := by rw [hTU]; exact mem_union_left _ hv₀U
  have hcT : c ∈ T := by rw [hTU]; exact mem_union_left _ hcU
  have hnodup' := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup'
  rcases hnodup' with ⟨⟨hpq, hpz, hpt⟩, ⟨hqz, hqt⟩, hzt_ne, _⟩
  have hpaint : ∀ a : Fin G.n → Fin 6, (∀ u ∈ U, a u ∈ ({0, 4, 5} : Finset (Fin 6))) →
      ∃ g : Fin G.n → Fin 6, (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → g x ≠ g y) ∧
        (g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ g t = 3) ∧ (∀ u ∈ U, g u = a u) := by
    rcases halt with ⟨I, J, hI, hJ, hIJ, hIJU, _, b, c_col, hBb, hBc, hmodeb, hfixc, hIb, hJc, _⟩ | ⟨hp1, _⟩
    · exfalso
      have hcIJ : c ∈ I ∪ J := by rw [hIJU]; exact hcU
      rcases mem_union.mp hcIJ with hcI | hcJ
      · have hbc : b c = 2 := (hIb c hcI).1
        have hbz : b z = 2 := by
          rcases hmodeb with ⟨_, _, hbz, _⟩ | ⟨⟨_, _, hbz, _⟩, _⟩ <;> exact hbz
        exact hBb z c (mem_union_right B hzT) (mem_union_right B hcT) hzc (by rw [hbz, hbc])
      · have hcc : c_col c = 3 := (hJc c hcJ).1
        have hct : c_col t = 3 := hfixc.2.2.2
        exact hBc t c (mem_union_right B htT) (mem_union_right B hcT) htc (by rw [hct, hcc])
    · intro a ha
      rcases hp1 a ha with ⟨g, hg, hfg, hga, _⟩
      exact ⟨g, fun x hx y hy => hg x y hx hy, hfg, hga⟩
  have h3blocks := PaperFour.SeparatorThreeBlocksOnActualRims.separator_three_blocks_on_actual_rims
    G T A B U R p q z t l f hcrit hA hB hAB hT hnodup hTU hdisj hcard hind hl hR hLR hRT hLT hconnR hzR htR hf hfU hp hq hz ht hfR hfL
  have hU_sub : U ⊆ H \ (R ∪ L) := by
    intro u hu
    have huT : u ∈ T := by rw [hTU]; exact mem_union_left _ hu
    have huH : u ∈ H := mem_union_right _ huT
    refine mem_sdiff.mpr ⟨huH, ?_⟩
    intro hur
    rcases mem_union.mp hur with huR | huL
    · have : u ∈ R ∩ T := mem_inter.mpr ⟨huR, huT⟩
      rw [hRT] at this
      have hne := disjoint_left.mp hdisj hu
      simp only [mem_insert, mem_singleton] at this hne
      rcases this with rfl | rfl <;> simp at hne
    · have : u ∈ L ∩ T := mem_inter.mpr ⟨huL, huT⟩
      rw [hLT] at this
      have hne := disjoint_left.mp hdisj hu
      simp only [mem_insert, mem_singleton] at this hne
      rcases this with rfl | rfl <;> simp at hne
  have hut : U ⊆ T := by rw [hTU]; exact subset_union_left
  have hrest : ∀ x ∈ T, x ∉ R ∪ L → x ∈ U := by
    intro x hx hn
    rcases mem_union.mp (hTU ▸ hx : x ∈ U ∪ {p,q,z,t}) with h | h
    · exact h
    · exfalso
      apply hn
      simp only [mem_insert, mem_singleton] at h
      rcases h with h | h | h | h
      · exact mem_union_left _ (mem_inter.mp (show x ∈ R ∩ T by rw [hRT,h]; simp)).1
      · exact mem_union_left _ (mem_inter.mp (show x ∈ R ∩ T by rw [hRT,h]; simp)).1
      · exact mem_union_right _ (mem_inter.mp (show x ∈ L ∩ T by rw [hLT,h]; simp)).1
      · exact mem_union_right _ (mem_inter.mp (show x ∈ L ∩ T by rw [hLT,h]; simp)).1
  obtain ⟨C,hspec,hsep,harms⟩ := blocks G H T U R L f hU_sub hut hrest hfU hfL h3blocks
  obtain ⟨M,K,hM,hMc,hK,hKcol,hKR,uniq,paint1⟩ :=
    SeparatorOptionalArmFamilyAndPaint.separator_optional_arm_family_and_paint G H T U R L p q z t c C f
      hnodup hTU hdisj hcard hcU hind (union_subset hR (hLR.trans sdiff_subset)) hRT hLT
      (fun x hx y hy => hf x y hx hy) ⟨hp,hq,hz,ht⟩ hfU hfR hfL
      (fun a ha => ⟨(hspec a ha).1,(hspec a ha).2.1,(hspec a ha).2.2.2⟩)
      hsep (fun a ha _ => harms a ha)
  have hMD : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → Disjoint (M a) (M b) := by
    intro a ha b hb ne
    exact Disjoint.mono (hM a ha).2.1 (hM b hb).2.1 (hsep a ha b hb ne).1
  have hsub (a) (ha : a ∈ U) : M a ⊆ H \ (R ∪ L) := (hM a ha).2.1.trans (hspec a ha).2.1
  have hL' : L ⊆ (H \ M c) \ R := by
    intro x hx
    obtain ⟨hh,hr⟩ := mem_sdiff.mp (hLR hx)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hh,fun hm =>
      (mem_sdiff.mp (hsub c hcU hm)).2 (mem_union_right _ hx)⟩,hr⟩
  have hsub' (a) (ha : a ∈ U) (ne : a ≠ c) : M a ⊆ (H \ M c) \ (R ∪ L) := by
    intro x hx
    obtain ⟨hh,hr⟩ := mem_sdiff.mp (hsub a ha hx)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hh,disjoint_left.mp (hMD a ha c hcU ne) hx⟩,hr⟩
  have htch (a) (h : G.graph.Adj a p ∨ G.graph.Adj a q) :
      ∃ x ∈ ({a} : Finset (Fin G.n)), ∃ y ∈ ({p,q} : Finset (Fin G.n)), G.graph.Adj x y := by
    rcases h with h | h
    · exact ⟨a,by simp,p,by simp,h⟩
    · exact ⟨a,by simp,q,by simp,h⟩
  have hnod : [p,q,z,t,u₀,v₀,c].Nodup := by
    change ([p,q,z,t] ++ [u₀,v₀,c]).Nodup
    apply List.nodup_append.mpr
    refine ⟨hnodup, by simp [huv₀,hcu₀.symm,hcv₀.symm],?_⟩
    rintro x hx y hy rfl
    apply disjoint_left.mp hdisj (show x ∈ U by rw [hUeq]; simpa using hy)
    simpa using hx
  have hT7 : T = {p,q,z,t,u₀,v₀,c} := by rw [hTU,hUeq,union_comm]; ext x; simp only [mem_union,mem_insert,mem_singleton,or_assoc]
  have hpnt : ∀ b : Fin G.n → Fin 6, (∀ a ∈ U, b a ≠ 1 ∧ b a ≠ 2 ∧ b a ≠ 3) →
      ∃ g : Fin G.n → Fin 6, (∀ x ∈ H, ∀ y ∈ H, G.graph.Adj x y → g x ≠ g y) ∧
        (g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ g t = 3) ∧ (∀ u ∈ U, g u = b u) := by
    intro b hb
    apply hpaint b
    intro a ha
    have := hb a ha
    simp only [mem_insert,mem_singleton]
    omega
  have hr := fun a (ha : a ∈ R) b (hb : b ∈ R) => hconnR a b ha hb
  have hlink : ∀ X Y : Finset (Fin G.n), X ∪ Y ⊆ (H \ M c) \ R → Disjoint X Y →
      (∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b) →
      (∀ a ∈ Y, ∀ b ∈ Y, Within G.graph (fun w => w ∈ Y) a b) →
      ((z ∈ X ∧ t ∈ X ∧ M u₀ ∪ M v₀ ⊆ Y) ∨ (z ∈ X ∧ t ∈ Y ∧ M u₀ ⊆ X ∧ M v₀ ⊆ Y)) → False := by
    intro X Y sub d cx cy link
    have sub' : X ∪ Y ⊆ H \ (R ∪ M c) := by
      intro a ha
      simpa only [mem_sdiff,mem_union,not_or,and_assoc,and_left_comm,and_comm] using sub ha
    have spec (a) (ha : a ∈ U) := And.intro (hM a ha).2.2.1 (And.intro (hsub a ha) (hM a ha).2.2.2)
    rw [hUeq] at spec hMD hpnt paint1 uniq
    exact SeparatorTerminalLinkageClose.separator_terminal_linkage_close
      G T A B R L X Y p q z t u₀ v₀ c M hcrit hAB hT hnod hT7 hR hLR hRT hLT hr
      (walk_support_conn G.graph l) (htch z hzR) (htch t htR) htu₀.symm hzv₀.symm hzc.symm htc.symm
      spec hMD sub' d cx cy link hpnt paint1 uniq
  obtain ⟨w,hw,gate⟩ := paths_or_gate G (H \ M c) R (M u₀) (M v₀) z t l hL'
    (union_subset (hsub' u₀ hu₀U hcu₀.symm) (hsub' v₀ hv₀U hcv₀.symm))
    (hMD u₀ hu₀U v₀ hv₀U huv₀) (hM u₀ hu₀U).2.2.2 (hM v₀ hv₀U).2.2.2 hlink
  have avoid (a b) (ha : a = z ∨ a ∈ M v₀) (hb : b = t ∨ b ∈ M u₀) :
      ¬ Within G.graph (fun x => x ∈ H ∧ x ∉ R ∧ x ∉ insert c K ∧ x ≠ w) a b := by
    intro path
    apply gate a b ha hb
    apply path.mono
    rintro x ⟨hx,hxr,hxc,hxw⟩
    exact ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,by rw [hMc]; exact hxc⟩,hxr⟩,hxw⟩
  have mv := (hM v₀ hv₀U).1
  have mu := (hM u₀ hu₀U).1
  rcases hfL w hw with hw2 | hw3
  · rw [hUeq] at hspec hsep hfU hpnt
    exact SeparatorThreeBlockGateClose.separator_three_block_gate_close
      G T A B R K p q z t u₀ v₀ c w C l f hcrit hAB hT hnod hT7 hl hR hLR hRT hLT hr
      hspec hsep (fun a ha b hb => hf a b ha hb) ⟨hp,hq,hz,ht⟩ hfU hfR hfL
      (htch z hzR) (htch t htR) htu₀.symm hzv₀.symm hzc.symm htc.symm hw hw2 hK hKcol hKR
      (avoid v₀ t (Or.inr mv) (Or.inl rfl)) hpnt
  · let f' : Fin G.n → Fin 6 := Equiv.swap (2 : Fin 6) 3 ∘ f
    let l' : G.graph.Walk t z := l.reverse
    have hnodup_tz : [p, q, t, z].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨hpq, hpt, hpz⟩, ⟨hqt, hqz⟩, Ne.symm hzt_ne, not_false, List.nodup_nil⟩
    have hTU_tz : T = U ∪ {p, q, t, z} := by
      rw [hTU]; congr 1; ext x; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
    have hdisj_tz : Disjoint U {p, q, t, z} := by
      rw [disjoint_left]; intro x hx; have := disjoint_left.mp hdisj hx
      simp only [mem_insert, mem_singleton, not_or] at this ⊢
      exact ⟨this.1, this.2.1, this.2.2.2, this.2.2.1⟩
    have hL_rev : l'.support.toFinset = L := by simp [l', L]
    have hLT_tz : l'.support.toFinset ∩ T = {t, z} := by
      rw [hL_rev, hLT]; ext x; simp [or_comm]
    have hf' : ∀ a b : Fin G.n, a ∈ A ∪ T → b ∈ A ∪ T → G.graph.Adj a b → f' a ≠ f' b := by
      intro a b ha hb hab heq; exact hf a b ha hb hab (Equiv.injective _ heq)
    have hf'U : ∀ u ∈ U, f' u = 0 := by
      intro u hu; simp [f', hfU u hu] <;> decide
    have hf'p : f' p = 1 := by simp [f', hp] <;> decide
    have hf'q : f' q = 1 := by simp [f', hq] <;> decide
    have hf't : f' t = 2 := by simp [f', ht]
    have hf'z : f' z = 3 := by simp [f', hz]
    have hf'R : ∀ v ∈ R, f' v = 1 ∨ f' v = 4 := by
      intro v hv; rcases hfR v hv with h | h <;> simp [f', h] <;> decide
    have hf'L : ∀ v ∈ l'.support.toFinset, f' v = 2 ∨ f' v = 3 := by
      intro v hv; rw [hL_rev] at hv
      rcases hfL v hv with h | h <;> simp [f', h]
    have heq : U = {v₀,u₀,c} := by rw [hUeq,insert_comm]
    have hn : [p,q,t,z,v₀,u₀,c].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hnod ⊢
      grind
    have ht7 : T = {p,q,t,z,v₀,u₀,c} := by rw [hTU_tz,heq,union_comm]; ext x; simp only [mem_union,mem_insert,mem_singleton,or_assoc]
    have hk' : ∀ x ∈ K, f' x = 0 ∨ f' x = 1 := by
      intro x hx
      rcases hKcol x hx with e|e <;> simp [f',e] <;> decide
    rw [heq] at hspec hsep hf'U hpnt
    refine SeparatorThreeBlockGateClose.separator_three_block_gate_close
      G T A B R K p q t z v₀ u₀ c w C l' f' hcrit hAB hT hn ht7 hl.reverse hR
      (by rw [hL_rev]; exact hLR) hRT hLT_tz hr ?_ hsep (fun a ha b hb => hf' a b ha hb)
      ⟨hf'p,hf'q,hf't,hf'z⟩ hf'U hf'R hf'L (htch t htR) (htch z hzR)
      hzv₀.symm htu₀.symm htc.symm hzc.symm (by rw [hL_rev]; exact hw) (by simp [f',hw3])
      hK hk' hKR (fun path => avoid z u₀ (Or.inl rfl) (Or.inr mu) path.reverse) ?_
    · dsimp only
      rw [hL_rev]
      exact hspec
    · intro b hb
      obtain ⟨g,hg,⟨gp,gq,gz,gt⟩,gu⟩ := hpnt b hb
      refine ⟨Equiv.swap (2 : Fin 6) 3 ∘ g,fun a ha d hd e he => hg a ha d hd e
        ((Equiv.swap (2 : Fin 6) 3).injective he),?_,?_⟩
      · simp [gp,gq,gz,gt,Equiv.swap_apply_def]
      · intro a ha
        exact (Equiv.swap_apply_of_ne_of_ne (by rw [gu a ha]; exact (hb a ha).2.1)
          (by rw [gu a ha]; exact (hb a ha).2.2)).trans (gu a ha)

end PaperFour.SeparatorDoubleMissOnActualRims

#print axioms PaperFour.SeparatorDoubleMissOnActualRims.separator_double_miss_on_actual_rims
