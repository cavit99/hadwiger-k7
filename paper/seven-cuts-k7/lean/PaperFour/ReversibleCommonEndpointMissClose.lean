import PaperFour.ReversibleRimPartitionPaint
import PaperFour.WalkNodup
import PaperFour.TripleDominate

namespace PaperFour.ReversibleCommonEndpointMissClose
open C21 C21.Graph Finset
open scoped Classical
private theorem miss_close_conn_insert {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {S : Finset V} {a b : V} (hb : b ∈ S)
    (e : H.Adj a b)
    (hS : ∀ x ∈ S, ∀ z ∈ S, Within H (fun v => v ∈ S) x z) :
    ∀ x ∈ insert a S, ∀ z ∈ insert a S,
      Within H (fun v => v ∈ insert a S) x z := by
  have reach : ∀ z ∈ insert a S, Within H (fun v => v ∈ insert a S) b z := by
    intro z hz
    rcases mem_insert.mp hz with hza | hzS
    · rw [hza]
      exact (Within.refl (mem_insert_of_mem hb)).step e.symm (mem_insert_self a S)
    · exact (hS b hb z hzS).mono (fun _ hv => mem_insert_of_mem hv)
  intro x hx z hz
  exact (reach x hx).reverse.trans (reach z hz)

private theorem miss_close_support_conn {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {s t : V} (w : H.Walk s t) :
    s ∈ w.support.toFinset ∧ t ∈ w.support.toFinset ∧
      (∀ x ∈ w.support.toFinset, ∀ z ∈ w.support.toFinset,
        Within H (fun v => v ∈ w.support.toFinset) x z) := by
  induction w with
  | nil =>
      refine ⟨by simp [SimpleGraph.Walk.support], by simp [SimpleGraph.Walk.support], ?_⟩
      intro x hx z hz
      simp [SimpleGraph.Walk.support] at hx hz
      rw [hx, hz]
      exact .refl (by simp [SimpleGraph.Walk.support])
  | @cons u v r e q ih =>
      simp only [SimpleGraph.Walk.support, List.toFinset_cons]
      exact ⟨mem_insert_self u _, mem_insert_of_mem ih.2.1,
        miss_close_conn_insert ih.1 e ih.2.2⟩

private theorem miss_close_split {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {s t : V} (w : H.Walk s t) (hw : w.support.Nodup)
    (a b : V) (ha : a ∈ w.support.toFinset) (hb : b ∈ w.support.toFinset) (hab : a ≠ b) :
    ∃ J K : Finset V, s ∈ J ∧ t ∈ K ∧ Disjoint J K ∧ J ∪ K = w.support.toFinset ∧
      (∀ x ∈ J, ∀ z ∈ J, Within H (fun v => v ∈ J) x z) ∧
      (∀ x ∈ K, ∀ z ∈ K, Within H (fun v => v ∈ K) x z) ∧
      (∃ x ∈ J, ∃ z ∈ K, H.Adj x z) ∧
      ((a ∈ J ∧ b ∈ K) ∨ (b ∈ J ∧ a ∈ K)) := by
  induction w with
  | nil =>
      simp [SimpleGraph.Walk.support] at ha hb
      exact (hab (ha.trans hb.symm)).elim
  | @cons u v r e q ih =>
      have hn : u ∉ q.support ∧ q.support.Nodup := by
        simpa only [SimpleGraph.Walk.support, List.nodup_cons] using hw
      have huq : u ∉ q.support.toFinset := by simpa using hn.1
      simp only [SimpleGraph.Walk.support, List.toFinset_cons] at ha hb ⊢
      by_cases hhead : a = u ∨ b = u
      · obtain ⟨hv, hr, hq⟩ := miss_close_support_conn q
        refine ⟨{u}, q.support.toFinset, by simp, hr, ?_, ?_, ?_, hq,
          ⟨u, by simp, v, hv, e⟩, ?_⟩
        · apply Finset.disjoint_left.mpr
          intro x hx hxq
          have hxu : x = u := by simpa using hx
          rw [hxu] at hxq
          exact huq hxq
        · ext x
          simp
        · intro x hx z hz
          simp at hx hz
          rw [hx, hz]
          exact .refl (by simp)
        · rcases hhead with hau | hbu
          · exact Or.inl ⟨by simpa using hau,
              (mem_insert.mp hb).resolve_left (fun h => hab (hau.trans h.symm))⟩
          · exact Or.inr ⟨by simpa using hbu,
              (mem_insert.mp ha).resolve_left (fun h => hab (h.trans hbu.symm))⟩
      · have haq := (mem_insert.mp ha).resolve_left (fun h => hhead (Or.inl h))
        have hbq := (mem_insert.mp hb).resolve_left (fun h => hhead (Or.inr h))
        obtain ⟨J, K, hv, hr, hd, hcov, hJ, hK, ⟨x, hx, z, hz, exz⟩, hs⟩ :=
          ih hn.2 haq hbq
        refine ⟨insert u J, K, mem_insert_self u J, hr, ?_, ?_,
          miss_close_conn_insert hv e hJ, hK, ⟨x, mem_insert_of_mem hx, z, hz, exz⟩, ?_⟩
        · apply Finset.disjoint_left.mpr
          intro c hc hcK
          rcases mem_insert.mp hc with hcu | hcJ
          · rw [hcu] at hcK
            apply huq
            rw [← hcov]
            exact mem_union.mpr (Or.inr hcK)
          · exact Finset.disjoint_left.mp hd hcJ hcK
        · rw [← hcov]
          ext c
          simp only [mem_insert, mem_union, or_assoc]
        · rcases hs with ⟨haJ, hbK⟩ | ⟨hbJ, haK⟩
          · exact Or.inl ⟨mem_insert_of_mem haJ, hbK⟩
          · exact Or.inr ⟨mem_insert_of_mem hbJ, haK⟩

theorem reversible_common_endpoint_miss_close : ∀ (G : Graph) (T A B U P R X Y : Finset (Fin G.n)) (y t : Fin G.n) (l : G.graph.Walk y t) (f g : Fin G.n → Fin 6), let D := A ∪ T; let L := l.support.toFinset; let conn := fun (S : Finset (Fin G.n)) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun v => v ∈ S) a b; let proper := fun (c : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → c a ≠ c b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) → T = U ∪ P ∪ {y,t} → Disjoint U (P ∪ {y,t}) → Disjoint P {y,t} → y ≠ t → U.card = 3 → P.card = 2 → G.graph.IsIndepSet (↑(insert t P) : Set (Fin G.n)) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → (∃ p ∈ P, G.graph.Adj y p) → proper f → proper g → (∀ u ∈ U, g u = 0) → (∀ p ∈ P, g p = 1 ∧ f p = 1) → g y = 2 → g t = 3 → f t = 1 → (∀ v ∈ D, f v = g v ∨ f v = Equiv.swap (1 : Fin 6) 3 (g v)) → l.IsPath → R ⊆ D → L ⊆ D → R ∩ T = P → L ∩ T = {y,t} → Disjoint R L → conn R → (∀ v ∈ R, g v = 1 ∨ g v = 4) → (∀ v ∈ L, g v = 2 ∨ g v = 3) → Disjoint X Y → U ⊆ X ∪ Y → (∀ S ∈ [X,Y], S ⊆ D \ (R ∪ L) ∧ (S ∩ U).Nonempty ∧ conn S ∧ (∀ a ∈ S, ∀ b ∈ D \ (R ∪ L), G.graph.Adj a b → b ∈ S)) → (∀ x ∈ X, ¬ G.graph.Adj x y ∧ ¬ G.graph.Adj x t) → False := by
  classical
  intro G T A B U P R X Y y t l f g
  dsimp only
  intro hcrit hsep hT hpart hUP hPyt hyt hUc hPc hInd hMax hyp hf hg hUg hPg
    hgy hgt hft hswap hpath hRD hLD hRT hLT hRL hconnR hgR hgL hXY hUxy hdata hmiss
  let D := A ∪ T
  let L := l.support.toFinset
  let hit := fun S W : Finset (Fin G.n) => ∃ a ∈ S, ∃ b ∈ W, G.graph.Adj a b
  let contact := fun v => ∃ x ∈ X, G.graph.Adj x v
  have hUT : U ⊆ T := by
    intro v hv
    rw [hpart]
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hv)))
  have hUI : G.graph.IsIndepSet (↑U : Set (Fin G.n)) := by
    intro a ha b hb _ e
    change a ∈ U at ha
    change b ∈ U at hb
    exact hg a (mem_union.mpr (Or.inr (hUT ha))) b (mem_union.mpr (Or.inr (hUT hb))) e
      ((hUg a ha).trans (hUg b hb).symm)
  have hyMiss : ¬ contact y := by
    rintro ⟨x, hx, e⟩
    exact (hmiss x hx).1 e
  have htMiss : ¬ contact t := by
    rintro ⟨x, hx, e⟩
    exact (hmiss x hx).2 e
  have hYend : ∀ s ∈ ({y,t} : Finset (Fin G.n)), ∃ v ∈ Y, G.graph.Adj v s := by
    intro s hs
    have hsT : s ∈ T := by
      rw [hpart]
      exact mem_union.mpr (Or.inr hs)
    have hsU : s ∉ U := fun hu =>
      Finset.disjoint_left.mp hUP hu (mem_union.mpr (Or.inr hs))
    obtain ⟨v, hv, e⟩ := PaperFour.TripleDominate.triple_dominates
      G T hMax U hUT hUc hUI s (mem_sdiff.mpr ⟨hsT, hsU⟩)
    refine ⟨v, ?_, e.symm⟩
    rcases mem_union.mp (hUxy hv) with hvX | hvY
    · exfalso
      have hc : contact s := ⟨v, hvX, e.symm⟩
      rcases (show s = y ∨ s = t by simpa using hs) with he | he
      · rw [he] at hc
        exact hyMiss hc
      · rw [he] at hc
        exact htMiss hc
    · exact hvY
  obtain ⟨vy, hvy, ey⟩ := hYend y (by simp)
  obtain ⟨vt, hvt, et⟩ := hYend t (by simp)
  obtain ⟨p, hp, ep⟩ := hyp
  have hyP : hit {y} P := ⟨y, by simp, p, hp, ep⟩
  have hbound : ∀ S ⊆ L, S ⊆ D \ (R ∪ X ∪ Y) := by
    have hout : ∀ S ∈ [X,Y], ∀ v ∈ L, v ∉ S := by
      intro S hS v hvL hvS
      exact (mem_sdiff.mp ((hdata S hS).1 hvS)).2 (mem_union.mpr (Or.inr hvL))
    intro S hS v hvS
    have hvL := hS hvS
    refine mem_sdiff.mpr ⟨hLD hvL, ?_⟩
    simp only [mem_union, not_or]
    exact ⟨⟨fun hvR => Finset.disjoint_left.mp hRL hvR hvL,
      hout X (by simp) v hvL⟩, hout Y (by simp) v hvL⟩
  have hn : l.support.Nodup := by
    first
    | exact hpath
    | exact hpath.nodup_support
    | exact SimpleGraph.Walk.isPath_def.mp hpath
    | exact?
  have close : ∀ a ∈ L, ∀ b ∈ L, a ≠ b →
      (∀ J K : Finset (Fin G.n), y ∈ J → t ∈ K → Disjoint J K →
        ((a ∈ J ∧ b ∈ K) ∨ (b ∈ J ∧ a ∈ K)) →
        (hit X ({v ∈ L | g v = 2}) → hit X J) ∧
        (hit X ({v ∈ L | g v = 3}) → hit X K)) → False := by
    intro a ha b hb hab hx
    obtain ⟨J, K, hyJ, htK, hd, hcov, hJ, hK, hJK, hs⟩ :=
      miss_close_split l hn a b ha hb hab
    have hJL : J ⊆ L := by
      intro v hv
      change v ∈ l.support.toFinset
      rw [← hcov]
      exact mem_union.mpr (Or.inl hv)
    have hKL : K ⊆ L := by
      intro v hv
      change v ∈ l.support.toFinset
      rw [← hcov]
      exact mem_union.mpr (Or.inr hv)
    refine PaperFour.ReversibleRimPartitionPaint.reversible_rim_partition_paint
      G T A B U P R L X Y J K y t f g hcrit hsep hT hpart hUP hPyt hyt
      hUc hPc hInd hMax hyP hf hg hUg hPg hgy hgt hft hswap hRD hLD hRT hLT
      hRL hconnR hgR hgL hXY hUxy hdata (hbound J hJL) (hbound K hKL)
      hyJ htK hd hJ hK hJK ?_
    intro S hS
    rcases (show S = X ∨ S = Y by simpa using hS) with he | he
    · rw [he]
      exact hx J K hyJ htK hd hs
    · rw [he]
      exact ⟨fun _ => ⟨vy, hvy, y, hyJ, ey⟩, fun _ => ⟨vt, hvt, t, htK, et⟩⟩
  have use_contact : ∀ {W : Finset (Fin G.n)} {v}, v ∈ W → contact v → hit X W := by
    intro W v hv
    rintro ⟨x, hx, e⟩
    exact ⟨x, hx, v, hv, e⟩
  obtain ⟨hyL, htL, _⟩ := miss_close_support_conn l
  by_cases htwo : ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ contact a ∧ contact b
  · obtain ⟨a, ha, b, hb, hab, hca, hcb⟩ := htwo
    refine close a ha b hb hab ?_
    intro J K _ _ _ hs
    rcases hs with ⟨haJ, hbK⟩ | ⟨hbJ, haK⟩
    · exact ⟨fun _ => use_contact haJ hca, fun _ => use_contact hbK hcb⟩
    · exact ⟨fun _ => use_contact hbJ hcb, fun _ => use_contact haK hca⟩
  by_cases hone : ∃ a ∈ L, contact a
  · obtain ⟨a, ha, hca⟩ := hone
    have hay : a ≠ y := fun he => hyMiss (by simpa only [he] using hca)
    have hat : a ≠ t := fun he => htMiss (by simpa only [he] using hca)
    have hcolour : ∀ i : Fin 6, hit X ({v ∈ L | g v = i}) → g a = i := by
      intro i
      rintro ⟨x, hx, b, hb, e⟩
      obtain ⟨hbL, hbi⟩ := mem_filter.mp hb
      by_cases hab : a = b
      · simpa only [hab] using hbi
      · exact (htwo ⟨a, ha, b, hbL, hab, hca, ⟨x, hx, e⟩⟩).elim
    have h23 : (2 : Fin 6) ≠ 3 := by decide
    rcases hgL a ha with h2 | h3
    · refine close a ha t htL hat ?_
      intro J K _ htK hd hs
      have haJ : a ∈ J := by
        rcases hs with ⟨haJ, _⟩ | ⟨htJ, _⟩
        · exact haJ
        · exact (Finset.disjoint_left.mp hd htJ htK).elim
      exact ⟨fun _ => use_contact haJ hca,
        fun hc => (h23 (h2.symm.trans (hcolour 3 hc))).elim⟩
    · refine close y hyL a ha hay.symm ?_
      intro J K hyJ _ hd hs
      have haK : a ∈ K := by
        rcases hs with ⟨_, haK⟩ | ⟨_, hyK⟩
        · exact haK
        · exact (Finset.disjoint_left.mp hd hyJ hyK).elim
      exact ⟨fun hc => (h23 ((hcolour 2 hc).symm.trans h3)).elim,
        fun _ => use_contact haK hca⟩
  · have hnone : ∀ i : Fin 6, ¬ hit X ({v ∈ L | g v = i}) := by
      intro i
      rintro ⟨x, hx, b, hb, e⟩
      exact hone ⟨b, (mem_filter.mp hb).1, ⟨x, hx, e⟩⟩
    exact close y hyL t htL hyt (fun _ _ _ _ _ _ =>
      ⟨fun h => (hnone 2 h).elim, fun h => (hnone 3 h).elim⟩)

end PaperFour.ReversibleCommonEndpointMissClose

#print axioms PaperFour.ReversibleCommonEndpointMissClose.reversible_common_endpoint_miss_close
