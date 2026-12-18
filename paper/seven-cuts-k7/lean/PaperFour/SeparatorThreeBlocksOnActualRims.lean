import PaperFour.OrderingTwoBlockPartitionOnActualRoute
import PaperFour.SeparatorTwoBlockLinkedMinorClose
import PaperFour.StableSeparatorGatePaint
import PaperFour.ArmPacking
import PaperFour.WalkNodup

namespace PaperFour.SeparatorThreeBlocksOnActualRims
open C21 C21.Graph Finset
open scoped Classical
theorem residual_two_blocks (G : Graph)
    (T A B U R : Finset (Fin G.n)) (p q z t : Fin G.n)
    (l : G.graph.Walk z t) (f : Fin G.n → Fin 6)
    (hcrit : SevenColour.CriticalAt 6 G)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : G.Separated A B)
    (hT : ∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hnodup : [p, q, z, t].Nodup)
    (hTU : T = U ∪ {p, q, z, t}) (hdisj : Disjoint U {p, q, z, t})
    (hcard : U.card = 3)
    (hind : ∀ I : Finset (Fin G.n), I ⊆ T →
      G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (hl : l.IsPath) (hR : R ⊆ A ∪ T)
    (hLR : l.support.toFinset ⊆ (A ∪ T) \ R)
    (hRT : R ∩ T = {p, q}) (hLT : l.support.toFinset ∩ T = {z, t})
    (hconnR : ∀ a b : Fin G.n, a ∈ R → b ∈ R →
      Within G.graph (fun w => w ∈ R) a b)
    (hzR : G.graph.Adj z p ∨ G.graph.Adj z q)
    (htR : G.graph.Adj t p ∨ G.graph.Adj t q)
    (hf : ∀ a b : Fin G.n, a ∈ A ∪ T → b ∈ A ∪ T →
      G.graph.Adj a b → f a ≠ f b)
    (hfU : ∀ u : Fin G.n, u ∈ U → f u = 0)
    (hp : f p = 1) (hq : f q = 1) (hz : f z = 2) (ht : f t = 3)
    (hfR : ∀ w : Fin G.n, w ∈ R → f w = 1 ∨ f w = 4)
    (hfL : ∀ w : Fin G.n, w ∈ l.support.toFinset → f w = 2 ∨ f w = 3)
    (u v : Fin G.n) (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v)
    (huvPath : Within G.graph (fun w => w ∈ (A ∪ T) \ (R ∪ l.support.toFinset)) u v) :
    let H := A ∪ T
    let L := l.support.toFinset
    ∃ D E : Finset (Fin G.n),
      U ⊆ D ∪ E ∧ (D ∩ U).Nonempty ∧ (E ∩ U).Nonempty ∧
      D ∪ E ⊆ H \ (R ∪ L) ∧ G.Separated D E ∧
      (∀ a b : Fin G.n, a ∈ D → b ∈ D → Within G.graph (fun w => w ∈ D) a b) ∧
      (∀ a b : Fin G.n, a ∈ E → b ∈ E → Within G.graph (fun w => w ∈ E) a b) ∧
      (∀ a ∈ D, ¬ G.graph.Adj a z) ∧ (∀ a ∈ E, ¬ G.graph.Adj a t) ∧
      (∃ a ∈ D, G.graph.Adj a t) ∧ (∃ a ∈ E, G.graph.Adj a z) ∧
      (∀ F ∈ [D, E], ∀ a ∈ F, ∀ b ∈ H, b ∉ F → G.graph.Adj a b → b ∈ R ∪ L) := by
  classical
  intro H L
  let Q := H \ (R ∪ L)
  let C := fun i : Fin G.n => Q.filter (fun w => Within G.graph (fun a => a ∈ Q) i w)
  let S := fun i : Fin G.n => (H \ L).filter (fun w =>
    Within G.graph (fun a => a ∈ H \ L ∧ (f a = 0 ∨ f a = 2 ∨ f a = 3)) i w)
  have hmem (i w : Fin G.n) : w ∈ C i ↔ Within G.graph (fun a => a ∈ Q) i w := by
    change w ∈ Q.filter (fun b => Within G.graph (fun a => a ∈ Q) i b) ↔ _
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨h.finish, h⟩⟩
  have heq {i j : Fin G.n} (h : Within G.graph (fun a => a ∈ Q) i j) :
      C i = C j := by
    ext w
    rw [hmem i w, hmem j w]
    exact ⟨h.reverse.trans, h.trans⟩
  have hsmall : (U.image C).card ≤ 2 := by
    have hsame : C u = C v := heq huvPath
    have hsub : U.image C ⊆ (U.erase v).image C := by
      intro F hF
      obtain ⟨w, hw, hwF⟩ := Finset.mem_image.mp hF
      apply Finset.mem_image.mpr
      by_cases hwv : w = v
      · rw [hwv] at hwF
        exact ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩, hsame.trans hwF⟩
      · exact ⟨w, Finset.mem_erase.mpr ⟨hwv, hw⟩, hwF⟩
    calc
      (U.image C).card ≤ ((U.erase v).image C).card := Finset.card_le_card hsub
      _ ≤ (U.erase v).card := Finset.card_image_le
      _ = 2 := by rw [Finset.card_erase_of_mem hv, hcard]
  have havoid : R ⊆ H \ (L ∪ U.biUnion S) := by
    intro w hw
    refine Finset.mem_sdiff.mpr ⟨hR hw, ?_⟩
    intro hb
    rcases Finset.mem_union.mp hb with hwL | hwS
    · exact (Finset.mem_sdiff.mp (hLR hwL)).2 hw
    · obtain ⟨i, _, hiw⟩ := Finset.mem_biUnion.mp hwS
      have hpath : Within G.graph
          (fun a => a ∈ H \ L ∧ (f a = 0 ∨ f a = 2 ∨ f a = 3)) i w :=
        (Finset.mem_filter.mp hiw).2
      have hcol : ∀ c : Fin 6, (c = 1 ∨ c = 4) →
          (c = 0 ∨ c = 2 ∨ c = 3) → False := by decide
      exact hcol (f w) (hfR w hw) hpath.finish.2
  have htouch (w : Fin G.n) (hw : G.graph.Adj w p ∨ G.graph.Adj w q) :
      ∃ a b, a ∈ ({w} : Finset (Fin G.n)) ∧
        b ∈ ({p, q} : Finset (Fin G.n)) ∧ G.graph.Adj a b := by
    rcases hw with h | h
    · exact ⟨w, p, by simp, by simp, h⟩
    · exact ⟨w, q, by simp, by simp, h⟩
  obtain ⟨i, j, hi, hj, hne, hcover, hnz, hnt, hit, hjz, _⟩ :=
    PaperFour.OrderingTwoBlockPartitionOnActualRoute.ordering_two_block_partition_on_actual_route
      G T A B U R R p q z t l f hcrit hA hB hAB hT hnodup hTU hdisj
      hcard hind hl hR hLR hRT hLT hconnR havoid hRT hconnR
      (htouch z hzR) (Or.inl (htouch t htR)) hf ⟨hp, hq, hz, ht⟩ hfU hfR hfL
      (Or.inl rfl) hsmall
  change C i ≠ C j at hne
  change U ⊆ C i ∪ C j at hcover
  have hself (a : Fin G.n) (ha : a ∈ U) : a ∈ C a := by
    apply (hmem a a).mpr
    apply Within.refl
    rcases Finset.mem_union.mp (hcover ha) with h | h
    · exact ((hmem i a).mp h).finish
    · exact ((hmem j a).mp h).finish
  have hinternal (k : Fin G.n) {b : Fin G.n}
      (h : Within G.graph (fun a => a ∈ Q) k b) :
      Within G.graph (fun a => a ∈ C k) k b := by
    induction h with
    | refl hk => exact .refl ((hmem k k).mpr (.refl hk))
    | step path e hb ih => exact .step ih e ((hmem k _).mpr (.step path e hb))
  have hconn (k a b : Fin G.n) (ha : a ∈ C k) (hb : b ∈ C k) :
      Within G.graph (fun w => w ∈ C k) a b :=
    (hinternal k ((hmem k a).mp ha)).reverse.trans (hinternal k ((hmem k b).mp hb))
  have hclosed (k a b : Fin G.n) (ha : a ∈ C k) (hb : b ∈ H)
      (hout : b ∉ C k) (e : G.graph.Adj a b) : b ∈ R ∪ L := by
    by_contra h
    have hbQ : b ∈ Q := Finset.mem_sdiff.mpr ⟨hb, h⟩
    exact hout ((hmem k b).mpr (.step ((hmem k a).mp ha) e hbQ))
  refine ⟨C i, C j, hcover, ⟨i, Finset.mem_inter.mpr ⟨hself i hi, hi⟩⟩,
    ⟨j, Finset.mem_inter.mpr ⟨hself j hj, hj⟩⟩, ?_, ?_, hconn i, hconn j,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact ((hmem i w).mp h).finish
    · exact ((hmem j w).mp h).finish
  · refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro a ha hb
      exact hne (heq (((hmem i a).mp ha).trans ((hmem j a).mp hb).reverse))
    · intro a ha b hb e
      have h := (hmem j b).mp hb
      exact hne (heq ((((hmem i a).mp ha).step e h.finish).trans h.reverse))
  · intro a ha e
    exact hnz ⟨a, z, ha, by simp, e⟩
  · intro a ha e
    exact hnt ⟨a, t, ha, by simp, e⟩
  · obtain ⟨a, b, ha, hb, e⟩ := hit
    have hbt : b = t := Finset.mem_singleton.mp hb
    rw [hbt] at e
    exact ⟨a, ha, e⟩
  · obtain ⟨a, b, ha, hb, e⟩ := hjz
    have hbz : b = z := Finset.mem_singleton.mp hb
    rw [hbz] at e
    exact ⟨a, ha, e⟩
  · intro F hF a ha b hb hout e
    have hcases : F = C i ∨ F = C j := by simpa using hF
    rcases hcases with h | h
    · rw [h] at ha hout
      exact hclosed i a b ha hb hout e
    · rw [h] at ha hout
      exact hclosed j a b ha hb hout e
private theorem within_rim_support (G : Graph) {z t : Fin G.n}
    (l : G.graph.Walk z t) :
    Within G.graph (fun w => w ∈ l.support.toFinset) z t := by
  classical
  induction l with
  | nil => exact .refl (by simp)
  | cons e l ih =>
      have hsub : l.support.toFinset ⊆ (SimpleGraph.Walk.cons e l).support.toFinset := by
        intro w hw
        apply List.mem_toFinset.mpr
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons.mpr (Or.inr (List.mem_toFinset.mp hw))
      refine (Within.step (Within.refl ?_) e (hsub ih.start)).trans ?_
      · simp [SimpleGraph.Walk.support_cons]
      · exact ih.mono (fun _ hw => hsub hw)

theorem crossed_linkage_on_rim (G : Graph)
    (H R D E X Y : Finset (Fin G.n)) (z t : Fin G.n) (l : G.graph.Walk z t)
    (hLR : l.support.toFinset ⊆ H \ R)
    (hLDE : Disjoint l.support.toFinset (D ∪ E))
    (hXY : X ∪ Y ⊆ H \ R) (hdis : Disjoint X Y)
    (havoid : Disjoint (X ∪ Y) (D ∪ E))
    (hconnX : ∀ a b : Fin G.n, a ∈ X → b ∈ X →
      Within G.graph (fun w => w ∈ X) a b)
    (hzX : z ∈ X) (htY : t ∈ Y) :
    ∃ X' : Finset (Fin G.n),
      X ⊆ X' ∧ X' ∪ Y ⊆ H \ R ∧ Disjoint X' Y ∧
      Disjoint (X' ∪ Y) (D ∪ E) ∧
      (∀ a b : Fin G.n, a ∈ X' → b ∈ X' →
        Within G.graph (fun w => w ∈ X') a b) ∧
      (∃ a ∈ X', ∃ b ∈ Y, G.graph.Adj a b) := by
  classical
  let L := l.support.toFinset
  let K := (X ∪ L) \ Y
  let X' := K.filter (fun b => Within G.graph (fun w => w ∈ K) z b)
  have hmem (b : Fin G.n) : b ∈ X' ↔ Within G.graph (fun w => w ∈ K) z b := by
    change b ∈ K.filter (fun a => Within G.graph (fun w => w ∈ K) z a) ↔ _
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨h.finish, h⟩⟩
  have hXX' : X ⊆ X' := by
    intro b hb
    apply (hmem b).mpr
    apply (hconnX z b hzX hb).mono
    intro w hw
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_union.mpr (Or.inl hw), Finset.disjoint_left.mp hdis hw⟩
  have hcover : X' ∪ Y ⊆ (X ∪ Y) ∪ L := by
    intro b hb
    rcases Finset.mem_union.mp hb with hX' | hY
    · have hK := ((hmem b).mp hX').finish
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hK).1 with hX | hL
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hX)))
      · exact Finset.mem_union.mpr (Or.inr hL)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hY)))
  have hinternal {b : Fin G.n} (h : Within G.graph (fun w => w ∈ K) z b) :
      Within G.graph (fun w => w ∈ X') z b := by
    induction h with
    | refl hz => exact .refl ((hmem z).mpr (.refl hz))
    | step path e hb ih => exact .step ih e ((hmem _).mpr (.step path e hb))
  refine ⟨X', hXX', ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_union.mp (hcover hb) with h | h
    · exact hXY h
    · exact hLR h
  · apply Finset.disjoint_left.mpr
    intro b hb
    exact (Finset.mem_sdiff.mp ((hmem b).mp hb).finish).2
  · apply Finset.disjoint_left.mpr
    intro b hb
    rcases Finset.mem_union.mp (hcover hb) with h | h
    · exact Finset.disjoint_left.mp havoid h
    · exact Finset.disjoint_left.mp hLDE h
  · intro a b ha hb
    exact (hinternal ((hmem a).mp ha)).reverse.trans (hinternal ((hmem b).mp hb))
  · by_contra hnone
    have hstay {b : Fin G.n} (h : Within G.graph (fun w => w ∈ L) z b) : b ∈ X' := by
      induction h with
      | refl _ => exact hXX' hzX
      | step path e hb ih =>
          apply (hmem _).mpr
          refine .step ((hmem _).mp ih) e
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hb), ?_⟩)
          intro hbY
          exact hnone ⟨_, ih, _, hbY, e⟩
    have htK := ((hmem t).mp (hstay (within_rim_support G l))).finish
    exact (Finset.mem_sdiff.mp htK).2 htY
private theorem linked_union_connected (G : Graph) (X Y : Finset (Fin G.n))
    (hX : ∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b)
    (hY : ∀ a ∈ Y, ∀ b ∈ Y, Within G.graph (fun w => w ∈ Y) a b)
    (hXY : ∃ x ∈ X, ∃ y ∈ Y, G.graph.Adj x y) :
    ∀ a ∈ X ∪ Y, ∀ b ∈ X ∪ Y, Within G.graph (fun w => w ∈ X ∪ Y) a b := by
  obtain ⟨x, hx, y, hy, e⟩ := hXY
  have hleft (a b : Fin G.n) (ha : a ∈ X) (hb : b ∈ X) :
      Within G.graph (fun w => w ∈ X ∪ Y) a b :=
    (hX a ha b hb).mono (fun _ hw => Finset.mem_union.mpr (Or.inl hw))
  have hright (a b : Fin G.n) (ha : a ∈ Y) (hb : b ∈ Y) :
      Within G.graph (fun w => w ∈ X ∪ Y) a b :=
    (hY a ha b hb).mono (fun _ hw => Finset.mem_union.mpr (Or.inr hw))
  have hcross (a b : Fin G.n) (ha : a ∈ X) (hb : b ∈ Y) :
      Within G.graph (fun w => w ∈ X ∪ Y) a b :=
    ((hleft a x ha hx).step e (Finset.mem_union.mpr (Or.inr hy))).trans (hright y b hy hb)
  intro a ha b hb
  rcases Finset.mem_union.mp ha with ha | ha
  · rcases Finset.mem_union.mp hb with hb | hb
    · exact hleft a b ha hb
    · exact hcross a b ha hb
  · rcases Finset.mem_union.mp hb with hb | hb
    · exact (hcross b a hb ha).reverse
    · exact hright a b ha hb

theorem lift_rim_linkage (G : Graph) (H R D E : Finset (Fin G.n))
    (z t : Fin G.n) (l : G.graph.Walk z t)
    (hL : l.support.toFinset ⊆ H \ R)
    (hDE : D ∪ E ⊆ H \ (R ∪ l.support.toFinset)) :
    let conn := fun S : Finset (Fin G.n) =>
      ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b
    let touch := fun S F : Finset (Fin G.n) => ∃ a ∈ S, ∃ b ∈ F, G.graph.Adj a b
    conn D → conn E →
    ∀ X Y : Finset (Fin G.n), X ∪ Y ⊆ H \ R →
      Disjoint X Y → Disjoint (X ∪ Y) (D ∪ E) → conn X → conn Y →
      (z ∈ X ∧ t ∈ X ∧ touch Y D ∧ touch Y E ∨
        z ∈ X ∧ t ∈ Y ∧ touch X D ∧ touch Y E) →
      ∃ X' Y' : Finset (Fin G.n),
        X' ∪ Y' ⊆ H \ R ∧ Disjoint X' Y' ∧ conn X' ∧ conn Y' ∧
        (z ∈ X' ∧ t ∈ X' ∧ D ∪ E ⊆ Y' ∨
          z ∈ X' ∧ t ∈ Y' ∧ Disjoint (X' ∪ Y') (D ∪ E) ∧
            touch X' Y' ∧ touch X' D ∧ touch Y' E) := by
  classical
  intro conn touch hD hE X Y hXY hdis havoid hX hY hlink
  rcases hlink with ⟨hz, ht, hYD, hYE⟩ | ⟨hz, ht, hXD, hYE⟩
  · have hYDE : touch (Y ∪ D) E := by
      obtain ⟨a, ha, b, hb, e⟩ := hYE
      exact ⟨a, Finset.mem_union.mpr (Or.inl ha), b, hb, e⟩
    have hconn : conn ((Y ∪ D) ∪ E) :=
      linked_union_connected G (Y ∪ D) E
        (linked_union_connected G Y D hY hD hYD) hE hYDE
    have hDER : D ∪ E ⊆ H \ R := by
      intro a ha
      obtain ⟨haH, haRL⟩ := Finset.mem_sdiff.mp (hDE ha)
      exact Finset.mem_sdiff.mpr ⟨haH, fun haR => haRL (Finset.mem_union.mpr (Or.inl haR))⟩
    refine ⟨X, (Y ∪ D) ∪ E, ?_, ?_, hX, hconn, Or.inl ⟨hz, ht, ?_⟩⟩
    · simpa only [Finset.union_assoc] using Finset.union_subset hXY hDER
    · apply Finset.disjoint_left.mpr
      intro a ha hb
      simp only [Finset.mem_union] at hb
      have haXY : a ∈ X ∪ Y := Finset.mem_union.mpr (Or.inl ha)
      rcases hb with (hb | hb) | hb
      · exact Finset.disjoint_left.mp hdis ha hb
      · exact Finset.disjoint_left.mp havoid haXY (Finset.mem_union.mpr (Or.inl hb))
      · exact Finset.disjoint_left.mp havoid haXY (Finset.mem_union.mpr (Or.inr hb))
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ha)))
      · exact Finset.mem_union.mpr (Or.inr ha)
  · have hLDE : Disjoint l.support.toFinset (D ∪ E) := by
      apply Finset.disjoint_left.mpr
      intro a haL haDE
      exact (Finset.mem_sdiff.mp (hDE haDE)).2 (Finset.mem_union.mpr (Or.inr haL))
    obtain ⟨X', hXX', hXY', hdis', havoid', hX', htouch⟩ :=
      crossed_linkage_on_rim G H R D E X Y z t l hL hLDE hXY hdis havoid
        (fun a b ha hb => hX a ha b hb) hz ht
    have hX'D : touch X' D := by
      obtain ⟨a, ha, b, hb, e⟩ := hXD
      exact ⟨a, hXX' ha, b, hb, e⟩
    exact ⟨X', Y, hXY', hdis', (fun a ha b hb => hX' a b ha hb), hY,
      Or.inr ⟨hXX' hz, ht, havoid', htouch, hX'D, hYE⟩⟩
noncomputable def rimQuotientMap {V : Type*} (D E : Finset V) (a : V) :
    V ⊕ Bool := by
  classical
  exact if a ∈ D then Sum.inr false else if a ∈ E then Sum.inr true else Sum.inl a

def rimQuotient {V : Type*} (G : SimpleGraph V) (K D E : Finset V) :
    SimpleGraph (V ⊕ Bool) where
  Adj x y := x ≠ y ∧ ∃ a ∈ K, ∃ b ∈ K,
    rimQuotientMap D E a = x ∧ rimQuotientMap D E b = y ∧ G.Adj a b
  symm := by
    constructor
    intro x y h
    obtain ⟨hne, a, ha, b, hb, hax, hby, e⟩ := h
    exact ⟨Ne.symm hne, b, hb, a, ha, hby, hax, e.symm⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl
theorem rimQuotient_project_within {V : Type*} (G : SimpleGraph V)
    (K D E : Finset V) (P : V ⊕ Bool → Prop) {a b : V}
    (h : Within G (fun w => w ∈ K ∧ P (rimQuotientMap D E w)) a b) :
    Within (rimQuotient G K D E) P (rimQuotientMap D E a) (rimQuotientMap D E b) := by
  classical
  let π := rimQuotientMap D E
  have hedge {x y : V} (hx : x ∈ K ∧ P (π x)) (hy : y ∈ K ∧ P (π y))
      (e : G.Adj x y) : Within (rimQuotient G K D E) P (π x) (π y) := by
    by_cases heq : π x = π y
    · rw [heq]
      exact .refl hy.2
    · have hxy : (rimQuotient G K D E).Adj (π x) (π y) :=
        ⟨heq, x, hx.1, y, hy.1, rfl, rfl, e⟩
      exact .step (.refl hx.2) hxy hy.2
  induction h with
  | refl hx => exact .refl hx.2
  | step path e hy ih => exact ih.trans (hedge path.finish hy e)

theorem rimQuotient_gate_on_rim (G : Graph)
    (H R D E : Finset (Fin G.n)) (z t : Fin G.n) (l : G.graph.Walk z t)
    (hL : l.support.toFinset ⊆ H \ R)
    (hDE : D ∪ E ⊆ H \ (R ∪ l.support.toFinset)) (hdis : Disjoint D E)
    (g : Fin G.n ⊕ Bool)
    (hgate : ∀ x y : Fin G.n ⊕ Bool,
      (x = Sum.inl z ∨ x = Sum.inr true) → (y = Sum.inl t ∨ y = Sum.inr false) →
      ¬ Within (rimQuotient G.graph (H \ R) D E) (fun w => w ≠ g) x y) :
    ∃ w ∈ l.support.toFinset, g = Sum.inl w ∧
      ∀ a b : Fin G.n, (a = z ∨ a ∈ E) → (b = t ∨ b ∈ D) →
        ¬ Within G.graph (fun v => v ∈ H \ R ∧ v ≠ w) a b := by
  classical
  let L := l.support.toFinset
  let π := rimQuotientMap D E
  have hmap (a : Fin G.n) (ha : a ∈ L) : π a = Sum.inl a := by
    have hnot : a ∉ D ∪ E := fun h =>
      (Finset.mem_sdiff.mp (hDE h)).2 (Finset.mem_union.mpr (Or.inr ha))
    have haD : a ∉ D := fun h => hnot (Finset.mem_union.mpr (Or.inl h))
    have haE : a ∉ E := fun h => hnot (Finset.mem_union.mpr (Or.inr h))
    simp [π, rimQuotientMap, haD, haE]
  have hzt := within_rim_support G l
  have hz : π z = Sum.inl z := hmap z hzt.start
  have ht : π t = Sum.inl t := hmap t hzt.finish
  have hloc : ∃ w ∈ L, g = Sum.inl w := by
    by_contra hn
    have hpath : Within G.graph (fun a => a ∈ H \ R ∧ π a ≠ g) z t :=
      hzt.mono (fun a ha => ⟨hL ha, fun he => hn ⟨a, ha, he.symm.trans (hmap a ha)⟩⟩)
    have hq : Within (rimQuotient G.graph (H \ R) D E) (fun v => v ≠ g) (π z) (π t) :=
      rimQuotient_project_within G.graph (H \ R) D E (fun v => v ≠ g) hpath
    rw [hz, ht] at hq
    exact hgate _ _ (Or.inl rfl) (Or.inl rfl) hq
  obtain ⟨w, hw, hgw⟩ := hloc
  refine ⟨w, hw, hgw, ?_⟩
  intro a b ha hb hp
  have hleft : π a = Sum.inl z ∨ π a = Sum.inr true := by
    rcases ha with haz | haE
    · rw [haz]
      exact Or.inl hz
    · have haD : a ∉ D := fun h => Finset.disjoint_left.mp hdis h haE
      exact Or.inr (by simp [π, rimQuotientMap, haD, haE])
  have hright : π b = Sum.inl t ∨ π b = Sum.inr false := by
    rcases hb with hbt | hbD
    · rw [hbt]
      exact Or.inl ht
    · exact Or.inr (by simp [π, rimQuotientMap, hbD])
  have hp' : Within G.graph (fun v => v ∈ H \ R ∧ π v ≠ g) a b := by
    apply hp.mono
    intro v hv
    refine ⟨hv.1, ?_⟩
    have hvw : v ≠ w := hv.2
    rw [hgw]
    by_cases hvD : v ∈ D <;> by_cases hvE : v ∈ E <;>
      simp [π, rimQuotientMap, hvD, hvE, hvw]
  exact hgate _ _ hleft hright
    (rimQuotient_project_within G.graph (H \ R) D E (fun v => v ≠ g) hp')
private theorem rimQuotientMap_same {V : Type*} (D E : Finset V) {a b : V}
    (h : rimQuotientMap D E a = rimQuotientMap D E b) :
    a = b ∨ a ∈ D ∧ b ∈ D ∨ a ∈ E ∧ b ∈ E := by
  classical
  by_cases haD : a ∈ D <;> by_cases hbD : b ∈ D <;>
    by_cases haE : a ∈ E <;> by_cases hbE : b ∈ E <;>
    simp_all [rimQuotientMap]

theorem rimQuotient_lift_within {V : Type*} (G : SimpleGraph V)
    (K D E : Finset V) (hDK : D ⊆ K) (hEK : E ⊆ K) (hdis : Disjoint D E)
    (hD : ∀ a ∈ D, ∀ b ∈ D, Within G (fun w => w ∈ D) a b)
    (hE : ∀ a ∈ E, ∀ b ∈ E, Within G (fun w => w ∈ E) a b)
    (P : V ⊕ Bool → Prop) {x y : V ⊕ Bool}
    (h : Within (rimQuotient G K D E) P x y) :
    ∀ a b : V, a ∈ K → b ∈ K →
      rimQuotientMap D E a = x → rimQuotientMap D E b = y →
      Within G (fun w => w ∈ K ∧ P (rimQuotientMap D E w)) a b := by
  classical
  let π := rimQuotientMap D E
  have hfiber {a b : V} (ha : a ∈ K) (haP : P (π a)) (heq : π a = π b) :
      Within G (fun w => w ∈ K ∧ P (π w)) a b := by
    rcases rimQuotientMap_same D E heq with hab | ⟨haD, hbD⟩ | ⟨haE, hbE⟩
    · rw [← hab]
      exact .refl ⟨ha, haP⟩
    · apply (hD a haD b hbD).mono
      intro w hw
      have hwπ : π w = π a := by simp [π, rimQuotientMap, hw, haD]
      exact ⟨hDK hw, by rw [hwπ]; exact haP⟩
    · apply (hE a haE b hbE).mono
      intro w hw
      have hwD : w ∉ D := fun h => Finset.disjoint_left.mp hdis h hw
      have haD : a ∉ D := fun h => Finset.disjoint_left.mp hdis h haE
      have hwπ : π w = π a := by simp [π, rimQuotientMap, hwD, haD, hw, haE]
      exact ⟨hEK hw, by rw [hwπ]; exact haP⟩
  induction h with
  | refl hx =>
      intro a b ha hb hax hbx
      have haP : P (rimQuotientMap D E a) := by rw [hax]; exact hx
      exact hfiber ha haP (hax.trans hbx.symm)
  | step path e hy ih =>
      intro a b ha hb hax hby
      obtain ⟨_, c, hc, d, hd, hcx, hdy, ecd⟩ := e
      have hdP : P (rimQuotientMap D E d) := by rw [hdy]; exact hy
      exact ((ih a c ha hc hax hcx).step ecd ⟨hd, hdP⟩).trans
        (hfiber hd hdP (hdy.trans hby.symm))
private theorem trim_connected_bag (G : Graph) (X D : Finset (Fin G.n))
    (z : Fin G.n) (hz : z ∈ X) (hzD : z ∉ D)
    (hX : ∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b)
    (hmeet : ∃ d ∈ D, d ∈ X) :
    ∃ A : Finset (Fin G.n), A ⊆ X \ D ∧ z ∈ A ∧
      (∀ a ∈ A, ∀ b ∈ A, Within G.graph (fun w => w ∈ A) a b) ∧
      (∃ a ∈ A, ∃ d ∈ D, G.graph.Adj a d) := by
  classical
  let A := (X \ D).filter (fun b => Within G.graph (fun w => w ∈ X \ D) z b)
  have hm (b : Fin G.n) : b ∈ A ↔ Within G.graph (fun w => w ∈ X \ D) z b := by
    change b ∈ (X \ D).filter (fun v => Within G.graph (fun w => w ∈ X \ D) z v) ↔ _
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨h.finish, h⟩⟩
  have hsub : A ⊆ X \ D := by
    intro b hb
    exact ((hm b).mp hb).finish
  have hzA : z ∈ A := (hm z).mpr (.refl (Finset.mem_sdiff.mpr ⟨hz, hzD⟩))
  have hwithin {b : Fin G.n} (p : Within G.graph (fun w => w ∈ X \ D) z b) :
      Within G.graph (fun w => w ∈ A) z b := by
    induction p with
    | refl h => exact .refl ((hm z).mpr (.refl h))
    | step path e hb ih => exact .step ih e ((hm _).mpr (.step path e hb))
  refine ⟨A, hsub, hzA, ?_, ?_⟩
  · intro a ha b hb
    exact (hwithin ((hm a).mp ha)).reverse.trans (hwithin ((hm b).mp hb))
  · by_contra hnone
    have hstay {b : Fin G.n} (p : Within G.graph (fun w => w ∈ X) z b) : b ∈ A := by
      induction p with
      | refl _ => exact hzA
      | step path e hb ih =>
          apply (hm _).mpr
          refine .step ((hm _).mp ih) e (Finset.mem_sdiff.mpr ⟨hb, ?_⟩)
          intro hbD
          exact hnone ⟨_, ih, _, hbD, e⟩
    obtain ⟨d, hdD, hdX⟩ := hmeet
    exact (Finset.mem_sdiff.mp (hsub (hstay (hX z hz d hdX)))).2 hdD
theorem rimQuotient_linked_bags_to_close (G : Graph)
    (H R D E : Finset (Fin G.n)) (z t : Fin G.n) (l : G.graph.Walk z t)
    (hL : l.support.toFinset ⊆ H \ R)
    (hDE : D ∪ E ⊆ H \ (R ∪ l.support.toFinset))
    (hdis : Disjoint D E) (hDn : D.Nonempty) (hEn : E.Nonempty)
    (hD : ∀ a ∈ D, ∀ b ∈ D, Within G.graph (fun w => w ∈ D) a b)
    (hE : ∀ a ∈ E, ∀ b ∈ E, Within G.graph (fun w => w ∈ E) a b) :
    let K := H \ R
    let conn := fun S : Finset (Fin G.n) =>
      ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b
    let qconn := fun S : Finset (Fin G.n ⊕ Bool) =>
      ∀ a ∈ S, ∀ b ∈ S, Within (rimQuotient G.graph K D E) (fun w => w ∈ S) a b
    let touch := fun S F : Finset (Fin G.n) => ∃ a ∈ S, ∃ b ∈ F, G.graph.Adj a b
    ∀ X Y : Finset (Fin G.n ⊕ Bool), Disjoint X Y → qconn X → qconn Y →
      ((Sum.inl z ∈ X ∧ Sum.inl t ∈ X ∧ Sum.inr false ∈ Y ∧ Sum.inr true ∈ Y) ∨
        (Sum.inl z ∈ X ∧ Sum.inl t ∈ Y ∧ Sum.inr false ∈ X ∧ Sum.inr true ∈ Y)) →
      ∃ A B : Finset (Fin G.n), A ∪ B ⊆ K ∧ Disjoint A B ∧ conn A ∧ conn B ∧
        (z ∈ A ∧ t ∈ A ∧ D ∪ E ⊆ B ∨
          z ∈ A ∧ t ∈ B ∧ Disjoint (A ∪ B) (D ∪ E) ∧
            touch A B ∧ touch A D ∧ touch B E) := by
  classical
  intro K conn qconn touch X Y hXY hX hY hlink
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
    obtain ⟨haH, haRL⟩ := Finset.mem_sdiff.mp (hDE ha)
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
    have haD : a ∉ D := fun h => Finset.disjoint_left.mp hdis h ha
    exact (hm S a).mpr ⟨hEK ha, by simpa [π, rimQuotientMap, haD, ha] using hs⟩
  have havoidL (a : Fin G.n) (ha : a ∈ l.support.toFinset) : a ∉ D ∪ E :=
    fun h => (Finset.mem_sdiff.mp (hDE h)).2 (Finset.mem_union.mpr (Or.inr ha))
  have hrim {a : Fin G.n} (ha : a ∈ l.support.toFinset) {S : Finset (Fin G.n ⊕ Bool)}
      (hs : Sum.inl a ∈ S) : a ∈ pre S := by
    have haD : a ∉ D := fun h => havoidL a ha (Finset.mem_union.mpr (Or.inl h))
    have haE : a ∉ E := fun h => havoidL a ha (Finset.mem_union.mpr (Or.inr h))
    exact (hm S a).mpr ⟨hL ha, by simpa [π, rimQuotientMap, haD, haE] using hs⟩
  have hconn (S : Finset (Fin G.n ⊕ Bool)) (hs : qconn S) : conn (pre S) := by
    intro a ha b hb
    obtain ⟨haK, haS⟩ := (hm S a).mp ha
    obtain ⟨hbK, hbS⟩ := (hm S b).mp hb
    have hp := rimQuotient_lift_within G.graph K D E hDK hEK hdis hD hE
      (fun w => w ∈ S) (hs _ haS _ hbS) a b haK hbK rfl rfl
    exact hp.mono (fun w hw => (hm S w).mpr hw)
  have hpreDis : Disjoint (pre X) (pre Y) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact Finset.disjoint_left.mp hXY ((hm X a).mp ha).2 ((hm Y a).mp hb).2
  have hX' := hconn X hX
  have hY' := hconn Y hY
  have hl := within_rim_support G l
  rcases hlink with ⟨hz, ht, hd, he⟩ | ⟨hz, ht, hd, he⟩
  · exact ⟨pre X, pre Y, Finset.union_subset (hpreK X) (hpreK Y), hpreDis, hX', hY',
      Or.inl ⟨hrim hl.start hz, hrim hl.finish ht,
        Finset.union_subset (hDpre Y hd) (hEpre Y he)⟩⟩
  · have hzD : z ∉ D := fun h => havoidL z hl.start (Finset.mem_union.mpr (Or.inl h))
    have htE : t ∉ E := fun h => havoidL t hl.finish (Finset.mem_union.mpr (Or.inr h))
    obtain ⟨d, hdD⟩ := hDn
    obtain ⟨e, heE⟩ := hEn
    obtain ⟨A, hA, hzA, hAc, hAD⟩ :=
      trim_connected_bag G (pre X) D z (hrim hl.start hz) hzD hX'
        ⟨d, hdD, hDpre X hd hdD⟩
    obtain ⟨B, hB, htB, hBc, hBE⟩ :=
      trim_connected_bag G (pre Y) E t (hrim hl.finish ht) htE hY'
        ⟨e, heE, hEpre Y he heE⟩
    have hAX : A ⊆ pre X := by
      intro a ha
      exact (Finset.mem_sdiff.mp (hA ha)).1
    have hBY : B ⊆ pre Y := by
      intro b hb
      exact (Finset.mem_sdiff.mp (hB hb)).1
    have hAB : A ∪ B ⊆ K :=
      Finset.union_subset (hAX.trans (hpreK X)) (hBY.trans (hpreK Y))
    have hab : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact Finset.disjoint_left.mp hpreDis (hAX ha) (hBY hb)
    have havoid : Disjoint (A ∪ B) (D ∪ E) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact (Finset.mem_sdiff.mp (hA ha)).2 hb
      · exact Finset.disjoint_left.mp hpreDis (hAX ha) (hEpre Y he hb)
      · exact Finset.disjoint_left.mp hpreDis (hDpre X hd hb) (hBY ha)
      · exact (Finset.mem_sdiff.mp (hB ha)).2 hb
    exact lift_rim_linkage G H R D E z t l hL hDE hD hE
      A B hAB hab havoid hAc hBc (Or.inr ⟨hzA, htB, hAD, hBE⟩)
private theorem walk_support_within {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {s f : V} (w : G.Walk s f) :
    ∀ a ∈ w.support.toFinset, Within G (fun v => v ∈ w.support.toFinset) s a := by
  induction w with
  | @nil u =>
      intro a ha
      have has : a = u := by simpa using ha
      rw [has]
      exact .refl (by simp)
  | @cons u v z e l ih =>
      intro a ha
      have hsub : l.support.toFinset ⊆ (SimpleGraph.Walk.cons e l).support.toFinset := by
        intro x hx
        apply List.mem_toFinset.mpr
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons.mpr (Or.inr (List.mem_toFinset.mp hx))
      have hu : u ∈ (SimpleGraph.Walk.cons e l).support.toFinset := by
        simp [SimpleGraph.Walk.support_cons]
      have hv : v ∈ (SimpleGraph.Walk.cons e l).support.toFinset :=
        hsub (List.mem_toFinset.mpr l.start_mem_support)
      have ha' : a = u ∨ a ∈ l.support.toFinset := by
        simpa [SimpleGraph.Walk.support_cons] using ha
      rcases ha' with rfl | hal
      · exact .refl hu
      · exact (Within.step (.refl hu) e hv).trans ((ih a hal).mono (fun _ hx => hsub hx))

private theorem walk_support_conn {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {s f : V} (w : G.Walk s f) :
    ∀ a ∈ w.support.toFinset, ∀ b ∈ w.support.toFinset,
      Within G (fun v => v ∈ w.support.toFinset) a b :=
  fun a ha b hb =>
    (walk_support_within G w a ha).reverse.trans (walk_support_within G w b hb)

private theorem path_erase_finish_conn {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ {z t : V} (l : G.Walk z t), l.IsPath → z ≠ t →
      (∀ a ∈ l.support.toFinset.erase t,
        Within G (fun v => v ∈ l.support.toFinset.erase t) z a) ∧
      ∃ a ∈ l.support.toFinset.erase t, G.Adj a t := by
  intro z t l
  induction l with
  | nil =>
      intro _ hne
      exact (hne rfl).elim
  | @cons u v t e l ih =>
      intro hl hne
      have hl' : l.IsPath := hl.of_cons
      by_cases hvt : v = t
      · subst hvt
        have hlnil : l = .nil := by
          cases l with
          | nil => rfl
          | cons e' l' =>
              exfalso
              have hnod : (v :: (SimpleGraph.Walk.cons e' l').support).Nodup := by
                simpa [SimpleGraph.Walk.support_cons] using hl.support_nodup
              have hvmem : v ∈ l'.support := l'.end_mem_support
              have hnod' : (v :: l'.support).Nodup := by
                have := (List.nodup_cons.mp hnod).2
                simp [SimpleGraph.Walk.support_cons] at this
              exact (List.nodup_cons.mp hnod').1 hvmem
        subst hlnil
        refine ⟨fun a ha => ?_, u, ?_, e⟩
        · have hau : a = u := by
            have ha1 : a ∈ ({u, v} : Finset V).erase v := by
              simpa [SimpleGraph.Walk.support_cons] using ha
            rcases Finset.mem_erase.mp ha1 with ⟨hav, hauv⟩
            rcases Finset.mem_insert.mp hauv with h | h
            · exact h
            · exact (hav (Finset.mem_singleton.mp h)).elim
          rw [hau]
          exact .refl (by simp [SimpleGraph.Walk.support_cons, hne])
        · simp [SimpleGraph.Walk.support_cons, hne]
      · obtain ⟨ihConn, a₀, ha₀, ha₀t⟩ := ih hl' hvt
        have hsub : l.support.toFinset.erase t ⊆
            (SimpleGraph.Walk.cons e l).support.toFinset.erase t := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxt, hxl⟩
          refine Finset.mem_erase.mpr ⟨hxt, List.mem_toFinset.mpr ?_⟩
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons.mpr (Or.inr (List.mem_toFinset.mp hxl))
        have hu : u ∈ (SimpleGraph.Walk.cons e l).support.toFinset.erase t := by
          refine Finset.mem_erase.mpr ⟨hne, ?_⟩
          simp [SimpleGraph.Walk.support_cons]
        have hv : v ∈ (SimpleGraph.Walk.cons e l).support.toFinset.erase t :=
          hsub (Finset.mem_erase.mpr ⟨hvt, List.mem_toFinset.mpr l.start_mem_support⟩)
        refine ⟨fun a ha => ?_, a₀, hsub ha₀, ha₀t⟩
        rcases Finset.mem_erase.mp ha with ⟨hat, hal⟩
        have hal' : a = u ∨ a ∈ l.support.toFinset := by
          simpa [SimpleGraph.Walk.support_cons] using hal
        rcases hal' with rfl | haL
        · exact .refl hu
        · exact (Within.step (.refl hu) e hv).trans
            ((ihConn a (Finset.mem_erase.mpr ⟨hat, haL⟩)).mono (fun _ hx => hsub hx))

private theorem fin6_relabel (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Fin 6 ≃ Fin 6, σ a = 1 ∧ σ b = 2 ∧ σ c = 3 := by
  let s1 := Equiv.swap a (1 : Fin 6)
  let b1 := s1 b
  let c1 := s1 c
  have hb1 : b1 ≠ 1 := fun h => hab (s1.injective ((Equiv.swap_apply_left a (1 : Fin 6)).trans h.symm))
  have hc1 : c1 ≠ 1 := fun h => hac (s1.injective ((Equiv.swap_apply_left a (1 : Fin 6)).trans h.symm))
  have hbc1 : b1 ≠ c1 := fun h => hbc (s1.injective h)
  let s2 := Equiv.swap b1 (2 : Fin 6)
  let c2 := s2 c1
  have hc2_1 : c2 ≠ 1 := by
    have h1 : s2 1 = 1 := Equiv.swap_apply_of_ne_of_ne hb1.symm (by decide)
    intro h
    exact hc1 (s2.injective (h.trans h1.symm))
  have hc2_2 : c2 ≠ 2 := fun h => hbc1 (s2.injective ((Equiv.swap_apply_left b1 (2 : Fin 6)).trans h.symm))
  let s3 := Equiv.swap c2 (3 : Fin 6)
  refine ⟨s1.trans (s2.trans s3), ?_, ?_, ?_⟩
  · have h1 : s1 a = 1 := Equiv.swap_apply_left a 1
    have h2 : s2 1 = 1 := Equiv.swap_apply_of_ne_of_ne hb1.symm (by decide)
    have h3 : s3 1 = 1 := Equiv.swap_apply_of_ne_of_ne hc2_1.symm (by decide)
    simp [h1, h2, h3]
  · have h2 : s2 b1 = 2 := Equiv.swap_apply_left b1 2
    have h3 : s3 2 = 2 := Equiv.swap_apply_of_ne_of_ne hc2_2.symm (by decide)
    simp [b1, h2, h3]
  · have h3 : s3 c2 = 3 := Equiv.swap_apply_left c2 3
    simp [c2, c1, h3]

private theorem separator_gate_close (G : Graph)
    (T A B U R L D E : Finset (Fin G.n)) (p q z t w : Fin G.n)
    (f : Fin G.n → Fin 6)
    (hcrit : SevenColour.CriticalAt 6 G)
    (hA : A.Nonempty) (hAB : G.Separated A B)
    (hT : ∀ v : Fin G.n, v ∈ T ↔ v ∉ A ∧ v ∉ B)
    (hnodup : [p, q, z, t].Nodup)
    (hTU : T = U ∪ {p, q, z, t}) (hdisj : Disjoint U {p, q, z, t})
    (hR : R ⊆ A ∪ T) (hLR : L ⊆ (A ∪ T) \ R)
    (hRT : R ∩ T = {p, q}) (hLT : L ∩ T = {z, t})
    (hconnR : ∀ a b : Fin G.n, a ∈ R → b ∈ R → Within G.graph (fun v => v ∈ R) a b)
    (hzR : G.graph.Adj z p ∨ G.graph.Adj z q)
    (htR : G.graph.Adj t p ∨ G.graph.Adj t q)
    (hf : ∀ a b : Fin G.n, a ∈ A ∪ T → b ∈ A ∪ T → G.graph.Adj a b → f a ≠ f b)
    (hfU : ∀ u : Fin G.n, u ∈ U → f u = 0)
    (hp : f p = 1) (hq : f q = 1) (hz : f z = 2) (ht : f t = 3)
    (hfR : ∀ v : Fin G.n, v ∈ R → f v = 1 ∨ f v = 4)
    (hfL : ∀ v : Fin G.n, v ∈ L → f v = 2 ∨ f v = 3)
    (hUDE : U ⊆ D ∪ E)
    (hDU : (D ∩ U).Nonempty) (hEU : (E ∩ U).Nonempty)
    (hDE : D ∪ E ⊆ (A ∪ T) \ (R ∪ L))
    (hsep : G.Separated D E)
    (hDc : ∀ a b : Fin G.n, a ∈ D → b ∈ D → Within G.graph (fun v => v ∈ D) a b)
    (hEc : ∀ a b : Fin G.n, a ∈ E → b ∈ E → Within G.graph (fun v => v ∈ E) a b)
    (hDt : ∃ a ∈ D, G.graph.Adj a t)
    (hclosed : ∀ F ∈ [D, E], ∀ a ∈ F, ∀ b ∈ A ∪ T, b ∉ F → G.graph.Adj a b → b ∈ R ∪ L)
    (hLconn : ∀ a b : Fin G.n, a ∈ L.erase t → b ∈ L.erase t →
      Within G.graph (fun v => v ∈ L.erase t) a b)
    (hLt : ∃ a ∈ L.erase t, G.graph.Adj a t)
    (hwL : w ∈ L) (hfw : f w = 2)
    (hgate : ∀ x ∈ insert z E, ∀ y ∈ insert t D,
      ¬ Within G.graph (fun a => a ∈ (A ∪ T) \ R ∧ a ≠ w) x y) : False := by
  classical
  let H := A ∪ T
  have haB : Disjoint A (B ∪ T) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.disjoint_left.mp hAB.1 hx hy
    · exact ((hT x).mp hy).1 hx
  have hbT : Disjoint B T := by
    refine Finset.disjoint_left.mpr fun x hx hy => ((hT x).mp hy).2 hx
  have hUT : U ⊆ T := fun x hx => hTU ▸ Finset.mem_union_left _ hx
  have hWT : ({p, q, z, t} : Finset (Fin G.n)) ⊆ T :=
    fun x hx => hTU ▸ Finset.mem_union_right _ hx
  have hpT : p ∈ T := hWT (by simp)
  have hqT : q ∈ T := hWT (by simp)
  have hzT : z ∈ T := hWT (by simp)
  have htT : t ∈ T := hWT (by simp)
  have hpR : p ∈ R := (Finset.mem_inter.mp (show p ∈ R ∩ T by rw [hRT]; simp)).1
  have hqR : q ∈ R := (Finset.mem_inter.mp (show q ∈ R ∩ T by rw [hRT]; simp)).1
  have hzL : z ∈ L := (Finset.mem_inter.mp (show z ∈ L ∩ T by rw [hLT]; simp)).1
  have htL : t ∈ L := (Finset.mem_inter.mp (show t ∈ L ∩ T by rw [hLT]; simp)).1
  have hzt : z ≠ t := fun h => by
    have := congrArg f h
    rw [hz, ht] at this
    exact (by decide : (2 : Fin 6) ≠ 3) this
  have hnodQ := (List.nodup_cons.mp hnodup).2
  have hnodZ := (List.nodup_cons.mp hnodQ).2
  have hpz : p ≠ z := fun h => (List.nodup_cons.mp hnodup).1 (by simp [h])
  have hpt : p ≠ t := fun h => (List.nodup_cons.mp hnodup).1 (by simp [h])
  obtain ⟨d0, hd0⟩ := hDU
  obtain ⟨e0, he0⟩ := hEU
  have hd0D : d0 ∈ D := (Finset.mem_inter.mp hd0).1
  have hd0U : d0 ∈ U := (Finset.mem_inter.mp hd0).2
  have he0E : e0 ∈ E := (Finset.mem_inter.mp he0).1
  have he0U : e0 ∈ U := (Finset.mem_inter.mp he0).2
  have hd0T : d0 ∈ T := hUT hd0U
  have he0T : e0 ∈ T := hUT he0U
  have hPsub : ({p, z, t, d0, e0} : Finset (Fin G.n)) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  let P : Finset (Fin G.n) := {p, z, t, d0, e0}
  let M : Fin G.n → Finset (Fin G.n) := fun i =>
    if i = p then R
    else if i = z then L.erase t
    else if i = t then {t}
    else if i = d0 then D
    else if i = e0 then E
    else ∅
  let r : Fin G.n → Fin G.n := fun x =>
    if x ∈ R then p
    else if x ∈ L.erase t then z
    else if x = t then t
    else if x ∈ D then d0
    else e0
  have hzLt : z ∈ L.erase t := Finset.mem_erase.mpr ⟨hzt, hzL⟩
  have hRL_dis : Disjoint R (L.erase t) :=
    Finset.disjoint_left.mpr fun x hxR hxL =>
      (Finset.mem_sdiff.mp (hLR (Finset.mem_erase.mp hxL).2)).2 hxR
  have htR' : t ∉ R := fun h => (Finset.mem_sdiff.mp (hLR htL)).2 h
  have hzR' : z ∉ R := fun h => (Finset.mem_sdiff.mp (hLR hzL)).2 h
  have hd0R : d0 ∉ R := fun h =>
    (Finset.mem_sdiff.mp (hDE (Finset.mem_union_left _ hd0D))).2 (Finset.mem_union_left _ h)
  have hd0L : d0 ∉ L := fun h =>
    (Finset.mem_sdiff.mp (hDE (Finset.mem_union_left _ hd0D))).2 (Finset.mem_union_right _ h)
  have he0R : e0 ∉ R := fun h =>
    (Finset.mem_sdiff.mp (hDE (Finset.mem_union_right _ he0E))).2 (Finset.mem_union_left _ h)
  have he0L : e0 ∉ L := fun h =>
    (Finset.mem_sdiff.mp (hDE (Finset.mem_union_right _ he0E))).2 (Finset.mem_union_right _ h)
  have hd0t : d0 ≠ t := fun h => hd0L (h ▸ htL)
  have he0t : e0 ≠ t := fun h => he0L (h ▸ htL)
  have he0D : e0 ∉ D := fun h => Finset.disjoint_left.mp hsep.1 h he0E
  have hde0 : d0 ≠ e0 := fun h => he0D (h ▸ hd0D)
  have hd0p : d0 ≠ p := fun h => hd0R (h ▸ hpR)
  have hd0z : d0 ≠ z := fun h => hd0L (h ▸ hzL)
  have he0p : e0 ≠ p := fun h => he0R (h ▸ hpR)
  have he0z : e0 ≠ z := fun h => he0L (h ▸ hzL)
  have hrP : ∀ x ∈ T, r x ∈ P := by
    intro x _
    dsimp [r, P]
    split_ifs <;> simp
  have hrfix : ∀ i ∈ P, r i = i := by
    intro i hi
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · simp [r, hpR]
    · simp [r, hzR', hzt, hzL]
    · simp [r, htR']
    · simp [r, hd0R, hd0L, hd0t, hd0D]
    · simp [r, he0R, he0L, he0t, he0D]
  have hMp : M p = R := by simp [M]
  have hMz : M z = L.erase t := by simp [M, hpz.symm]
  have hMt : M t = {t} := by simp [M, hpt.symm, hzt.symm]
  have hMd0 : M d0 = D := by simp [M, hd0p, hd0z, hd0t]
  have hMe0 : M e0 = E := by simp [M, he0p, he0z, he0t, hde0.symm]
  have hDE_H : D ∪ E ⊆ H := fun x hx => (Finset.mem_sdiff.mp (hDE hx)).1
  have hL_H : L ⊆ H := fun x hx => (Finset.mem_sdiff.mp (hLR hx)).1
  have hMsub : ∀ i ∈ P, M i ⊆ H := by
    intro i hi
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rw [hMp]; exact hR
    · rw [hMz]; exact fun x hx => hL_H (Finset.mem_erase.mp hx).2
    · rw [hMt]; exact Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ htT)
    · rw [hMd0]; exact fun x hx => hDE_H (Finset.mem_union_left _ hx)
    · rw [hMe0]; exact fun x hx => hDE_H (Finset.mem_union_right _ hx)
  have hMdis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (M i) (M j) := by
    have hdis_sub : ∀ (X Y : Finset (Fin G.n)),
        (X = R ∨ X = L.erase t ∨ X = {t} ∨ X = D ∨ X = E) →
        (Y = R ∨ Y = L.erase t ∨ Y = {t} ∨ Y = D ∨ Y = E) →
        X ≠ Y → Disjoint X Y := by
      intro X Y hX hY hne
      have dRL : Disjoint R (L.erase t) := hRL_dis
      have dRt : Disjoint R {t} := Finset.disjoint_singleton_right.mpr htR'
      have dRD : Disjoint R D := Finset.disjoint_left.mpr fun x hxR hxD =>
        (Finset.mem_sdiff.mp (hDE (Finset.mem_union_left _ hxD))).2 (Finset.mem_union_left _ hxR)
      have dRE : Disjoint R E := Finset.disjoint_left.mpr fun x hxR hxE =>
        (Finset.mem_sdiff.mp (hDE (Finset.mem_union_right _ hxE))).2 (Finset.mem_union_left _ hxR)
      have dLt : Disjoint (L.erase t) {t} := Finset.disjoint_singleton_right.mpr (fun h => (Finset.mem_erase.mp h).1 rfl)
      have dLD : Disjoint (L.erase t) D := Finset.disjoint_left.mpr fun x hxL hxD =>
        (Finset.mem_sdiff.mp (hDE (Finset.mem_union_left _ hxD))).2
          (Finset.mem_union_right _ (Finset.mem_erase.mp hxL).2)
      have dLE : Disjoint (L.erase t) E := Finset.disjoint_left.mpr fun x hxL hxE =>
        (Finset.mem_sdiff.mp (hDE (Finset.mem_union_right _ hxE))).2
          (Finset.mem_union_right _ (Finset.mem_erase.mp hxL).2)
      have dtD : Disjoint {t} D := Finset.disjoint_singleton_left.mpr fun htD =>
        (Finset.mem_sdiff.mp (hDE (Finset.mem_union_left _ htD))).2 (Finset.mem_union_right _ htL)
      have dtE : Disjoint {t} E := Finset.disjoint_singleton_left.mpr fun htE =>
        (Finset.mem_sdiff.mp (hDE (Finset.mem_union_right _ htE))).2 (Finset.mem_union_right _ htL)
      rcases hX with rfl | rfl | rfl | rfl | rfl <;>
        rcases hY with rfl | rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact dRL
      · exact dRt
      · exact dRD
      · exact dRE
      · exact dRL.symm
      · exact (hne rfl).elim
      · exact dLt
      · exact dLD
      · exact dLE
      · exact dRt.symm
      · exact dLt.symm
      · exact (hne rfl).elim
      · exact dtD
      · exact dtE
      · exact dRD.symm
      · exact dLD.symm
      · exact dtD.symm
      · exact (hne rfl).elim
      · exact hsep.1
      · exact dRE.symm
      · exact dLE.symm
      · exact dtE.symm
      · exact hsep.1.symm
      · exact (hne rfl).elim
    intro i hi j hj hij
    have hiM : M i = R ∨ M i = L.erase t ∨ M i = {t} ∨ M i = D ∨ M i = E := by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl hMp
      · exact Or.inr (Or.inl hMz)
      · exact Or.inr (Or.inr (Or.inl hMt))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hMd0)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hMe0)))
    have hjM : M j = R ∨ M j = L.erase t ∨ M j = {t} ∨ M j = D ∨ M j = E := by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl hMp
      · exact Or.inr (Or.inl hMz)
      · exact Or.inr (Or.inr (Or.inl hMt))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hMd0)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hMe0)))
    have hselfM : ∀ k ∈ P, k ∈ M k := by
      intro k hk
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with hkp | hkz | hkt | hkd0 | hke0
      · rw [hkp, hMp]; exact hpR
      · rw [hkz, hMz]; exact hzLt
      · rw [hkt, hMt]; exact Finset.mem_singleton_self t
      · rw [hkd0, hMd0]; exact hd0D
      · rw [hke0, hMe0]; exact he0E
    have huniqM : ∀ k ∈ P, ∀ x ∈ P, x ∈ M k → x = k := by
      intro k hk x hx hxk
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hk hx
      rcases hk with hkp | hkz | hkt | hkd0 | hke0
      · rw [hkp, hMp] at hxk
        rcases hx with hxp | hxz | hxt | hxd0 | hxe0
        · exact hxp.trans hkp.symm
        · exact absurd (hxz ▸ hxk) hzR'
        · exact absurd (hxt ▸ hxk) htR'
        · exact absurd (hxd0 ▸ hxk) hd0R
        · exact absurd (hxe0 ▸ hxk) he0R
      · rw [hkz, hMz] at hxk
        rcases hx with hxp | hxz | hxt | hxd0 | hxe0
        · exact absurd (hxp ▸ (Finset.mem_erase.mp hxk).2) (fun h => (Finset.mem_sdiff.mp (hLR h)).2 hpR)
        · exact hxz.trans hkz.symm
        · exact absurd (hxt ▸ hxk) (fun h => (Finset.mem_erase.mp h).1 rfl)
        · exact absurd (hxd0 ▸ (Finset.mem_erase.mp hxk).2) hd0L
        · exact absurd (hxe0 ▸ (Finset.mem_erase.mp hxk).2) he0L
      · rw [hkt, hMt] at hxk
        exact (Finset.mem_singleton.mp hxk).trans hkt.symm
      · rw [hkd0, hMd0] at hxk
        rcases hx with hxp | hxz | hxt | hxd0 | hxe0
        · exact absurd (hxp ▸ hxk) (fun h => (Finset.mem_sdiff.mp (hDE (Finset.mem_union_left _ h))).2 (Finset.mem_union_left _ hpR))
        · exact absurd (hxz ▸ hxk) (fun h => (Finset.mem_sdiff.mp (hDE (Finset.mem_union_left _ h))).2 (Finset.mem_union_right _ hzL))
        · exact absurd (hxt ▸ hxk) (fun h => (Finset.mem_sdiff.mp (hDE (Finset.mem_union_left _ h))).2 (Finset.mem_union_right _ htL))
        · exact hxd0.trans hkd0.symm
        · exact absurd (hxe0 ▸ hxk) he0D
      · rw [hke0, hMe0] at hxk
        rcases hx with hxp | hxz | hxt | hxd0 | hxe0
        · exact absurd (hxp ▸ hxk) (fun h => (Finset.mem_sdiff.mp (hDE (Finset.mem_union_right _ h))).2 (Finset.mem_union_left _ hpR))
        · exact absurd (hxz ▸ hxk) (fun h => (Finset.mem_sdiff.mp (hDE (Finset.mem_union_right _ h))).2 (Finset.mem_union_right _ hzL))
        · exact absurd (hxt ▸ hxk) (fun h => (Finset.mem_sdiff.mp (hDE (Finset.mem_union_right _ h))).2 (Finset.mem_union_right _ htL))
        · exact absurd (hxd0 ▸ hxk) (Finset.disjoint_left.mp hsep.1 hd0D)
        · exact hxe0.trans hke0.symm
    have hneM : M i ≠ M j := fun he => hij (huniqM j hj i hi (he ▸ hselfM i hi))
    exact hdis_sub (M i) (M j) hiM hjM hneM
  have hTcov : ∀ x ∈ T, x ∈ M (r x) := by
    intro x hx
    rw [hTU] at hx
    rcases Finset.mem_union.mp hx with hxU | hxW
    · rcases Finset.mem_union.mp (hUDE hxU) with hxD | hxE
      · have hxR : x ∉ R := fun h =>
          (Finset.mem_sdiff.mp (hDE (Finset.mem_union_left _ hxD))).2 (Finset.mem_union_left _ h)
        have hxL : x ∉ L.erase t := fun h =>
          (Finset.mem_sdiff.mp (hDE (Finset.mem_union_left _ hxD))).2
            (Finset.mem_union_right _ (Finset.mem_erase.mp h).2)
        have hxt : x ≠ t := fun h => Finset.disjoint_left.mp hdisj hxU (by simp [h])
        have hrx : r x = d0 := by dsimp only [r]; split_ifs; rfl
        rw [hrx, hMd0]
        exact hxD
      · have hxR : x ∉ R := fun h =>
          (Finset.mem_sdiff.mp (hDE (Finset.mem_union_right _ hxE))).2 (Finset.mem_union_left _ h)
        have hxL : x ∉ L.erase t := fun h =>
          (Finset.mem_sdiff.mp (hDE (Finset.mem_union_right _ hxE))).2
            (Finset.mem_union_right _ (Finset.mem_erase.mp h).2)
        have hxt : x ≠ t := fun h => Finset.disjoint_left.mp hdisj hxU (by simp [h])
        have hxD : x ∉ D := fun h => Finset.disjoint_left.mp hsep.1 h hxE
        have hrx : r x = e0 := by dsimp only [r]; split_ifs; rfl
        rw [hrx, hMe0]
        exact hxE
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxW
      rcases hxW with hxp | hxq | hxz | hxt
      · rw [hxp, hrfix p (by simp [P]), hMp]; exact hpR
      · rw [hxq]; have hrx : r q = p := by dsimp only [r]; split_ifs; rfl
        rw [hrx, hMp]; exact hqR
      · rw [hxz, hrfix z (by simp [P]), hMz]; exact hzLt
      · rw [hxt, hrfix t (by simp [P]), hMt]; exact Finset.mem_singleton_self t
  have hblocks : ∀ i ∈ P, M i ⊆ A ∪ T ∧
      (∀ x ∈ T, x ∈ M i ↔ r x = i) ∧
      (∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun v => v ∈ M i) x y) ∧
      G.graph.IsIndepSet (↑(M i ∩ T) : Set (Fin G.n)) := by
    intro i hi
    refine ⟨hMsub i hi, ?_, ?_, ?_⟩
    · intro x hx
      constructor
      · intro hxM
        by_contra hne
        exact Finset.disjoint_left.mp (hMdis (r x) (hrP x hx) i hi hne) (hTcov x hx) hxM
      · intro he
        rw [← he]
        exact hTcov x hx
    · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with hip | hiz | hit | hid0 | hie0
      · rw [hip, hMp]; exact fun x hx y hy => hconnR x y hx hy
      · rw [hiz, hMz]; exact fun x hx y hy => hLconn x y hx hy
      · rw [hit, hMt]
        intro a ha b hb
        have ha' : a = t := Finset.mem_singleton.mp ha
        have hb' : b = t := Finset.mem_singleton.mp hb
        rw [ha', hb']
        exact .refl (Finset.mem_singleton_self t)
      · rw [hid0, hMd0]; exact fun x hx y hy => hDc x y hx hy
      · rw [hie0, hMe0]; exact fun x hx y hy => hEc x y hx hy
    · intro a ha b hb hab
      have ha' : a ∈ M i ∩ T := ha
      have hb' : b ∈ M i ∩ T := hb
      have hcol : ∃ c : Fin 6, ∀ x ∈ M i ∩ T, f x = c := by
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with hip | hiz | hit | hid0 | hie0
        · refine ⟨1, fun x hx => ?_⟩
          rw [hip, hMp, hRT] at hx
          rcases (show x = p ∨ x = q by simpa using hx) with rfl | rfl
          · exact hp
          · exact hq
        · refine ⟨2, fun x hx => ?_⟩
          rw [hiz, hMz] at hx
          rcases Finset.mem_inter.mp hx with ⟨hxL, hxT⟩
          have hxLT : x ∈ L ∩ T := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hxL).2, hxT⟩
          rw [hLT] at hxLT
          rcases (show x = z ∨ x = t by simpa using hxLT) with rfl | rfl
          · exact hz
          · exact ((Finset.mem_erase.mp hxL).1 rfl).elim
        · refine ⟨3, fun x hx => ?_⟩
          rw [hit, hMt] at hx
          have hxt : x = t := by simpa using (Finset.mem_inter.mp hx).1
          rw [hxt]; exact ht
        · refine ⟨0, fun x hx => hfU x ?_⟩
          rw [hid0, hMd0] at hx
          rcases Finset.mem_inter.mp hx with ⟨hxD, hxT⟩
          rw [hTU] at hxT
          rcases Finset.mem_union.mp hxT with hxU | hxW
          · exact hxU
          · exfalso
            have hn : x ∉ R ∪ L := (Finset.mem_sdiff.mp (hDE (Finset.mem_union_left _ hxD))).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxW
            rcases hxW with rfl | rfl | rfl | rfl
            · exact hn (Finset.mem_union_left _ hpR)
            · exact hn (Finset.mem_union_left _ hqR)
            · exact hn (Finset.mem_union_right _ hzL)
            · exact hn (Finset.mem_union_right _ htL)
        · refine ⟨0, fun x hx => hfU x ?_⟩
          rw [hie0, hMe0] at hx
          rcases Finset.mem_inter.mp hx with ⟨hxE, hxT⟩
          rw [hTU] at hxT
          rcases Finset.mem_union.mp hxT with hxU | hxW
          · exact hxU
          · exfalso
            have hn : x ∉ R ∪ L := (Finset.mem_sdiff.mp (hDE (Finset.mem_union_right _ hxE))).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxW
            rcases hxW with rfl | rfl | rfl | rfl
            · exact hn (Finset.mem_union_left _ hpR)
            · exact hn (Finset.mem_union_left _ hqR)
            · exact hn (Finset.mem_union_right _ hzL)
            · exact hn (Finset.mem_union_right _ htL)
      obtain ⟨c, hc⟩ := hcol
      have haH : a ∈ H := hMsub i hi (Finset.mem_inter.mp ha').1
      have hbH : b ∈ H := hMsub i hi (Finset.mem_inter.mp hb').1
      exact fun e => hf a b haH hbH e ((hc a ha').trans (hc b hb').symm)
  obtain ⟨g0, hg0, hg0eq, hg0ne⟩ :=
    PaperFour.RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T P r M hcrit haB hbT hA hPsub hrP hrfix hblocks hMdis
  have hrp : r p = p := hrfix p (by simp [P])
  have hrq : r q = p := by simp [r, hqR]
  have hrz : r z = z := hrfix z (by simp [P])
  have hrt : r t = t := hrfix t (by simp [P])
  have hpz_col : g0 p ≠ g0 z := by
    apply hg0ne p hpT z hzT (by rw [hrp, hrz]; exact hpz)
    rw [hrp, hrz, hMp, hMz]
    rcases hzR with e | e
    · exact ⟨p, hpR, z, hzLt, e.symm⟩
    · exact ⟨q, hqR, z, hzLt, e.symm⟩
  have hpt_col : g0 p ≠ g0 t := by
    apply hg0ne p hpT t htT (by rw [hrp, hrt]; exact hpt)
    rw [hrp, hrt, hMp, hMt]
    rcases htR with e | e
    · exact ⟨p, hpR, t, Finset.mem_singleton_self t, e.symm⟩
    · exact ⟨q, hqR, t, Finset.mem_singleton_self t, e.symm⟩
  have hzt_col : g0 z ≠ g0 t := by
    apply hg0ne z hzT t htT (by rw [hrz, hrt]; exact hzt)
    rw [hrz, hrt, hMz, hMt]
    obtain ⟨a, ha, e⟩ := hLt
    exact ⟨a, ha, t, Finset.mem_singleton_self t, e⟩
  obtain ⟨σ, hs1, hs2, hs3⟩ := fin6_relabel (g0 p) (g0 z) (g0 t) hpz_col hpt_col hzt_col
  let g : Fin G.n → Fin 6 := fun x => σ (g0 x)
  have hgp : g p = 1 := hs1
  have hgq : g q = 1 := by
    dsimp [g]
    rw [hg0eq q hqT p hpT (by rw [hrq, hrp])]
    exact hs1
  have hgz : g z = 2 := hs2
  have hgt : g t = 3 := hs3
  have hUeq : U = T \ {p, q, z, t} := by
    rw [hTU]
    exact (Finset.union_sdiff_cancel_right hdisj).symm
  have hD3 : ∀ u ∈ D ∩ (T \ {p, q, z, t}), g u ≠ 3 := by
    intro u hu he
    rw [← hUeq] at hu
    have huD : u ∈ D := (Finset.mem_inter.mp hu).1
    have huT : u ∈ T := hUT (Finset.mem_inter.mp hu).2
    have hru : r u = d0 := (hblocks d0 (by simp [P])).2.1 u huT |>.mp (by rw [hMd0]; exact huD)
    have hne : g0 u ≠ g0 t := by
      apply hg0ne u huT t htT (by rw [hru, hrt]; exact hd0t)
      rw [hru, hrt, hMd0, hMt]
      obtain ⟨a, ha, e⟩ := hDt
      exact ⟨a, ha, t, Finset.mem_singleton_self t, e⟩
    exact hne (σ.injective (he.trans hs3.symm))
  have hgblocks : ∀ X : Finset (Fin G.n), (X = D ∨ X = E) →
      (∀ x ∈ X, ∀ y ∈ A ∪ T, y ∉ X → G.graph.Adj x y → y ∈ R ∪ L) ∧
      (∀ u ∈ X ∩ (T \ {p, q, z, t}),
        (∀ v ∈ X ∩ (T \ {p, q, z, t}), g u = g v) ∧
        (g u = 1 → ¬ (∃ x ∈ X, ∃ y ∈ R, G.graph.Adj x y)) ∧
        (g u = 2 → ¬ (∃ x ∈ X, ∃ y ∈ L.erase t, G.graph.Adj x y))) := by
    intro X hX
    refine ⟨fun x hx y hy hyX e => hclosed X (by rcases hX with h | h <;> simp [h]) x hx y hy hyX e, ?_⟩
    intro u hu
    rw [← hUeq] at hu
    have huX : u ∈ X := (Finset.mem_inter.mp hu).1
    have huT : u ∈ T := hUT (Finset.mem_inter.mp hu).2
    let rep := if X = D then d0 else e0
    have hrepP : rep ∈ P := by
      dsimp [rep]
      split_ifs <;> simp [P]
    have hMrep : M rep = X := by
      rcases hX with rfl | rfl
      · simp [rep, hMd0]
      · have hXD : X ≠ D := fun h => he0D (h ▸ he0E)
        simp [rep, hXD, hMe0]
    have hru : r u = rep := (hblocks rep hrepP).2.1 u huT |>.mp (by rw [hMrep]; exact huX)
    have hrep_p : rep ≠ p := by
      dsimp [rep]
      split_ifs <;> [exact hd0p; exact he0p]
    have hrep_z : rep ≠ z := by
      dsimp [rep]
      split_ifs <;> [exact hd0z; exact he0z]
    refine ⟨fun v hv => ?_, fun h1 htouch => ?_, fun h2 htouch => ?_⟩
    · rw [← hUeq] at hv
      have hvX : v ∈ X := (Finset.mem_inter.mp hv).1
      have hvT : v ∈ T := hUT (Finset.mem_inter.mp hv).2
      have hrv : r v = rep := (hblocks rep hrepP).2.1 v hvT |>.mp (by rw [hMrep]; exact hvX)
      dsimp [g]
      rw [hg0eq u huT v hvT (hru.trans hrv.symm)]
    · have hne : g0 u ≠ g0 p := by
        apply hg0ne u huT p hpT (by rw [hru, hrp]; exact hrep_p)
        rw [hru, hrp, hMrep, hMp]
        exact htouch
      exact hne (σ.injective (h1.trans hs1.symm))
    · have hne : g0 u ≠ g0 z := by
        apply hg0ne u huT z hzT (by rw [hru, hrz]; exact hrep_z)
        rw [hru, hrz, hMrep, hMz]
        exact htouch
      exact hne (σ.injective (h2.trans hs2.symm))
  have hDE_loc : D ∪ E ⊆ (A ∪ T) \ (R ∪ L) := hDE
  have hU_sub : T \ {p, q, z, t} ⊆ D ∪ E := by
    rw [← hUeq]
    exact hUDE
  obtain ⟨d, hd, hagree⟩ :=
    PaperFour.StableSeparatorGatePaint.stable_separator_gate_paint
      G A T R L D E p q z t w f g hWT hR (fun x hx => hL_H hx) hRT hLT hsep hDE_loc hU_sub
      (fun x hx y hy e => hf x y hx hy e) ⟨hp, hq, hz, ht⟩ ⟨hgp, hgq, hgz, hgt⟩
      (fun x hx => hfU x (hUeq ▸ hx)) hfR hfL hwL hfw hgate hgblocks hD3
  have inH (x : Fin G.n) (hx : x ∉ B) : x ∈ A ∪ T := by
    by_cases h : x ∈ A
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ ((hT x).2 ⟨h, hx⟩)
  have inBT (x : Fin G.n) (hx : x ∉ A) : x ∈ B ∪ T := by
    by_cases h : x ∈ B
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ ((hT x).2 ⟨hx, h⟩)
  apply hcrit.1
  apply PaperFour.Glue.partition_glue G 6 A B d g hAB
  · exact fun x hx y hy => hd x (inH x hx) y (inH y hy)
  · exact fun x hx y hy e => fun he => hg0 x (inBT x hx) y (inBT y hy) e (σ.injective he)
  · intro x hxa hxb y hya hyb
    exact hagree x ((hT x).2 ⟨hxa, hxb⟩) y ((hT y).2 ⟨hya, hyb⟩)

theorem separator_three_blocks_on_actual_rims : ∀ (G : Graph) (T A B U R : Finset (Fin G.n)) (p q z t : Fin G.n) (l : G.graph.Walk z t) (f : Fin G.n → Fin 6), let H := A ∪ T; let L := l.support.toFinset; SevenColour.CriticalAt 6 G → A.Nonempty → B.Nonempty → G.Separated A B → (∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B) → [p,q,z,t].Nodup → T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} → U.card = 3 → (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → l.IsPath → R ⊆ H → L ⊆ H \ R → R ∩ T = {p,q} → L ∩ T = {z,t} → (∀ a b : Fin G.n, a ∈ R → b ∈ R → Within G.graph (fun (w : Fin G.n) => w ∈ R) a b) → (G.graph.Adj z p ∨ G.graph.Adj z q) → (G.graph.Adj t p ∨ G.graph.Adj t q) → (∀ a b : Fin G.n, a ∈ H → b ∈ H → G.graph.Adj a b → f a ≠ f b) → (∀ u : Fin G.n, u ∈ U → f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → (∀ w : Fin G.n, w ∈ R → f w = 1 ∨ f w = 4) → (∀ w : Fin G.n, w ∈ L → f w = 2 ∨ f w = 3) → ∀ u v : Fin G.n, u ∈ U → v ∈ U → u ≠ v → ¬ Within G.graph (fun (w : Fin G.n) => w ∈ H \ (R ∪ L)) u v := by
  classical
  intro G T A B U R p q z t l f H L hcrit hA hB hAB hT hnodup hTU hdisj
    hcard hind hl hR hLR hRT hLT hconnR hzR htR hf hfU hp hq hz ht hfR hfL
    u v hu hv huv huvPath
  obtain ⟨D, E, hUDE, hDU, hEU, hDE, hsep, hDc, hEc, hDz, hEt, hDt, hEz, hclosed⟩ :=
    residual_two_blocks G T A B U R p q z t l f hcrit hA hB hAB hT hnodup hTU hdisj
      hcard hind hl hR hLR hRT hLT hconnR hzR htR hf hfU hp hq hz ht hfR hfL
      u v hu hv huv huvPath
  let K := H \ R
  let π := rimQuotientMap D E
  let Q := rimQuotient G.graph K D E
  let W := K.image π
  let S1 : Finset (Fin G.n ⊕ Bool) := {Sum.inl z, Sum.inr true}
  let S2 : Finset (Fin G.n ⊕ Bool) := {Sum.inl t, Sum.inr false}
  have hzL : z ∈ L := (Finset.mem_inter.mp (show z ∈ L ∩ T by rw [hLT]; simp)).1
  have htL : t ∈ L := (Finset.mem_inter.mp (show t ∈ L ∩ T by rw [hLT]; simp)).1
  have hzK : z ∈ K := hLR hzL
  have htK : t ∈ K := hLR htL
  have hDEK : D ∪ E ⊆ K := fun x hx =>
    let ⟨hxH, hxRL⟩ := Finset.mem_sdiff.mp (hDE hx)
    Finset.mem_sdiff.mpr ⟨hxH, fun hxR => hxRL (Finset.mem_union_left _ hxR)⟩
  have hzDE : z ∉ D ∪ E := fun h => (Finset.mem_sdiff.mp (hDE h)).2 (Finset.mem_union_right _ hzL)
  have htDE : t ∉ D ∪ E := fun h => (Finset.mem_sdiff.mp (hDE h)).2 (Finset.mem_union_right _ htL)
  have hπz : π z = Sum.inl z := by
    have hD : z ∉ D := fun h => hzDE (Finset.mem_union_left _ h)
    have hE : z ∉ E := fun h => hzDE (Finset.mem_union_right _ h)
    simp [π, rimQuotientMap, hD, hE]
  have hπt : π t = Sum.inl t := by
    have hD : t ∉ D := fun h => htDE (Finset.mem_union_left _ h)
    have hE : t ∉ E := fun h => htDE (Finset.mem_union_right _ h)
    simp [π, rimQuotientMap, hD, hE]
  have hDn : D.Nonempty := let ⟨d0_, hd0_⟩ := hDU; ⟨d0_, (Finset.mem_inter.mp hd0_).1⟩
  have hEn : E.Nonempty := let ⟨e0_, he0_⟩ := hEU; ⟨e0_, (Finset.mem_inter.mp he0_).1⟩
  have hS1W : S1 ⊆ W := by
    intro x hx
    rcases (show x = Sum.inl z ∨ x = Sum.inr true by simpa [S1] using hx) with rfl | rfl
    · exact Finset.mem_image.mpr ⟨z, hzK, hπz⟩
    · obtain ⟨e, heE⟩ := hEn
      have heD : e ∉ D := fun h => Finset.disjoint_left.mp hsep.1 h heE
      exact Finset.mem_image.mpr ⟨e, hDEK (Finset.mem_union_right _ heE), by
        simp [π, rimQuotientMap, heD, heE]⟩
  have hS2W : S2 ⊆ W := by
    intro x hx
    rcases (show x = Sum.inl t ∨ x = Sum.inr false by simpa [S2] using hx) with rfl | rfl
    · exact Finset.mem_image.mpr ⟨t, htK, hπt⟩
    · obtain ⟨d, hdD⟩ := hDn
      exact Finset.mem_image.mpr ⟨d, hDEK (Finset.mem_union_left _ hdD), by
        simp [π, rimQuotientMap, hdD]⟩
  by_cases hcut : C21.Linkage.CutBound Q W S1 S2 2
  · obtain ⟨P, hP⟩ := C21.Linkage.menger_paths Q W S1 S2 2 hS1W hS2W hcut
    let r0 := P.route 0
    let r1 := P.route 1
    let X0 := r0.walk.support.toFinset
    let X1 := r1.walk.support.toFinset
    have hdis01 : Disjoint X0 X1 := by
      refine Finset.disjoint_left.mpr fun x hx0 hx1 => ?_
      have h01 : (0 : Fin 2) = 1 :=
        P.exclusive 0 1 x (List.mem_toFinset.mp hx0) (List.mem_toFinset.mp hx1)
      exact (by decide : (0 : Fin 2) ≠ 1) h01
    have h0start : r0.start ∈ S1 := P.source 0
    have h1start : r1.start ∈ S1 := P.source 1
    have h0fin : r0.finish ∈ S2 := P.target 0
    have h1fin : r1.finish ∈ S2 := P.target 1
    have h0s : r0.start ∈ X0 := List.mem_toFinset.mpr r0.walk.start_mem_support
    have h1s : r1.start ∈ X1 := List.mem_toFinset.mpr r1.walk.start_mem_support
    have h0f : r0.finish ∈ X0 := List.mem_toFinset.mpr r0.walk.end_mem_support
    have h1f : r1.finish ∈ X1 := List.mem_toFinset.mpr r1.walk.end_mem_support
    have hsne : r0.start ≠ r1.start := fun h =>
      Finset.disjoint_left.mp hdis01 h0s (h ▸ h1s)
    have hfne : r0.finish ≠ r1.finish := fun h =>
      Finset.disjoint_left.mp hdis01 h0f (h ▸ h1f)
    have hcase : ∃ X Y : Finset (Fin G.n ⊕ Bool),
        Disjoint X Y ∧
        (∀ a ∈ X, ∀ b ∈ X, Within Q (fun v => v ∈ X) a b) ∧
        (∀ a ∈ Y, ∀ b ∈ Y, Within Q (fun v => v ∈ Y) a b) ∧
        ((Sum.inl z ∈ X ∧ Sum.inl t ∈ X ∧ Sum.inr false ∈ Y ∧ Sum.inr true ∈ Y) ∨
          (Sum.inl z ∈ X ∧ Sum.inl t ∈ Y ∧ Sum.inr false ∈ X ∧ Sum.inr true ∈ Y)) := by
      have hc0 : ∀ a ∈ X0, ∀ b ∈ X0, Within Q (fun v => v ∈ X0) a b :=
        fun a ha b hb => walk_support_conn Q r0.walk a (by simpa [X0] using ha) b (by simpa [X0] using hb)
      have hc1 : ∀ a ∈ X1, ∀ b ∈ X1, Within Q (fun v => v ∈ X1) a b :=
        fun a ha b hb => walk_support_conn Q r1.walk a (by simpa [X1] using ha) b (by simpa [X1] using hb)
      rcases (show r0.start = Sum.inl z ∨ r0.start = Sum.inr true by simpa [S1] using h0start) with h0z | h0e
      · have h1e : r1.start = Sum.inr true := by
          rcases (show r1.start = Sum.inl z ∨ r1.start = Sum.inr true by simpa [S1] using h1start) with h1 | h1
          · exact (hsne (h0z.trans h1.symm)).elim
          · exact h1
        rcases (show r0.finish = Sum.inl t ∨ r0.finish = Sum.inr false by simpa [S2] using h0fin) with h0t | h0d
        · have h1d : r1.finish = Sum.inr false := by
            rcases (show r1.finish = Sum.inl t ∨ r1.finish = Sum.inr false by simpa [S2] using h1fin) with h1 | h1
            · exact (hfne (h0t.trans h1.symm)).elim
            · exact h1
          exact ⟨X0, X1, hdis01, hc0, hc1, Or.inl ⟨h0z ▸ h0s, h0t ▸ h0f, h1d ▸ h1f, h1e ▸ h1s⟩⟩
        · have h1t : r1.finish = Sum.inl t := by
            rcases (show r1.finish = Sum.inl t ∨ r1.finish = Sum.inr false by simpa [S2] using h1fin) with h1 | h1
            · exact h1
            · exact (hfne (h0d.trans h1.symm)).elim
          exact ⟨X0, X1, hdis01, hc0, hc1, Or.inr ⟨h0z ▸ h0s, h1t ▸ h1f, h0d ▸ h0f, h1e ▸ h1s⟩⟩
      · have h1z : r1.start = Sum.inl z := by
          rcases (show r1.start = Sum.inl z ∨ r1.start = Sum.inr true by simpa [S1] using h1start) with h1 | h1
          · exact h1
          · exact (hsne (h0e.trans h1.symm)).elim
        rcases (show r1.finish = Sum.inl t ∨ r1.finish = Sum.inr false by simpa [S2] using h1fin) with h1t | h1d
        · have h0d : r0.finish = Sum.inr false := by
            rcases (show r0.finish = Sum.inl t ∨ r0.finish = Sum.inr false by simpa [S2] using h0fin) with h0 | h0
            · exact (hfne (h0.trans h1t.symm)).elim
            · exact h0
          exact ⟨X1, X0, hdis01.symm, hc1, hc0, Or.inl ⟨h1z ▸ h1s, h1t ▸ h1f, h0d ▸ h0f, h0e ▸ h0s⟩⟩
        · have h0t : r0.finish = Sum.inl t := by
            rcases (show r0.finish = Sum.inl t ∨ r0.finish = Sum.inr false by simpa [S2] using h0fin) with h0 | h0
            · exact h0
            · exact (hfne (h0.trans h1d.symm)).elim
          exact ⟨X1, X0, hdis01.symm, hc1, hc0, Or.inr ⟨h1z ▸ h1s, h0t ▸ h0f, h1d ▸ h1f, h0e ▸ h0s⟩⟩
    obtain ⟨X, Y, hXY, hXc, hYc, hlink⟩ := hcase
    obtain ⟨A', B', hAB', hdisAB', hA'c, hB'c, hclose⟩ :=
      rimQuotient_linked_bags_to_close G H R D E z t l hLR hDE hsep.1 hDn hEn
        (fun a ha b hb => hDc a b ha hb) (fun a ha b hb => hEc a b ha hb)
        X Y hXY hXc hYc hlink
    exact PaperFour.SeparatorTwoBlockLinkedMinorClose.separator_two_block_linked_minor_close
      G T A B U R L D E A' B' p q z t f hcrit hAB hT hA hnodup hTU hdisj hcard hind
      hzR htR hR hLR hRT hLT (fun a ha b hb => hconnR a b ha hb) hUDE hDU hEU hDE hsep
      (fun a ha b hb => hDc a b ha hb) (fun a ha b hb => hEc a b ha hb)
      (let ⟨a, ha, e⟩ := hDt; ⟨a, ha, t, Finset.mem_singleton_self t, e⟩)
      (let ⟨a, ha, e⟩ := hEz; ⟨a, ha, z, Finset.mem_singleton_self z, e⟩) hclosed
      (fun a ha b hb => hf a b ha hb) hfU hp hq hz ht hfR hfL hAB' hdisAB' hA'c hB'c hclose
  · simp only [C21.Linkage.CutBound, not_forall, not_le] at hcut
    obtain ⟨Lcut, Rcut, hLRcut, hsmall⟩ := hcut
    have hMle : (Lcut ∩ Rcut).card ≤ 1 := Nat.le_of_lt_succ hsmall
    obtain ⟨g, hgM⟩ : ∃ g : Fin G.n ⊕ Bool, Lcut ∩ Rcut ⊆ {g} := by
      by_cases hne : (Lcut ∩ Rcut).Nonempty
      · obtain ⟨g, hg⟩ := hne
        refine ⟨g, fun x hx => Finset.mem_singleton.mpr ((Finset.card_le_one.mp hMle) x hx g hg)⟩
      · refine ⟨Sum.inl z, fun x hx => (hne ⟨x, hx⟩).elim⟩
    have hgateQ : ∀ x y : Fin G.n ⊕ Bool,
        (x = Sum.inl z ∨ x = Sum.inr true) → (y = Sum.inl t ∨ y = Sum.inr false) →
        ¬ Within Q (fun v => v ≠ g) x y := by
      intro x y hx hy hpath
      have hxS1 : x ∈ S1 := by simpa [S1] using hx
      have hyS2 : y ∈ S2 := by simpa [S2] using hy
      have hstay : ∀ {b : Fin G.n ⊕ Bool},
          Within Q (fun v => v ≠ g) x b → b ∈ Lcut ∧ b ∉ Rcut := by
        intro b hb
        induction hb with
        | refl hbx =>
            have hxL : x ∈ Lcut := hLRcut.source hxS1
            have hxR : x ∉ Rcut := fun h =>
              hbx (Finset.mem_singleton.mp (hgM (Finset.mem_inter.mpr ⟨hxL, h⟩)))
            exact ⟨hxL, hxR⟩
        | step path e hby ih =>
            obtain ⟨haL, haR⟩ := ih
            have he_copy := e
            obtain ⟨_, a', ha'K, b', hb'K, _, hby', _⟩ := he_copy
            have hbW : _ ∈ W := Finset.mem_image.mpr ⟨b', hb'K, hby'⟩
            rw [← hLRcut.cover] at hbW
            rcases Finset.mem_union.mp hbW with hbL | hbR
            · exact ⟨hbL, fun hbR => hby (Finset.mem_singleton.mp (hgM (Finset.mem_inter.mpr ⟨hbL, hbR⟩)))⟩
            · exfalso
              have hbL : _ ∉ Lcut := fun hbL =>
                hby (Finset.mem_singleton.mp (hgM (Finset.mem_inter.mpr ⟨hbL, hbR⟩)))
              exact hLRcut.noCross _ haL haR _ hbR hbL e
      exact (hstay hpath).2 (hLRcut.target hyS2)
    obtain ⟨w, hwL, _, hgate⟩ :=
      rimQuotient_gate_on_rim G H R D E z t l hLR hDE hsep.1 g hgateQ
    have hzt : z ≠ t := fun h => by
      have := congrArg f h
      rw [hz, ht] at this
      exact (by decide : (2 : Fin 6) ≠ 3) this
    rcases hfL w hwL with hw2 | hw3
    · obtain ⟨hL1, hLt⟩ := path_erase_finish_conn G.graph l hl hzt
      have hL1' : ∀ a ∈ L.erase t, Within G.graph (fun v => v ∈ L.erase t) z a :=
        fun a ha => (hL1 a (by simpa [L] using ha)).mono (fun v hv => by simpa [L] using hv)
      have hLconn : ∀ a b : Fin G.n, a ∈ L.erase t → b ∈ L.erase t →
          Within G.graph (fun v => v ∈ L.erase t) a b :=
        fun a b ha hb => (hL1' a ha).reverse.trans (hL1' b hb)
      exact separator_gate_close G T A B U R L D E p q z t w f
        hcrit hA hAB hT hnodup hTU hdisj hR hLR hRT hLT hconnR hzR htR
        hf hfU hp hq hz ht hfR hfL hUDE hDU hEU hDE hsep hDc hEc hDt hclosed
        hLconn (let ⟨a, ha, e⟩ := hLt; ⟨a, (by simpa [L] using ha), e⟩) hwL hw2
        (fun x hx y hy => hgate x y (by simpa using hx) (by simpa using hy))
    · let f' : Fin G.n → Fin 6 := fun x => Equiv.swap (2 : Fin 6) 3 (f x)
      have hf' : ∀ a b : Fin G.n, a ∈ A ∪ T → b ∈ A ∪ T → G.graph.Adj a b → f' a ≠ f' b :=
        fun a b ha hb e he => hf a b ha hb e (Equiv.swap (2 : Fin 6) 3 |>.injective he)
      have hf'U : ∀ u' ∈ U, f' u' = 0 := fun u' hu' => by
        dsimp [f']; rw [hfU u' hu']; decide
      have hf'p : f' p = 1 := by dsimp [f']; rw [hp]; decide
      have hf'q : f' q = 1 := by dsimp [f']; rw [hq]; decide
      have hf't : f' t = 2 := by dsimp [f']; rw [ht]; decide
      have hf'z : f' z = 3 := by dsimp [f']; rw [hz]; decide
      have hf'R : ∀ x ∈ R, f' x = 1 ∨ f' x = 4 := fun x hx => by
        dsimp [f']
        rcases hfR x hx with h | h <;> rw [h]
        · exact Or.inl (by decide)
        · exact Or.inr (by decide)
      have hf'L : ∀ x ∈ L, f' x = 2 ∨ f' x = 3 := fun x hx => by
        dsimp [f']
        rcases hfL x hx with h | h <;> rw [h]
        · exact Or.inr (by decide)
        · exact Or.inl (by decide)
      have hf'w : f' w = 2 := by dsimp [f']; rw [hw3]; decide
      have hnodup' : [p, q, t, z].Nodup := by
        rcases List.nodup_cons.mp hnodup with ⟨hpqzt, hqzt⟩
        rcases List.nodup_cons.mp hqzt with ⟨hqzt', hzt'⟩
        rcases List.nodup_cons.mp hzt' with ⟨hzt'', _⟩
        refine List.nodup_cons.mpr ⟨fun h => hpqzt (by simpa [or_left_comm, or_comm] using h),
          List.nodup_cons.mpr ⟨fun h => hqzt' (by simpa [or_comm] using h),
            List.nodup_cons.mpr ⟨fun h => hzt'' (by simpa [eq_comm] using h), by simp⟩⟩⟩
      have hW_swap : ({p, q, t, z} : Finset (Fin G.n)) = {p, q, z, t} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
      have hTU' : T = U ∪ {p, q, t, z} := by
        rw [hTU, hW_swap]
      have hdisj' : Disjoint U {p, q, t, z} := by
        rwa [hW_swap]
      have hLT' : L ∩ T = {t, z} := by
        rw [hLT]
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
      have hDE' : E ∪ D ⊆ (A ∪ T) \ (R ∪ L) := by
        rw [Finset.union_comm]
        exact hDE
      have hUDE' : U ⊆ E ∪ D := by
        rw [Finset.union_comm]
        exact hUDE
      have hsep' : G.Separated E D := ⟨hsep.1.symm, fun a ha b hb e => hsep.2 b hb a ha e.symm⟩
      have hclosed' : ∀ F ∈ [E, D], ∀ a ∈ F, ∀ b ∈ A ∪ T, b ∉ F → G.graph.Adj a b → b ∈ R ∪ L :=
        fun F hF => hclosed F (by simpa [or_comm] using hF)
      have hLrev : ∀ x : Fin G.n, x ∈ l.reverse.support.toFinset ↔ x ∈ L := by
        intro x
        simp [L, SimpleGraph.Walk.support_reverse]
      obtain ⟨hL1, hLz⟩ := path_erase_finish_conn G.graph l.reverse hl.reverse hzt.symm
      have hL1' : ∀ a ∈ L.erase z, Within G.graph (fun v => v ∈ L.erase z) t a := by
        intro a ha
        have ha' : a ∈ l.reverse.support.toFinset.erase z :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, (hLrev a).mpr (Finset.mem_erase.mp ha).2⟩
        exact (hL1 a ha').mono (fun v hv =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, (hLrev v).mp (Finset.mem_erase.mp hv).2⟩)
      have hLz' : ∃ a ∈ L.erase z, G.graph.Adj a z := by
        obtain ⟨a, ha, e⟩ := hLz
        exact ⟨a, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, (hLrev a).mp (Finset.mem_erase.mp ha).2⟩, e⟩
      have hLconn' : ∀ a b : Fin G.n, a ∈ L.erase z → b ∈ L.erase z →
          Within G.graph (fun v => v ∈ L.erase z) a b :=
        fun a b ha hb => (hL1' a ha).reverse.trans (hL1' b hb)
      exact separator_gate_close G T A B U R L E D p q t z w f'
        hcrit hA hAB hT hnodup' hTU' hdisj' hR hLR hRT hLT' hconnR htR hzR
        hf' hf'U hf'p hf'q hf't hf'z hf'R hf'L hUDE' hEU hDU hDE' hsep' hEc hDc hEz hclosed'
        hLconn' hLz' hwL hf'w
        (fun x hx y hy hp => hgate y x (by simpa using hy) (by simpa using hx) hp.reverse)

end PaperFour.SeparatorThreeBlocksOnActualRims

#print axioms PaperFour.SeparatorThreeBlocksOnActualRims.separator_three_blocks_on_actual_rims
