import PaperFour.IntersectingRootedUseProfiles
import PaperFour.IsolatedCoarsePairExactFromDesignatedSplit
import PaperFour.IsolatedTwoPairDesignatedSpareCriticalSix
import PaperFour.RetainedColourFromOwnedCutPartition

namespace PaperFour.IntersectingAdjacentMoveFromTransportedHubs
open C21 C21.Graph Finset
open scoped Classical
private def transportedConn (G : Graph) (S : Finset (Fin G.n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Within G.graph (fun w => w ∈ S) x y

private def transportedHit (G : Graph) (S K : Finset (Fin G.n)) : Prop :=
  ∃ x ∈ S, ∃ y ∈ K, G.graph.Adj x y

private def transportedProper (G : Graph) (S : Finset (Fin G.n))
    (f : Fin G.n → Fin 6) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.graph.Adj x y → f x ≠ f y

private def transportedOwn (G : Graph) (A T X Y : Finset (Fin G.n)) : Prop :=
  ∃ f : Fin G.n → Fin 6, transportedProper G (A ∪ T) f ∧
    ∀ x ∈ T, ∀ y ∈ T,
      f x = f y ↔ x = y ∨ (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)

private theorem transported_bag_conn (G : Graph)
    (K S : Finset (Fin G.n)) (M : Fin G.n → Finset (Fin G.n))
    (hK : K.Nonempty) (hc : transportedConn G K)
    (hm : ∀ x ∈ S, transportedConn G (M x))
    (hh : ∀ x ∈ S, transportedHit G (M x) K) :
    transportedConn G (K ∪ S.biUnion M) := by
  obtain ⟨k, hk⟩ := hK
  have liftK : ∀ w ∈ K, w ∈ K ∪ S.biUnion M :=
    fun _ hw => Finset.mem_union.mpr (Or.inl hw)
  have liftM (x) (hx : x ∈ S) : ∀ w ∈ M x, w ∈ K ∪ S.biUnion M :=
    fun w hw => Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨x, hx, hw⟩))
  have reach : ∀ w ∈ K ∪ S.biUnion M,
      Within G.graph (fun s => s ∈ K ∪ S.biUnion M) w k := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact (hc w hw k hk).mono liftK
    · obtain ⟨x, hx, hwM⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨d, hd, e, he, hadj⟩ := hh x hx
      have path := (hm x hx w hwM d hd).mono (liftM x hx)
      exact (path.step hadj (liftK e he)).trans ((hc e he k hk).mono liftK)
  intro x hx y hy
  exact (reach x hx).trans (reach y hy).reverse

private theorem transported_coarse (G : Graph)
    (A B T X Y H L : Finset (Fin G.n)) (M : Fin G.n → Finset (Fin G.n))
    (a b : Fin G.n)
    (hcrit : SevenColour.CriticalAt 6 G) (hB : B.Nonempty)
    (hsep : G.Separated A B) (hT : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (hX : X ⊆ T) (hY : Y ⊆ T) (hXY : Disjoint X Y)
    (ha : a ∈ X) (hb : b ∈ Y)
    (hsX : G.graph.IsIndepSet (↑X : Set (Fin G.n)))
    (hsY : G.graph.IsIndepSet (↑Y : Set (Fin G.n)))
    (hHB : H ⊆ B) (hLB : L ⊆ B) (hHL : Disjoint H L)
    (hnH : H.Nonempty) (hnL : L.Nonempty)
    (hcH : transportedConn G H) (hcL : transportedConn G L)
    (hM : ∀ x ∈ T, x ∈ M x ∧ M x ⊆ insert x B ∧ transportedConn G (M x) ∧
      Disjoint (M x) H ∧ Disjoint (M x) L)
    (hdM : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (M x) (M y))
    (hhX : ∀ x ∈ X, transportedHit G (M x) H)
    (hhY : ∀ x ∈ Y, transportedHit G (M x) L) :
    ∃ f : Fin G.n → Fin 6, transportedProper G (A ∪ T) f ∧
      (∀ x ∈ X, ∀ y ∈ X, f x = f y) ∧
      (∀ x ∈ Y, ∀ y ∈ Y, f x = f y) := by
  have hbX : b ∉ X := fun h => Finset.disjoint_left.mp hXY h hb
  have hab : a ≠ b := fun e => hbX (e ▸ ha)
  have hba : b ≠ a := Ne.symm hab
  let r (x : Fin G.n) := if x ∈ X then a else if x ∈ Y then b else x
  let R := T.image r
  let F (i : Fin G.n) := T.filter (fun x => r x = i)
  let K (i : Fin G.n) := if i = a then H else if i = b then L else ∅
  let N (i : Fin G.n) := K i ∪ (F i).biUnion M
  have hrX (x) (hx : x ∈ X) : r x = a := by simp [r, hx]
  have hrY (x) (hx : x ∈ Y) : r x = b := by
    have hn : x ∉ X := fun h => Finset.disjoint_left.mp hXY h hx
    simp [r, hn, hx]
  have hrO (x) (hx : x ∉ X) (hy : x ∉ Y) : r x = x := by simp [r, hx, hy]
  have hrT (x) (hx : x ∈ T) : r x ∈ T := by
    by_cases h₁ : x ∈ X
    · rw [hrX x h₁]
      exact hX ha
    by_cases h₂ : x ∈ Y
    · rw [hrY x h₂]
      exact hY hb
    · rwa [hrO x h₁ h₂]
  have hRT : R ⊆ T := by
    intro i hi
    obtain ⟨x, hx, e⟩ := Finset.mem_image.mp hi
    rw [← e]
    exact hrT x hx
  have hfix (i) (hi : i ∈ R) : r i = i := by
    obtain ⟨x, hx, e⟩ := Finset.mem_image.mp hi
    rw [← e]
    by_cases h₁ : x ∈ X
    · simpa only [hrX x h₁] using hrX a ha
    by_cases h₂ : x ∈ Y
    · simpa only [hrY x h₂] using hrY b hb
    · exact congrArg r (hrO x h₁ h₂)
  have hFa : F a = X := by
    ext x
    change x ∈ T.filter (fun w => r w = a) ↔ x ∈ X
    rw [Finset.mem_filter]
    by_cases hx : x ∈ X
    · simp [hx, hX hx, hrX x hx]
    by_cases hy : x ∈ Y
    · simp [hx, hrY x hy, hba]
    · have hxa : x ≠ a := fun e => hx (e.symm ▸ ha)
      simp [hx, hrO x hx hy, hxa]
  have hFb : F b = Y := by
    ext x
    change x ∈ T.filter (fun w => r w = b) ↔ x ∈ Y
    rw [Finset.mem_filter]
    by_cases hy : x ∈ Y
    · simp [hy, hY hy, hrY x hy]
    by_cases hx : x ∈ X
    · simp [hy, hrX x hx, hab]
    · have hxb : x ≠ b := fun e => hy (e.symm ▸ hb)
      simp [hy, hrO x hx hy, hxb]
  have hFi (i) (hi : i ∈ R) (hia : i ≠ a) (hib : i ≠ b) : F i = {i} := by
    ext x
    change x ∈ T.filter (fun w => r w = i) ↔ x ∈ ({i} : Finset (Fin G.n))
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, he⟩
      by_cases h₁ : x ∈ X
      · exact (hia (he.symm.trans (hrX x h₁))).elim
      by_cases h₂ : x ∈ Y
      · exact (hib (he.symm.trans (hrY x h₂))).elim
      · exact (hrO x h₁ h₂).symm.trans he
    · intro he
      rw [he]
      exact ⟨hRT hi, hfix i hi⟩
  have hKB (i) : K i ⊆ B := by
    by_cases hia : i = a
    · simpa [K, hia] using hHB
    by_cases hib : i = b
    · simpa [K, hib, hba] using hLB
    · simp [K, hia, hib]
  have hKM (i x) (hx : x ∈ T) : Disjoint (K i) (M x) := by
    by_cases hia : i = a
    · simpa [K, hia] using (hM x hx).2.2.2.1.symm
    by_cases hib : i = b
    · simpa [K, hib, hba] using (hM x hx).2.2.2.2.symm
    · simp [K, hia, hib]
  have hKK (i j) (hij : i ≠ j) : Disjoint (K i) (K j) := by
    by_cases hia : i = a
    · have hja : j ≠ a := fun e => hij (hia.trans e.symm)
      by_cases hjb : j = b
      · simpa [K, hia, hjb, hba] using hHL
      · simp [K, hia, hja, hjb]
    by_cases hib : i = b
    · have hjb : j ≠ b := fun e => hij (hib.trans e.symm)
      by_cases hja : j = a
      · simpa [K, hib, hba, hja] using hHL.symm
      · simp [K, hib, hja, hjb]
    · simp [K, hia, hib]
  have hN (i w) : w ∈ N i ↔ w ∈ K i ∨ ∃ x ∈ T, r x = i ∧ w ∈ M x := by
    simp only [N, F, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, and_assoc]
  have hNT (i w) (hw : w ∈ T) : w ∈ N i ↔ r w = i := by
    rw [hN]
    constructor
    · rintro (hk | ⟨x, hx, hxi, hm⟩)
      · exact (((hT w).mp hw).2 (hKB i hk)).elim
      · rcases Finset.mem_insert.mp ((hM x hx).2.1 hm) with e | hwB
        · simpa only [e] using hxi
        · exact (((hT w).mp hw).2 hwB).elim
    · intro e
      exact Or.inr ⟨w, hw, e, (hM w hw).1⟩
  have hNS (i) : N i ⊆ B ∪ T := by
    intro w hw
    rcases (hN i w).mp hw with hk | ⟨x, hx, _, hm⟩
    · exact Finset.mem_union.mpr (Or.inl (hKB i hk))
    · rcases Finset.mem_insert.mp ((hM x hx).2.1 hm) with e | hwB
      · exact Finset.mem_union.mpr (Or.inr (e.symm ▸ hx))
      · exact Finset.mem_union.mpr (Or.inl hwB)
  have hNC (i) (hi : i ∈ R) : transportedConn G (N i) := by
    by_cases hia : i = a
    · subst i
      simpa [N, K, hFa] using
        (transported_bag_conn G H X M hnH hcH
          (fun x hx => (hM x (hX hx)).2.2.1) hhX)
    by_cases hib : i = b
    · subst i
      simpa [N, K, hba, hFb] using
        (transported_bag_conn G L Y M hnL hcL
          (fun x hx => (hM x (hY hx)).2.2.1) hhY)
    · have he : N i = M i := by
        ext w
        simp [N, K, hia, hib, hFi i hi hia hib]
      rw [he]
      exact (hM i (hRT hi)).2.2.1
  have hNI (i) (hi : i ∈ R) : G.graph.IsIndepSet (↑(N i ∩ T) : Set (Fin G.n)) := by
    have he : N i ∩ T = F i := by
      ext w
      change w ∈ N i ∩ T ↔ w ∈ T.filter (fun x => r x = i)
      rw [Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨hn, ht⟩ => ⟨ht, (hNT i w ht).mp hn⟩,
        fun ⟨ht, hr⟩ => ⟨(hNT i w ht).mpr hr, ht⟩⟩
    rw [he]
    by_cases hia : i = a
    · rwa [hia, hFa]
    by_cases hib : i = b
    · rwa [hib, hFb]
    · rw [hFi i hi hia hib]
      intro x hx y hy hxy
      have ex : x = i := Finset.mem_singleton.mp (show x ∈ ({i} : Finset (Fin G.n)) from hx)
      have ey : y = i := Finset.mem_singleton.mp (show y ∈ ({i} : Finset (Fin G.n)) from hy)
      exact (hxy (ex.trans ey.symm)).elim
  have hND (i j) (hij : i ≠ j) : Disjoint (N i) (N j) := by
    refine Finset.disjoint_left.mpr ?_
    intro w hwI hwJ
    rcases (hN i w).mp hwI with hkI | ⟨x, hx, hxi, hwX⟩
    · rcases (hN j w).mp hwJ with hkJ | ⟨y, hy, hyj, hwY⟩
      · exact Finset.disjoint_left.mp (hKK i j hij) hkI hkJ
      · exact Finset.disjoint_left.mp (hKM i y hy) hkI hwY
    · rcases (hN j w).mp hwJ with hkJ | ⟨y, hy, hyj, hwY⟩
      · exact Finset.disjoint_left.mp (hKM j x hx) hkJ hwX
      · have hxy : x ≠ y := fun e => hij (hxi.symm.trans ((congrArg r e).trans hyj))
        exact Finset.disjoint_left.mp (hdM x hx y hy hxy) hwX hwY
  have hBAT : Disjoint B (A ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro w hwB hw
    rcases Finset.mem_union.mp hw with hwA | hwT
    · exact Finset.disjoint_left.mp hsep.1 hwA hwB
    · exact ((hT w).mp hwT).2 hwB
  have hAT : Disjoint A T :=
    Finset.disjoint_left.mpr (fun _ hwA hwT => ((hT _).mp hwT).1 hwA)
  obtain ⟨f, hf, hfEq, _⟩ :=
    RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G B A T R r N hcrit hBAT hAT hB hRT
      (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩) hfix
      (fun i hi => ⟨hNS i, fun x hx => hNT i x hx, hNC i hi, hNI i hi⟩)
      (fun i _ j _ hij => hND i j hij)
  exact ⟨f, hf,
    fun x hx y hy => hfEq x (hX hx) y (hX hy) ((hrX x hx).trans (hrX y hy).symm),
    fun x hx y hy => hfEq x (hY hx) y (hY hy) ((hrY x hx).trans (hrY y hy).symm)⟩
private theorem transported_exact (G : Graph) (A B T X : Finset (Fin G.n))
    (a b p q : Fin G.n)
    (hcrit : SevenColour.CriticalAt 6 G) (hk : KConnected 7 G)
    (hA : A.Nonempty) (hB : B.Nonempty) (hsep : G.Separated A B)
    (hT : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (hn : [a,b,p,q].Nodup) (he : T = X ∪ {a,b,p,q})
    (hd : Disjoint X {a,b,p,q}) (hc : X.card = 3)
    (hs : G.graph.IsIndepSet (↑X : Set (Fin G.n)))
    (hcap : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (hint : ∀ I J : Finset (Fin G.n), I ⊆ T → J ⊆ T →
      I.card = 3 → J.card = 3 → G.graph.IsIndepSet (↑I : Set (Fin G.n)) →
      G.graph.IsIndepSet (↑J : Set (Fin G.n)) → ¬ Disjoint I J)
    (hcoarse : ∃ f : Fin G.n → Fin 6, transportedProper G (A ∪ T) f ∧
      (∀ x ∈ X, ∀ y ∈ X, f x = f y) ∧ f a = f b) :
    transportedOwn G A T X {a,b} := by
  have hXT : X ⊆ T := by
    rw [he]
    exact fun _ hx => Finset.mem_union.mpr (Or.inl hx)
  have hno : ∀ I ⊆ ({a,b,p,q} : Finset (Fin G.n)),
      I.card = 3 → ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
    intro I hI hIc hIs
    have hIT : I ⊆ T := by
      rw [he]
      exact fun _ hx => Finset.mem_union.mpr (Or.inr (hI hx))
    exact hint X I hXT hIT hc hIc hs hIs
      (Finset.disjoint_left.mpr (fun _ hx hy => Finset.disjoint_left.mp hd hx (hI hy)))
  obtain ⟨f, hf, hfX, hfab⟩ := hcoarse
  refine IsolatedCoarsePairExactFromDesignatedSplit.isolated_coarse_pair_exact_from_designated_split
    G (A ∪ T) T X a b p q f hn (fun _ hx => Finset.mem_union.mpr (Or.inr hx))
    he hd hc hcap hno hf hfX hfab ?_
  intro g hg hgX hga hgb hgp hgq _ _
  exact IsolatedTwoPairDesignatedSpareCriticalSix.isolated_two_pair_designated_spare_critical_six
    G T A B X a b p q g hcrit hk hsep hT hA hB hn he hd hc hcap hno hg hgX hga hgb hgp hgq

private theorem transported_pair_stable (G : Graph) (a b : Fin G.n)
    (h : ¬ G.graph.Adj a b) :
    G.graph.IsIndepSet (↑({a,b} : Finset (Fin G.n)) : Set (Fin G.n)) := by
  intro x hx y hy hxy hadj
  change x ∈ ({a,b} : Finset (Fin G.n)) at hx
  change y ∈ ({a,b} : Finset (Fin G.n)) at hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with ex | ex <;> rcases hy with ey | ey <;>
    rw [ex, ey] at hxy hadj
  · exact hxy rfl
  · exact h hadj
  · exact h hadj.symm
  · exact hxy rfl

theorem intersecting_adjacent_move_from_transported_hubs : ∀ (G : Graph) (T A B H L : Finset (Fin G.n)) (M : Fin G.n → Finset (Fin G.n)) (p q z t u v c : Fin G.n), let U : Finset (Fin G.n) := {u,v,c}; let V : Finset (Fin G.n) := {t,v,c}; let stable := fun (I : Finset (Fin G.n)) => G.graph.IsIndepSet (↑I : Set (Fin G.n)); let conn := fun (I : Finset (Fin G.n)) => ∀ a b : Fin G.n, a ∈ I → b ∈ I → Within G.graph (fun (w : Fin G.n) => w ∈ I) a b; let hit := fun (I J : Finset (Fin G.n)) => ∃ a b : Fin G.n, a ∈ I ∧ b ∈ J ∧ G.graph.Adj a b; let own := fun (X Y : Finset (Fin G.n)) => ∃ f : Fin G.n → Fin 6, (∀ a b : Fin G.n, a ∈ A ∪ T → b ∈ A ∪ T → G.graph.Adj a b → f a ≠ f b) ∧ ∀ a b : Fin G.n, a ∈ T → b ∈ T → (f a = f b ↔ a = b ∨ (a ∈ X ∧ b ∈ X) ∨ (a ∈ Y ∧ b ∈ Y)); SevenColour.CriticalAt 6 G → KConnected 7 G → A.Nonempty → B.Nonempty → G.Separated A B → (∀ a : Fin G.n, a ∈ T ↔ a ∉ A ∧ a ∉ B) → [p,q,z,t,u,v,c].Nodup → T = {p,q,z,t,u,v,c} → stable U → stable V → ¬ G.graph.Adj t z → ¬ G.graph.Adj u z → (∀ I : Finset (Fin G.n), I ⊆ T → stable I → I.card ≤ 3) → (∀ I J : Finset (Fin G.n), I ⊆ T → J ⊆ T → I.card = 3 → J.card = 3 → stable I → stable J → ¬ Disjoint I J) → H ⊆ B → L ⊆ B → Disjoint H L → conn H → conn L → hit H L → (∀ a : Fin G.n, a ∈ T → a ∈ M a ∧ M a ⊆ insert a B ∧ conn (M a) ∧ Disjoint (M a) H ∧ Disjoint (M a) L ∧ (hit (M a) H ∨ hit (M a) L)) → (∀ a b : Fin G.n, a ∈ T → b ∈ T → a ≠ b → Disjoint (M a) (M b)) → (∀ a : Fin G.n, a ∈ U → hit (M a) H ∧ hit (M a) L) → own U {t,z} ∨ own V {u,z} := by
  intro G T A B H L M p q z t u v c U V stable conn hit own
  intro hcrit hk hA hB hsep hT hn hTe hU hV htz huz hcap hint
    hHB hLB hHL hcH hcL hhHL hM hdM hboth
  have toHit (I J : Finset (Fin G.n)) (h : hit I J) : transportedHit G I J := by
    obtain ⟨x, y, hx, hy, he⟩ := h
    exact ⟨x, hx, y, hy, he⟩
  obtain ⟨x, hx, y, hy, _⟩ := toHit H L hhHL
  have hnH : H.Nonempty := ⟨x, hx⟩
  have hnL : L.Nonempty := ⟨y, hy⟩
  have hbags : ∀ w ∈ T, w ∈ M w ∧ M w ⊆ insert w B ∧ transportedConn G (M w) ∧
      Disjoint (M w) H ∧ Disjoint (M w) L := by
    intro w hw
    obtain ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := hM w hw
    exact ⟨h₁, h₂, fun i hi j hj => h₃ i j hi hj, h₄, h₅⟩
  have hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (M i) (M j) :=
    fun i hi j hj hij => hdM i j hi hj hij
  have cH : transportedConn G H := fun i hi j hj => hcH i j hi hj
  have cL : transportedConn G L := fun i hi j hj => hcL i j hi hj
  have build (X : Finset (Fin G.n)) (d a b : Fin G.n)
      (hd : d ∈ X) (hsX : stable X) (hc : X.card = 3)
      (hab : ¬ G.graph.Adj a b) (hfour : [a,b,p,q].Nodup)
      (he : T = X ∪ {a,b,p,q}) (hdis : Disjoint X {a,b,p,q})
      (hcontacts :
        ((∀ w ∈ X, hit (M w) H) ∧ (∀ w ∈ ({a,b} : Finset (Fin G.n)), hit (M w) L)) ∨
        ((∀ w ∈ X, hit (M w) L) ∧ (∀ w ∈ ({a,b} : Finset (Fin G.n)), hit (M w) H))) :
      own X {a,b} := by
    let Y : Finset (Fin G.n) := {a,b}
    have hYW : Y ⊆ ({a,b,p,q} : Finset (Fin G.n)) := by
      intro w hw
      simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      exact hw.elim Or.inl (fun e => Or.inr (Or.inl e))
    have hXT : X ⊆ T := by
      rw [he]
      exact fun _ hw => Finset.mem_union.mpr (Or.inl hw)
    have hYT : Y ⊆ T := by
      rw [he]
      exact fun _ hw => Finset.mem_union.mpr (Or.inr (hYW hw))
    have hXY : Disjoint X Y :=
      Finset.disjoint_left.mpr (fun _ hw hz => Finset.disjoint_left.mp hdis hw (hYW hz))
    have haY : a ∈ Y := by simp [Y]
    have hbY : b ∈ Y := by simp [Y]
    have hsY : stable Y := transported_pair_stable G a b hab
    have hcoarse : ∃ f : Fin G.n → Fin 6, transportedProper G (A ∪ T) f ∧
        (∀ i ∈ X, ∀ j ∈ X, f i = f j) ∧ (∀ i ∈ Y, ∀ j ∈ Y, f i = f j) := by
      rcases hcontacts with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact transported_coarse G A B T X Y H L M d a hcrit hB hsep hT
          hXT hYT hXY hd haY hsX hsY hHB hLB hHL hnH hnL cH cL hbags hdisj
          (fun w hw => toHit _ _ (h₁ w hw)) (fun w hw => toHit _ _ (h₂ w hw))
      · exact transported_coarse G A B T X Y L H M d a hcrit hB hsep hT
          hXT hYT hXY hd haY hsX hsY hLB hHB hHL.symm hnL hnH cL cH
          (fun w hw => ⟨(hbags w hw).1, (hbags w hw).2.1, (hbags w hw).2.2.1,
            (hbags w hw).2.2.2.2, (hbags w hw).2.2.2.1⟩) hdisj
          (fun w hw => toHit _ _ (h₁ w hw)) (fun w hw => toHit _ _ (h₂ w hw))
    obtain ⟨f, hf, hfX, hfY⟩ := hcoarse
    obtain ⟨g, hg, hgEq⟩ := transported_exact G A B T X a b p q hcrit hk hA hB hsep hT
      hfour he hdis hc hsX hcap hint ⟨f, hf, hfX, hfY a haY b hbY⟩
    exact ⟨g, fun i j hi hj => hg i hi j hj, fun i j hi hj => hgEq i hi j hj⟩
  have hne : p ≠ q ∧ p ≠ z ∧ p ≠ t ∧ p ≠ u ∧ p ≠ v ∧ p ≠ c ∧
      q ≠ z ∧ q ≠ t ∧ q ≠ u ∧ q ≠ v ∧ q ≠ c ∧
      z ≠ t ∧ z ≠ u ∧ z ≠ v ∧ z ≠ c ∧
      t ≠ u ∧ t ≠ v ∧ t ≠ c ∧ u ≠ v ∧ u ≠ c ∧ v ≠ c := by
    simpa [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hn
  obtain ⟨hpq, hpz, hpt, hpu, hpv, hpc, hqz, hqt, hqu, hqv, hqc,
    hzt, hzu, hzv, hzc, htu, htv, htc, huv, huc, hvc⟩ := hne
  have hsplitU : T = U ∪ {t,z,p,q} := by
    rw [hTe]
    ext w
    simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      or_assoc, or_left_comm, or_comm]
  have hsplitV : T = V ∪ {u,z,p,q} := by
    rw [hTe]
    ext w
    simp only [V, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      or_assoc, or_left_comm, or_comm]
  have hdU : Disjoint U ({t,z,p,q} : Finset (Fin G.n)) := by
    refine Finset.disjoint_left.mpr ?_
    intro w hw hz
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hw hz
    rcases hw with e | e | e <;> rw [e] at hz <;>
      simp only [Ne.symm htu, Ne.symm hzu, Ne.symm hpu, Ne.symm hqu,
        Ne.symm htv, Ne.symm hzv, Ne.symm hpv, Ne.symm hqv,
        Ne.symm htc, Ne.symm hzc, Ne.symm hpc, Ne.symm hqc, or_false] at hz
  have hdV : Disjoint V ({u,z,p,q} : Finset (Fin G.n)) := by
    refine Finset.disjoint_left.mpr ?_
    intro w hw hz
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hw hz
    rcases hw with e | e | e <;> rw [e] at hz <;>
      simp only [htu, Ne.symm hzt, Ne.symm hpt, Ne.symm hqt,
        Ne.symm huv, Ne.symm hzv, Ne.symm hpv, Ne.symm hqv,
        Ne.symm huc, Ne.symm hzc, Ne.symm hpc, Ne.symm hqc, or_false] at hz
  have hvC : v ∉ ({c} : Finset (Fin G.n)) := by simpa only [Finset.mem_singleton] using hvc
  have huVC : u ∉ ({v,c} : Finset (Fin G.n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨huv, huc⟩
  have htVC : t ∉ ({v,c} : Finset (Fin G.n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨htv, htc⟩
  have hcU : U.card = 3 := by
    change (insert u (insert v ({c} : Finset (Fin G.n)))).card = 3
    rw [Finset.card_insert_of_notMem huVC, Finset.card_insert_of_notMem hvC,
      Finset.card_singleton]
  have hcV : V.card = 3 := by
    change (insert t (insert v ({c} : Finset (Fin G.n)))).card = 3
    rw [Finset.card_insert_of_notMem htVC, Finset.card_insert_of_notMem hvC,
      Finset.card_singleton]
  have hfourU : [t,z,p,q].Nodup := by
    simp [List.nodup_cons, List.mem_cons, not_or, Ne.symm hzt, Ne.symm hpt,
      Ne.symm hqt, Ne.symm hpz, Ne.symm hqz, hpq]
  have hfourV : [u,z,p,q].Nodup := by
    simp [List.nodup_cons, List.mem_cons, not_or, Ne.symm hzu, Ne.symm hpu,
      Ne.symm hqu, Ne.symm hpz, Ne.symm hqz, hpq]
  have contactPair (K : Finset (Fin G.n)) (a b : Fin G.n)
      (ha : hit (M a) K) (hb : hit (M b) K) :
      ∀ w ∈ ({a,b} : Finset (Fin G.n)), hit (M w) K := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    exact hw.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
  have contactV (K : Finset (Fin G.n))
      (ht : hit (M t) K) (hv : hit (M v) K) (hc : hit (M c) K) :
      ∀ w ∈ V, hit (M w) K := by
    intro w hw
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with e | e | e
    · exact e.symm ▸ ht
    · exact e.symm ▸ hv
    · exact e.symm ▸ hc
  have huU : u ∈ U := by simp [U]
  have htV : t ∈ V := by simp [V]
  have hu := hboth u huU
  have hv := hboth v (by simp [U])
  have hc := hboth c (by simp [U])
  have htT : t ∈ T := by rw [hTe]; simp
  have hzT : z ∈ T := by rw [hTe]; simp
  rcases (hM t htT).2.2.2.2.2 with htH | htL <;>
    rcases (hM z hzT).2.2.2.2.2 with hzH | hzL
  · exact Or.inl (build U u t z huU hU hcU htz hfourU hsplitU hdU
      (Or.inr ⟨fun w hw => (hboth w hw).2, contactPair H t z htH hzH⟩))
  · exact Or.inr (build V t u z htV hV hcV huz hfourV hsplitV hdV
      (Or.inl ⟨contactV H htH hv.1 hc.1, contactPair L u z hu.2 hzL⟩))
  · exact Or.inr (build V t u z htV hV hcV huz hfourV hsplitV hdV
      (Or.inr ⟨contactV L htL hv.2 hc.2, contactPair H u z hu.1 hzH⟩))
  · exact Or.inl (build U u t z huU hU hcU htz hfourU hsplitU hdU
      (Or.inl ⟨fun w hw => (hboth w hw).1, contactPair L t z htL hzL⟩))

end PaperFour.IntersectingAdjacentMoveFromTransportedHubs

#print axioms PaperFour.IntersectingAdjacentMoveFromTransportedHubs.intersecting_adjacent_move_from_transported_hubs
