import PaperFour.CElevenMiddleForestCompletion
import PaperFour.CElevenOuterCycleLeafCompletions
import PaperFour.CompletionSinglePropagation
import PaperFour.WalkCompleteC11
import PaperFour.TransportedFinishWithIndependentAbsorptionLabels
import PaperFour.RootUnion
import PaperFour.BagModel

namespace PaperFour.CElevenFinishUsingSavedCycleEdge
open C21 C21.Graph Finset
open scoped Classical
theorem celeven_finish_using_saved_cycle_edge : ∀ (G : Graph) (A B T H L : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (P : Fin 7 → Finset (Fin G.n)) (q₀ : Fin 7 × Fin 7) (g : Fin G.n → Fin 6), Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → Disjoint A B → Disjoint A T → Disjoint B T → let E : Finset (Fin 7 × Fin 7) := {(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)}; (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (∀ i : Fin 7, t i ∈ P i ∧ P i ⊆ insert (t i) B) → (∀ i j : Fin 7, i ≠ j → Disjoint (P i) (P j)) → (∀ i : Fin 7, ∀ x ∈ P i, ∀ y ∈ P i, Within G.graph (fun z => z ∈ P i) x y) → H ⊆ B → L ⊆ B → Disjoint H L → (∀ i : Fin 7, Disjoint (P i) H ∧ Disjoint (P i) L) → (∀ V ∈ [H,L], ∀ x ∈ V, ∀ y ∈ V, Within G.graph (fun z => z ∈ V) x y) → let touch := fun (V W : Finset (Fin G.n)) => ∃ x ∈ V, ∃ y ∈ W, G.graph.Adj x y; touch H L → touch H (P 5) → (∀ i ∈ ({0,1,3} : Finset (Fin 7)), touch H (P i) ∧ touch L (P i)) → (∀ i : Fin 7, touch H (P i) ∨ touch L (P i)) → let owns := fun (m : Finset (Fin 7 × Fin 7)) (f : Fin G.n → Fin 6) => (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i,j) ∈ m)); let linked := fun (m : Finset (Fin 7 × Fin 7)) => ∃ Q : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ e ∈ m, Q e ⊆ A ∪ T ∧ Q e ∩ T = {t e.1,t e.2} ∧ (∀ x ∈ Q e, ∀ y ∈ Q e, Within G.graph (fun z => z ∈ Q e) x y)) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (Q e) (Q p)); q₀ ∈ E → owns {q₀} g → (∀ q e p : Fin 7 × Fin 7, q ∈ E → e ∈ E → p ∈ E → [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → (¬ ∃ f : Fin G.n → Fin 6, owns {q,e} f) ∧ ¬ linked {q,e,p}) → let F : Finset (Fin 5 × Fin 5) := {(0,2),(0,3),(1,2),(1,3),(2,4)}; (∀ (U : Finset (Fin G.n)) (r : Fin 5 → Fin G.n) (c : Fin G.n → Fin 5) (K : SimpleGraph (Fin 5)), (∀ a b : Fin 5, K.Adj a b ↔ (a,b) ∈ F ∨ (b,a) ∈ F) → (∀ a : Fin 5, r a ∈ U ∧ c (r a) = a) → (∀ x ∈ U, ∀ y ∈ U, G.graph.Adj x y → c x ≠ c y) → (∀ e ∈ F, Within G.graph (fun z => z ∈ U ∧ (c z = e.1 ∨ c z = e.2)) (r e.1) (r e.2)) → ∃ N : C21.Model K G.graph, (∀ a : Fin 5, N.bag a (r a)) ∧ (∀ (a : Fin 5) (z : Fin G.n), N.bag a z → z ∈ U)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G A B T H L t P q₀ g ht htT hAB hAT hBT E hE hP hPd hPc
    hHB hLB hHL hPdHL hHLc touch htouch hH5 hboth hsees owns linked
    hq₀ hg hforce F hF
  let edge (i j : Fin 7) : Fin 7 × Fin 7 := if i < j then (i,j) else (j,i)
  let lift (e : Fin 7 × Fin 7) : Finset (Fin G.n) := {t e.1,t e.2}
  have liftEdge (i j : Fin 7) : lift (edge i j) = {t i,t j} := by
    by_cases h : i < j
    · simp [edge, lift, h]
    · ext z
      simp [edge, lift, h, or_comm]
  have liftInj (i j : Fin 7) (hij : i < j) (e : Fin 7 × Fin 7) (he : e ∈ E)
      (h : lift (i,j) = lift e) : (i,j) = e := by
    have he' := ((hE e.1 e.2).mp he).1
    have hi : i = e.1 ∨ i = e.2 := by
      have hm : t i ∈ lift e := by rw [← h]; simp [lift]
      simpa only [lift, mem_insert, mem_singleton, ht.eq_iff] using hm
    have hj : j = e.1 ∨ j = e.2 := by
      have hm : t j ∈ lift e := by rw [← h]; simp [lift]
      simpa only [lift, mem_insert, mem_singleton, ht.eq_iff] using hm
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · omega
    · exact Prod.ext hi hj
    · omega
    · omega
  let exactOn (m : Finset (Finset (Fin G.n))) (f : Fin G.n → Fin 6) :=
    (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (f x = f y ↔ {x,y} ∈ m)
  have exactImage (m : Finset (Fin 7 × Fin 7)) (hm : m ⊆ E) (f : Fin G.n → Fin 6) :
      owns m f ↔ exactOn (m.image lift) f := by
    have memImage (i j : Fin 7) (hij : i < j) :
        ({t i,t j} : Finset (Fin G.n)) ∈ m.image lift ↔ (i,j) ∈ m := by
      constructor
      · intro h
        obtain ⟨e, he, heq⟩ := mem_image.mp h
        have h' := liftInj i j hij e (hm he) heq.symm
        rwa [h']
      · intro h
        exact mem_image.mpr ⟨(i,j), h, rfl⟩
    constructor
    · intro hf
      refine ⟨hf.1, ?_⟩
      intro x hx y hy hxy
      obtain ⟨i, rfl⟩ := (htT x).mp hx
      obtain ⟨j, rfl⟩ := (htT y).mp hy
      rcases lt_or_gt_of_ne (fun h : i = j => hxy (congrArg t h)) with hij | hji
      · exact (hf.2 i j hij).trans (memImage i j hij).symm
      · have hs : ({t i,t j} : Finset (Fin G.n)) = {t j,t i} := by
          ext z
          simp [or_comm]
        rw [hs]
        exact (Iff.intro Eq.symm Eq.symm).trans
          ((hf.2 j i hji).trans (memImage j i hji).symm)
    · intro hf
      refine ⟨hf.1, fun i j hij => ?_⟩
      exact (hf.2 _ ((htT _).mpr ⟨i,rfl⟩) _ ((htT _).mpr ⟨j,rfl⟩)
        (fun h => (ne_of_lt hij) (ht h))).trans (memImage i j hij)
  have nonadj (i j : Fin 7) (he : edge i j ∈ E) : ¬ G.graph.Adj (t i) (t j) := by
    by_cases hij : i < j
    · exact ((hE i j).mp (by simpa [edge, hij] using he)).2
    · intro h
      exact ((hE j i).mp (by simpa [edge, hij] using he)).2 h.symm
  have swapTail (a b c d e f : Fin 7) (h : [a,b,c,d,e,f].Nodup) :
      [a,b,e,f,c,d].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true] at h ⊢
    rcases h with ⟨⟨hab,hac,had,hae,haf⟩,⟨hbc,hbd,hbe,hbf⟩,
      ⟨hcd,hce,hcf⟩,⟨hde,hdf⟩,hef⟩
    exact ⟨⟨hab,hae,haf,hac,had⟩,⟨hbe,hbf,hbc,hbd⟩,
      ⟨hef,fun h => hce h.symm,fun h => hde h.symm⟩,
      ⟨fun h => hcf h.symm,fun h => hdf h.symm⟩,hcd⟩
  let S (q : Fin 7 × Fin 7) := ∃ f, owns {q} f
  have hop (a b c d x y z : Fin 7)
      (cert :
        [a,b,c,d,x,y,z].Nodup ∧
        ({a,b,c,d,x,y,z} : Finset (Fin 7)) = univ ∧
        edge a b ∈ E ∧ edge c d ∈ E ∧ edge x y ∈ E ∧ edge x z ∈ E ∧
        [(edge x y).1,(edge x y).2,(edge a b).1,(edge a b).2,
          (edge c d).1,(edge c d).2].Nodup ∧
        [(edge x z).1,(edge x z).2,(edge a b).1,(edge a b).2,
          (edge c d).1,(edge c d).2].Nodup ∧
        edge a b ≠ edge c d ∧ edge a b ≠ edge x y ∧ edge c d ≠ edge x y ∧
        edge a b ≠ edge x z ∧ edge c d ≠ edge x z) :
      S (edge x y) → S (edge x z) := by
    rcases cert with ⟨hn,hcover,he,hp,hq,hr,hny,hnz,hep,hey,hpy,hez,hpz⟩
    let e := edge a b
    let p := edge c d
    let q := edge x y
    let r := edge x z
    have hverts : ({t a,t b,t c,t d,t x,t y,t z} : Finset (Fin G.n)) = T := by
      calc
        _ = ({a,b,c,d,x,y,z} : Finset (Fin 7)).image t := by simp
        _ = T := by
          rw [hcover]
          ext v
          simp [mem_image, htT]
    have hn' : [t a,t b,t c,t d,t x,t y,t z].Nodup := by
      first
      | exact hn.map ht
      | exact List.Nodup.map ht hn
      | simpa [List.nodup_cons, ht.eq_iff] using hn
    have subOne (k : Fin 7 × Fin 7) (hk : k ∈ E) : {k} ⊆ E := by
      intro s hs
      rw [mem_singleton.mp hs]
      exact hk
    have ban (k : Fin 7 × Fin 7) (hk : k ∈ E) (hb : ¬ ∃ f, owns {q,k} f) :
        ¬ ∃ f, exactOn {lift q,lift k} f := by
      rintro ⟨f,hf⟩
      have hsub : ({q,k} : Finset (Fin 7 × Fin 7)) ⊆ E := by
        intro s hs
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with hs | hs
        · rw [hs]; exact hq
        · rw [hs]; exact hk
      apply hb
      refine ⟨f, (exactImage {q,k} hsub f).mpr ?_⟩
      simpa only [image_insert, image_singleton] using hf
    have bane : ¬ ∃ f, exactOn {{t x,t y},{t a,t b}} f := by
      simpa only [q,e,liftEdge] using ban e he (hforce q e p hq he hp hny).1
    have banp : ¬ ∃ f, exactOn {{t x,t y},{t c,t d}} f := by
      have hpne : [q.1,q.2,p.1,p.2,e.1,e.2].Nodup :=
        swapTail q.1 q.2 e.1 e.2 p.1 p.2 hny
      simpa only [q,p,liftEdge] using ban p hp (hforce q p e hq hp he hpne).1
    have unlinked (w : Fin 7) (hw : edge x w ∈ E)
        (hnw : [(edge x w).1,(edge x w).2,e.1,e.2,p.1,p.2].Nodup)
        (hew : e ≠ edge x w) (hpw : p ≠ edge x w) :
        ¬ ∃ X Y Z : Finset (Fin G.n),
          X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Z ⊆ A ∪ T ∧
          Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
          X ∩ T = {t a,t b} ∧ Y ∩ T = {t c,t d} ∧ Z ∩ T = {t x,t w} ∧
          ∀ V : Finset (Fin G.n), V = X ∨ V = Y ∨ V = Z →
            ∀ i ∈ V, ∀ j ∈ V, Within G.graph (fun k => k ∈ V) i j := by
      rintro ⟨X,Y,Z,hX,hY,hZ,hXY,hXZ,hYZ,hXT,hYT,hZT,hconn⟩
      apply (hforce (edge x w) e p hw he hp hnw).2
      let Q := fun k => if k = e then X else if k = p then Y else Z
      have hQe : Q e = X := by simp [Q]
      have hQp : Q p = Y := by
        have hpe : p ≠ e := Ne.symm hep
        simp [Q,hpe]
      have hQw : Q (edge x w) = Z := by simp [Q,hew.symm,hpw.symm]
      have ex : X ∩ T = lift e := by simpa only [e,liftEdge] using hXT
      have ey : Y ∩ T = lift p := by simpa only [p,liftEdge] using hYT
      have ez : Z ∩ T = lift (edge x w) := by simpa only [liftEdge] using hZT
      refine ⟨Q, ?_, ?_⟩
      · intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with hk | hk | hk <;> subst k
        · rw [hQw]
          exact ⟨hZ,ez,hconn Z (Or.inr (Or.inr rfl))⟩
        · rw [hQe]
          exact ⟨hX,ex,hconn X (Or.inl rfl)⟩
        · rw [hQp]
          exact ⟨hY,ey,hconn Y (Or.inr (Or.inl rfl))⟩
      · intro k hk l hl hkl
        simp only [mem_insert, mem_singleton] at hk hl
        rcases hk with hk | hk | hk <;> rcases hl with hl | hl | hl <;>
          subst k <;> subst l
        · exact (hkl rfl).elim
        · rw [hQw,hQe]; exact hXZ.symm
        · rw [hQw,hQp]; exact hYZ.symm
        · rw [hQe,hQw]; exact hXZ
        · exact (hkl rfl).elim
        · rw [hQe,hQp]; exact hXY
        · rw [hQp,hQw]; exact hYZ
        · rw [hQp,hQe]; exact hXY.symm
        · exact (hkl rfl).elim
    rintro ⟨f,hf⟩
    have hf' : exactOn {{t x,t y}} f := by
      simpa only [image_singleton,q,liftEdge] using
        (exactImage {q} (subOne q hq) f).mp hf
    obtain ⟨f',hf',_⟩ := CompletionSinglePropagation.completion_single_propagation
      G A T (t a) (t b) (t c) (t d) (t x) (t y) (t z) f hAT hn' hverts
      (nonadj a b he) (nonadj c d hp) (nonadj x y hq) (nonadj x z hr)
      hf' bane banp (unlinked y hq hny hey hpy) (unlinked z hr hnz hez hpz)
    refine ⟨f', (exactImage {r} (subOne r hr) f').mpr ?_⟩
    simpa only [image_singleton,r,liftEdge] using hf'
  have h56_36 : S (5,6) → S (3,6) :=
    hop 0 1 2 4 6 5 3 (by dsimp only [E,edge] <;> decide)
  have h01_13 : S (0,1) ↔ S (1,3) :=
    ⟨hop 2 4 5 6 1 0 3 (by dsimp only [E,edge] <;> decide),
      hop 2 4 5 6 1 3 0 (by dsimp only [E,edge] <;> decide)⟩
  have h24_04 : S (2,4) → S (0,4) :=
    hop 1 3 5 6 4 2 0 (by dsimp only [E,edge] <;> decide)
  have h25_56 : S (2,5) → S (5,6) :=
    hop 0 4 1 3 5 2 6 (by dsimp only [E,edge] <;> decide)
  have h13_36 : S (1,3) ↔ S (3,6) :=
    ⟨hop 0 4 2 5 3 1 6 (by dsimp only [E,edge] <;> decide),
      hop 0 4 2 5 3 6 1 (by dsimp only [E,edge] <;> decide)⟩
  have h04_01 : S (0,4) → S (0,1) :=
    hop 2 5 3 6 0 4 1 (by dsimp only [E,edge] <;> decide)
  have h46_36 : S (4,6) → S (3,6) :=
    hop 0 1 2 5 6 4 3 (by dsimp only [E,edge] <;> decide)
  have h15_25 : S (1,5) → S (2,5) :=
    hop 0 4 3 6 5 1 2 (by dsimp only [E,edge] <;> decide)
  have single36 : S (3,6) := by
    have hs : S q₀ := ⟨g,hg⟩
    simp only [E, mem_insert, mem_singleton] at hq₀
    rcases hq₀ with h | h | h | h | h | h | h | h | h <;> rw [h] at hs
    · exact h13_36.mp (h01_13.mp hs)
    · exact h13_36.mp (h01_13.mp (h04_01 hs))
    · exact h13_36.mp hs
    · exact h56_36 (h25_56 (h15_25 hs))
    · exact h13_36.mp (h01_13.mp (h04_01 (h24_04 hs)))
    · exact h56_36 (h25_56 hs)
    · exact hs
    · exact h46_36 hs
    · exact h56_36 hs
  have flip (U V : Finset (Fin G.n)) (h : touch U V) : touch V U := by
    obtain ⟨x,hx,y,hy,hxy⟩ := h
    exact ⟨y,hy,x,hx,hxy.symm⟩
  let conn (U : Finset (Fin G.n)) :=
    ∀ x ∈ U, ∀ y ∈ U, Within G.graph (fun z => z ∈ U) x y
  have join (U V : Finset (Fin G.n)) (hU : conn U) (hV : conn V)
      (h : touch U V) : conn (U ∪ V) := by
    obtain ⟨a,ha,b,hb,hab⟩ := h
    have go (x : Fin G.n) (hx : x ∈ U ∪ V) :
        Within G.graph (fun z => z ∈ U ∪ V) x a := by
      rcases mem_union.mp hx with hx | hx
      · exact (hU x hx a ha).mono (fun _ hz => mem_union.mpr (Or.inl hz))
      · have p : Within G.graph (fun z => z ∈ U ∪ V) x b :=
          (hV x hx b hb).mono (fun _ hz => mem_union.mpr (Or.inr hz))
        exact p.step hab.symm (mem_union.mpr (Or.inl ha))
    exact fun x hx y hy => (go x hx).trans (go y hy).reverse
  have enlarge (U V U' V' : Finset (Fin G.n)) (hU : U ⊆ U') (hV : V ⊆ V')
      (h : touch U V) : touch U' V' := by
    obtain ⟨x,hx,y,hy,hxy⟩ := h
    exact ⟨x,hU hx,y,hV hy,hxy⟩
  have finish (u v : Fin 7) (huv : u ≠ v) (hHu : touch H (P u))
      (hLv : touch L (P v)) (X : Fin 7 → Finset (Fin G.n))
      (hX : ∀ i, t i ∈ X i ∧ X i ⊆ insert (t i) A)
      (hXd : ∀ i j, i ≠ j → Disjoint (X i) (X j))
      (hXc : ∀ i, conn (X i))
      (cover : ∀ i j, (i,j) ∈ E →
        touch (X i) (X j) ∨
        i = u ∧ touch H (P j) ∨ j = u ∧ touch H (P i) ∨
        i = v ∧ touch L (P j) ∨ j = v ∧ touch L (P i) ∨
        i = u ∧ j = v ∨ i = v ∧ j = u) :
      C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
    let D (i : Fin 7) := if i = u then H else if i = v then L else ∅
    let Y (i : Fin 7) := P i ∪ D i
    have dH (i : Fin 7) (hi : i = u) : D i = H := by
      simp only [D,if_pos hi]
    have dL (i : Fin 7) (hi : i ≠ u) (hj : i = v) : D i = L := by
      simp only [D,if_neg hi,if_pos hj]
    have dEmpty (i : Fin 7) (hi : i ≠ u) (hj : i ≠ v) : D i = ∅ := by
      simp only [D,if_neg hi,if_neg hj]
    have hDu := dH u rfl
    have hDv := dL v huv.symm rfl
    have hDB (i : Fin 7) : D i ⊆ B := by
      by_cases hi : i = u
      · rw [dH i hi]
        exact hHB
      · by_cases hj : i = v
        · rw [dL i hi hj]
          exact hLB
        · simp [dEmpty i hi hj]
    have hPY (i) : P i ⊆ Y i := fun _ hm => mem_union.mpr (Or.inl hm)
    have hDY (i) : D i ⊆ Y i := fun _ hm => mem_union.mpr (Or.inr hm)
    have hHY : H ⊆ Y u := by rw [← hDu]; exact hDY u
    have hLY : L ⊆ Y v := by rw [← hDv]; exact hDY v
    have hPD (i j) : Disjoint (P i) (D j) := by
      by_cases hu : j = u
      · rw [dH j hu]
        exact (hPdHL i).1
      · by_cases hv : j = v
        · rw [dL j hu hv]
          exact (hPdHL i).2
        · simp [dEmpty j hu hv]
    have hDD (i j) (hij : i ≠ j) : Disjoint (D i) (D j) := by
      by_cases hi : i = u
      · have hj : j ≠ u := fun h => hij (hi.trans h.symm)
        rw [dH i hi]
        by_cases hj' : j = v
        · rw [dL j hj hj']
          exact hHL
        · simp [dEmpty j hj hj']
      · by_cases hi' : i = v
        · have hj' : j ≠ v := fun h => hij (hi'.trans h.symm)
          rw [dL i hi hi']
          by_cases hj : j = u
          · rw [dH j hj]
            exact hHL.symm
          · simp [dEmpty j hj hj']
        · simp [dEmpty i hi hi']
    have hYc (i) : conn (Y i) := by
      change conn (P i ∪ D i)
      by_cases hu : i = u
      · subst i
        rw [hDu]
        exact join _ _ (hPc u) (hHLc H (by simp)) (flip _ _ hHu)
      · by_cases hv : i = v
        · subst i
          rw [hDv]
          exact join _ _ (hPc v) (hHLc L (by simp)) (flip _ _ hLv)
        · rw [dEmpty i hu hv, union_empty]
          exact hPc i
    have hYd (i j) (hij : i ≠ j) : Disjoint (Y i) (Y j) := by
      apply disjoint_left.mpr
      intro z hi hj
      rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
      · exact disjoint_left.mp (hPd i j hij) hi hj
      · exact disjoint_left.mp (hPD i j) hi hj
      · exact disjoint_left.mp (hPD j i) hj hi
      · exact disjoint_left.mp (hDD i j hij) hi hj
    have hYsub (i) : Y i ⊆ insert (t i) B := by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact (hP i).2 hz
      · exact mem_insert.mpr (Or.inr (hDB i hz))
    have hroot (i) : t i ∈ T := (htT _).mpr ⟨i,rfl⟩
    have hXY (i j) (hij : i ≠ j) : Disjoint (X i) (Y j) := by
      apply disjoint_left.mpr
      intro z hz hw
      rcases mem_insert.mp ((hX i).2 hz) with h | h <;>
        rcases mem_insert.mp (hYsub j hw) with k | k
      · exact hij (ht (h.symm.trans k))
      · have hk : t i ∈ B := by rw [← h]; exact k
        exact disjoint_left.mp hBT hk (hroot i)
      · have hh : t j ∈ A := by rw [← k]; exact h
        exact disjoint_left.mp hAT hh (hroot j)
      · exact disjoint_left.mp hAB h k
    have bridge : touch (Y u) (Y v) := enlarge _ _ _ _ hHY hLY htouch
    have forward (i j : Fin 7) (hij : i < j) :
        touch (X i) (X j) ∨ touch (Y i) (Y j) := by
      by_cases hadj : G.graph.Adj (t i) (t j)
      · exact Or.inl ⟨t i,(hX i).1,t j,(hX j).1,hadj⟩
      rcases cover i j ((hE i j).mpr ⟨hij,hadj⟩) with
        hx | ⟨hi,h⟩ | ⟨hj,h⟩ | ⟨hi,h⟩ | ⟨hj,h⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
      · exact Or.inl hx
      · subst i
        exact Or.inr (enlarge _ _ _ _ hHY (hPY j) h)
      · subst j
        exact Or.inr (flip _ _ (enlarge _ _ _ _ hHY (hPY i) h))
      · subst i
        exact Or.inr (enlarge _ _ _ _ hLY (hPY j) h)
      · subst j
        exact Or.inr (flip _ _ (enlarge _ _ _ _ hLY (hPY i) h))
      · subst i; subst j
        exact Or.inr bridge
      · subst i; subst j
        exact Or.inr (flip _ _ bridge)
    apply RootUnion.union_minor G t X Y ht
      (fun i => ⟨(hX i).1,hPY i (hP i).1⟩)
      (fun i j hij => ⟨hXd i j hij,hYd i j hij⟩) hXY
      (fun i => ⟨hXc i,hYc i⟩)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact forward i j h
    · exact (forward j i h).elim
        (fun hx => Or.inl (flip _ _ hx)) (fun hy => Or.inr (flip _ _ hy))
  have noDouble (q : Fin 7 × Fin 7) (hq : q ∈ E)
      (e p : Fin 7 × Fin 7) (he : e ∈ E) (hp : p ∈ E)
      (hn : [q.1,q.2,e.1,e.2,p.1,p.2].Nodup) :
      ¬ ∃ f : Fin G.n → Fin 6,
        (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
        ∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i,j) = q ∨ (i,j) = e) := by
    simpa only [owns,mem_insert,mem_singleton] using (hforce q e p hq he hp hn).1
  have outer (q : Fin 7 × Fin 7) (hq : q = (1,3) ∨ q = (0,1)) (hs : S q) :
      ∃ X : Fin 7 → Finset (Fin G.n),
        (∀ i, t i ∈ X i ∧ X i ⊆ insert (t i) A) ∧
        (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
        (∀ i, conn (X i)) ∧
        ∀ i j, i < j → i ∉ ({q.1,q.2} : Finset (Fin 7)) →
          j ∉ ({q.1,q.2} : Finset (Fin 7)) →
          ¬ G.graph.Adj (t i) (t j) → touch (X i) (X j) := by
    have hqE : q ∈ E := by
      rcases hq with h | h <;> rw [h] <;> dsimp only [E] <;> decide
    obtain ⟨f,hf⟩ := hs
    exact CElevenOuterCycleLeafCompletions.celeven_outer_cycle_leaf_completions
      G A T t q f ht htT hAT hE hq hf.1
      (by simpa only [mem_singleton] using hf.2) (noDouble q hqE) hF
  have h0 := hboth 0 (by decide)
  have h1 := hboth 1 (by decide)
  have h3 := hboth 3 (by decide)
  have missing (i j : Fin 7) (h : (i,j) ∈ E) := ((hE i j).mp h).2
  by_cases hL6 : touch L (P 6)
  · obtain ⟨X,hX,hXd,hXc,hXe⟩ :=
      outer (1,3) (Or.inl rfl) (h13_36.mpr single36)
    apply finish 1 3 (by decide) h1.1 h3.2 X hX hXd hXc
    intro i j hm
    have hm' := hm
    simp only [E,mem_insert,mem_singleton] at hm
    rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
      injection hm with hi hj <;> subst i <;> subst j
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,h0.1⟩))
    · exact Or.inl (hXe _ _ (by decide) (by decide) (by decide) (missing _ _ hm'))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
    · exact Or.inr (Or.inl ⟨rfl,hH5⟩)
    · exact Or.inl (hXe _ _ (by decide) (by decide) (by decide) (missing _ _ hm'))
    · exact Or.inl (hXe _ _ (by decide) (by decide) (by decide) (missing _ _ hm'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,hL6⟩)))
    · exact Or.inl (hXe _ _ (by decide) (by decide) (by decide) (missing _ _ hm'))
    · exact Or.inl (hXe _ _ (by decide) (by decide) (by decide) (missing _ _ hm'))
  · have hH6 := (hsees 6).resolve_right hL6
    by_cases hH4 : touch H (P 4)
    · obtain ⟨f,hf⟩ := single36
      have h36E : (3,6) ∈ E := by dsimp only [E] <;> decide
      obtain ⟨X,hX,hXd,hXc,hXe⟩ :=
        CElevenMiddleForestCompletion.celeven_middle_forest_completion
          G A T t f ht htT hAT hE hf.1
          (by simpa only [mem_singleton] using hf.2) (noDouble (3,6) h36E)
      apply finish 6 1 (by decide) hH6 h1.2 X hX hXd hXc
      intro i j hm
      have hm' := hm
      simp only [E,mem_insert,mem_singleton] at hm
      rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
        injection hm with hi hj <;> subst i <;> subst j
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h0.2⟩))))
      · exact Or.inl (hXe _ _ (by decide) (by decide) (by decide) (by decide)
          (missing _ _ hm'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h3.2⟩)))
      · exact Or.inl (hXe _ _ (by decide) (by decide) (by decide) (by decide)
          (missing _ _ hm'))
      · exact Or.inl (hXe _ _ (by decide) (by decide) (by decide) (by decide)
          (missing _ _ hm'))
      · exact Or.inl (hXe _ _ (by decide) (by decide) (by decide) (by decide)
          (missing _ _ hm'))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,h3.1⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,hH4⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,hH5⟩))
    · have hL4 := (hsees 4).resolve_left hH4
      obtain ⟨X,hX,hXd,hXc,hXe⟩ :=
        outer (0,1) (Or.inr rfl) (h01_13.mpr (h13_36.mpr single36))
      apply finish 1 0 (by decide) h1.1 h0.2 X hX hXd hXc
      intro i j hm
      have hm' := hm
      simp only [E,mem_insert,mem_singleton] at hm
      rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
        injection hm with hi hj <;> subst i <;> subst j
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,hL4⟩)))
      · exact Or.inr (Or.inl ⟨rfl,h3.1⟩)
      · exact Or.inr (Or.inl ⟨rfl,hH5⟩)
      · exact Or.inl (hXe _ _ (by decide) (by decide) (by decide) (missing _ _ hm'))
      · exact Or.inl (hXe _ _ (by decide) (by decide) (by decide) (missing _ _ hm'))
      · exact Or.inl (hXe _ _ (by decide) (by decide) (by decide) (missing _ _ hm'))
      · exact Or.inl (hXe _ _ (by decide) (by decide) (by decide) (missing _ _ hm'))
      · exact Or.inl (hXe _ _ (by decide) (by decide) (by decide) (missing _ _ hm'))

end PaperFour.CElevenFinishUsingSavedCycleEdge

#print axioms PaperFour.CElevenFinishUsingSavedCycleEdge.celeven_finish_using_saved_cycle_edge
