import PaperFour.DegreeOneRowCompletionFromSeed
import PaperFour.RootSupport
import PaperFour.RootSingletons
import PaperFour.ModelToRooted

namespace PaperFour.DegreeOneForestRelabelsToOwnedSevenRootCompletions
open C21 C21.Graph Finset
open scoped Classical
private def forestOrder (a b : Fin 7) : Fin 7 × Fin 7 :=
  if a < b then (a, b) else (b, a)

private theorem forestOrder_lt {a b : Fin 7} (h : a ≠ b) :
    (forestOrder a b).1 < (forestOrder a b).2 := by
  by_cases hab : a < b
  · simpa [forestOrder, hab] using hab
  · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hab) h.symm
    simpa [forestOrder, hab] using hba

private theorem forestOrder_nodup (s : Fin 7 → Fin 7) (hs : Function.Injective s)
    (a b c d e h : Fin 7) (hn : [a,b,c,d,e,h].Nodup) :
    [(forestOrder (s a) (s b)).1, (forestOrder (s a) (s b)).2,
      (forestOrder (s c) (s d)).1, (forestOrder (s c) (s d)).2,
      (forestOrder (s e) (s h)).1, (forestOrder (s e) (s h)).2].Nodup := by
  by_cases hab : s a < s b <;> by_cases hcd : s c < s d <;>
    by_cases heh : s e < s h <;>
    simp [forestOrder, hab, hcd, heh, hs.eq_iff, List.nodup_cons, eq_comm] at hn ⊢ <;>
    tauto

private theorem forest_order_data (E : List (Fin 7 × Fin 7)) (x y : Fin 7)
    (h : ((x = 1 ∧ y = 6) ∨ (x = 6 ∧ y = 1)) ∧
          E = [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] ∨
        (x = 6 ∧ y = 1 ∧ E = [(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)])) :
    ∃ (s : Fin 7 → Fin 7) (J : Finset (Fin 7)),
      (∀ a b, s a = s b → a = b) ∧ (∀ a, ∃ b, s b = a) ∧
      s 0 = x ∧ s 1 = y ∧ s 3 = 5 ∧
      (∀ a, a ∈ ({2,3,4} : Finset (Fin 7)) ↔
        ∃ b ∈ ({4,5,6} : Finset (Fin 7)), s b = a) ∧
      J ⊆ ({4,5,6} : Finset (Fin 7)) ∧ 2 ≤ J.card ∧
      ∀ a b, a < b →
        (forestOrder (s a) (s b) ∈ E ↔
          a = 2 ∧ b = 3 ∨
          a = 0 ∧ (b ∈ ({4,5,6} : Finset (Fin 7)) ∨ b = 3 ∧ true = true) ∨
          a = 1 ∧ (b = 3 ∨ b ∈ J)) := by
  rcases h with ⟨⟨hx,hy⟩ | ⟨hx,hy⟩, hE⟩ | ⟨hx,hy,hE⟩
  · subst x
    subst y
    subst E
    exact ⟨![1,6,0,5,2,3,4], {4,5,6}, by decide⟩
  · subst x
    subst y
    subst E
    exact ⟨![6,1,0,5,2,3,4], {4,5,6}, by decide⟩
  · subst x
    subst y
    subst E
    exact ⟨![6,1,0,5,2,3,4], {5,6}, by decide⟩

private theorem forest_reindex_model {U V W : Type} {G : SimpleGraph W}
    (M : Model (⊤ : SimpleGraph V) G) (e : U → V) (he : Function.Injective e) :
    ∃ N : Model (⊤ : SimpleGraph U) G, ∀ a z, N.bag a z ↔ M.bag (e a) z := by
  have hn (a b : U) (h : a ≠ b) : e a ≠ e b := fun h' => h (he h')
  have ha (a b : U) (h : (⊤ : SimpleGraph U).Adj a b) :
      (⊤ : SimpleGraph V).Adj (e a) (e b) :=
    hn a b h
  refine ⟨{ bag := fun a => M.bag (e a)
            contact := ?hc
            connected := ?hconn
            exclusive := ?hex
            inhabited := ?hi }, ?hbag⟩
  case hc =>
    intros
    solve_by_elim [M.contact, ha]
  case hconn =>
    first
    | intro a
      exact M.connected (e a)
    | intros
      solve_by_elim [M.connected]
  case hex =>
    first
    | intro a b hab
      solve_by_elim [M.exclusive, hn, he]
    | intros
      solve_by_elim [M.exclusive, hn, he]
  case hi =>
    intro a
    solve_by_elim [M.inhabited]
  case hbag =>
    exact fun _ _ => Iff.rfl
private def forestEnds {V : Type} [DecidableEq V] (t : Fin 7 → V)
    (k : Fin 7 × Fin 7) : Finset V :=
  {t k.1, t k.2}

private theorem forestEnds_order {V : Type} [DecidableEq V] (t : Fin 7 → V)
    (a b : Fin 7) : forestEnds t (forestOrder a b) = {t a,t b} := by
  by_cases hab : a < b <;> ext z <;> simp [forestEnds, forestOrder, hab, or_comm]

private theorem forest_exactOn_iff_owns (G : Graph) (A T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (htinj : Function.Injective t)
    (ht : ∀ z, z ∈ T ↔ ∃ a, t a = z)
    (m : Finset (Fin 7 × Fin 7)) (hm : ∀ k ∈ m, k.1 < k.2)
    (g : Fin G.n → Fin 6) :
    ((∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (g u = g v ↔ {u,v} ∈ m.image (forestEnds t))) ↔
    ((∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
      ∀ a b, a < b → (g (t a) = g (t b) ↔ (a,b) ∈ m)) := by
  have hmem (a b : Fin 7) (hab : a < b) :
      ({t a,t b} : Finset (Fin G.n)) ∈ m.image (forestEnds t) ↔ (a,b) ∈ m := by
    constructor
    · intro h
      obtain ⟨⟨c,d⟩,hcd,he⟩ := Finset.mem_image.mp h
      have hlt : c < d := hm (c,d) hcd
      change forestEnds t (c,d) = forestEnds t (a,b) at he
      have hc : t c ∈ forestEnds t (a,b) := by rw [← he]; simp [forestEnds]
      have hd : t d ∈ forestEnds t (a,b) := by rw [← he]; simp [forestEnds]
      simp only [forestEnds, Finset.mem_insert, Finset.mem_singleton, htinj.eq_iff] at hc hd
      rcases hc with hca | hcb <;> rcases hd with hda | hdb
      · exact (hlt.ne (hca.trans hda.symm)).elim
      · exact (Prod.ext hca hdb : (c,d) = (a,b)) ▸ hcd
      · rw [hcb, hda] at hlt
        exact (hab.not_gt hlt).elim
      · exact (hlt.ne (hcb.trans hdb.symm)).elim
    · intro h
      exact Finset.mem_image.mpr ⟨(a,b),h,rfl⟩
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro a b hab
    exact (h.2 _ ((ht _).mpr ⟨a,rfl⟩) _ ((ht _).mpr ⟨b,rfl⟩)
      (fun he => hab.ne (htinj he))).trans (hmem a b hab)
  · intro h
    refine ⟨h.1, ?_⟩
    intro u hu v hv huv
    obtain ⟨a,rfl⟩ := (ht u).mp hu
    obtain ⟨b,rfl⟩ := (ht v).mp hv
    have hab : a ≠ b := fun he => huv (congrArg t he)
    rcases lt_or_gt_of_ne hab with hab' | hba
    · exact (h.2 a b hab').trans (hmem a b hab').symm
    · have he : ({t a,t b} : Finset (Fin G.n)) = {t b,t a} := by
        ext z
        simp [or_comm]
      rw [he]
      exact eq_comm.trans ((h.2 b a hba).trans (hmem b a hba).symm)
private theorem forest_path_family (G : Graph) (A T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (q e p : Fin 7 × Fin 7)
    (hn : [q.1,q.2,e.1,e.2,p.1,p.2].Nodup)
    (X Y Z : Finset (Fin G.n))
    (h : X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Z ⊆ A ∪ T ∧
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
      X ∩ T = forestEnds t q ∧ Y ∩ T = forestEnds t e ∧ Z ∩ T = forestEnds t p ∧
      ∀ W ∈ [X,Y,Z], ∀ a ∈ W, ∀ b ∈ W, Within G.graph (fun z => z ∈ W) a b) :
    ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
      (∀ k ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)),
        L k ⊆ A ∪ T ∧ L k ∩ T = {t k.1,t k.2} ∧
        (∀ a ∈ L k, ∀ b ∈ L k, Within G.graph (fun z => z ∈ L k) a b)) ∧
      (∀ k ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)),
        ∀ l ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)), k ≠ l → Disjoint (L k) (L l)) := by
  have hqe : q ≠ e := by
    intro he
    subst e
    simp [List.nodup_cons] at hn
  have hqp : q ≠ p := by
    intro he
    subst p
    simp [List.nodup_cons] at hn
  have hep : e ≠ p := by
    intro he
    subst p
    simp [List.nodup_cons] at hn
  obtain ⟨hX,hY,hZ,hXY,hXZ,hYZ,hXT,hYT,hZT,hconn⟩ := h
  let L := fun k : Fin 7 × Fin 7 => if k = q then X else if k = e then Y else Z
  refine ⟨L, ?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · simpa [L, forestEnds] using And.intro hX (And.intro hXT (hconn X (by simp)))
    · simpa [L, forestEnds, hqe.symm] using
        And.intro hY (And.intro hYT (hconn Y (by simp)))
    · simpa [L, forestEnds, hqp.symm, hep.symm] using
        And.intro hZ (And.intro hZT (hconn Z (by simp)))
  · intro k hk l hl hkl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk hl
    rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl
    all_goals
      first
      | exact (hkl rfl).elim
      | simpa [L, hqe.symm, hqp.symm, hep.symm] using hXY
      | simpa [L, hqe.symm, hqp.symm, hep.symm] using hXY.symm
      | simpa [L, hqe.symm, hqp.symm, hep.symm] using hXZ
      | simpa [L, hqe.symm, hqp.symm, hep.symm] using hXZ.symm
      | simpa [L, hqe.symm, hqp.symm, hep.symm] using hYZ
      | simpa [L, hqe.symm, hqp.symm, hep.symm] using hYZ.symm
theorem degree_one_forest_relabels_to_owned_seven_root_completions : ∀ (G : Graph) (T A : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (E : List (Fin 7 × Fin 7)) (x y i : Fin 7) (f : Fin G.n → Fin 6), Function.Injective t → (∀ z, z ∈ T ↔ ∃ k, t k = z) → Disjoint A T → (((x = 1 ∧ y = 6) ∨ (x = 6 ∧ y = 1)) ∧ E = [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] ∨ (x = 6 ∧ y = 1 ∧ E = [(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)])) → (∀ a b, (a,b) ∈ E ↔ a < b ∧ ¬ G.graph.Adj (t a) (t b)) → i ∈ ({2,3,4} : Finset (Fin 7)) → let owns := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) => (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧ (∀ a b, a < b → (g (t a) = g (t b) ↔ (a,b) ∈ m)); let q : Fin 7 × Fin 7 := if x < i then (x,i) else (i,x); owns {q} f → Within G.graph (fun z => z ∈ A ∪ T ∧ (f z = f (t y) ∨ f z = f (t 5))) (t y) (t 5) → (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ g, owns {q,e} g) → (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ k ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)), L k ⊆ A ∪ T ∧ L k ∩ T = {t k.1,t k.2} ∧ (∀ u ∈ L k, ∀ v ∈ L k, Within G.graph (fun z => z ∈ L k) u v)) ∧ (∀ k ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)), ∀ l ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)), k ≠ l → Disjoint (L k) (L l))) → ∀ j ∈ ({2,3,4} : Finset (Fin 7)), ∃ X : Fin 7 → Finset (Fin G.n), (∀ a, t a ∈ X a ∧ X a ⊆ insert (t a) A) ∧ (∀ a b, a ≠ b → Disjoint (X a) (X b)) ∧ (∀ a, ∀ u ∈ X a, ∀ v ∈ X a, Within G.graph (fun z => z ∈ X a) u v) ∧ (∀ a b, a ≠ b → a ∉ ({x,j} : Finset (Fin 7)) → b ∉ ({x,j} : Finset (Fin 7)) → ¬ G.graph.Adj (t a) (t b) → ∃ u ∈ X a, ∃ v ∈ X b, G.graph.Adj u v) := by
  intro G T A t E x y i f htinj ht hAT hfamily hE hi
  dsimp only
  intro hf hpath hNC hNP j hj
  obtain ⟨s,J,hs',hsurj,hs0,hs1,hs3,hsI,hJI,hJcard,hdata⟩ :=
    forest_order_data E x y hfamily
  have hs : Function.Injective s := by
    intro a b h
    exact hs' a b h
  let I : Finset (Fin 7) := {4,5,6}
  obtain ⟨i',hi',hsi⟩ := (hsI i).mp hi
  obtain ⟨j',hj',hsj⟩ := (hsI j).mp hj
  let r := fun a => t (s a)
  have hrinj : Function.Injective r := htinj.comp hs
  have hr (z) : z ∈ T ↔ ∃ a, r a = z := by
    rw [ht]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨b,hb⟩ := hsurj a
      exact ⟨b, (congrArg t hb).trans ha⟩
    · rintro ⟨a,ha⟩
      exact ⟨s a,ha⟩
  let kpair := fun a b => forestOrder (s a) (s b)
  have horient (a b : Fin 7) (hab : a ≠ b) :
      forestOrder a b ∈ E ↔ ¬ G.graph.Adj (t a) (t b) := by
    by_cases h : a < b
    · simpa [forestOrder, h] using hE a b
    · have h' : b < a := lt_of_le_of_ne (le_of_not_gt h) hab.symm
      have hsym : G.graph.Adj (t b) (t a) ↔ G.graph.Adj (t a) (t b) :=
        ⟨fun he => he.symm, fun he => he.symm⟩
      simpa [forestOrder, h, h', hsym] using hE b a
  have hrow (a b : Fin 7) (hab : a < b) :
      ¬ G.graph.Adj (r a) (r b) ↔
        a = 2 ∧ b = 3 ∨ a = 0 ∧ (b ∈ I ∨ b = 3 ∧ true = true) ∨
          a = 1 ∧ (b = 3 ∨ b ∈ J) :=
    (horient (s a) (s b) (fun h => hab.ne (hs h))).symm.trans (hdata a b hab)
  let exactOn := fun (m : Finset (Finset (Fin G.n))) (g : Fin G.n → Fin 6) =>
    (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
    ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (g u = g v ↔ {u,v} ∈ m)
  have hxi : x ≠ i := by
    intro he
    have hh : (0 : Fin 7) = i' := hs (hs0.trans (he.trans hsi.symm))
    rw [← hh] at hi'
    exact (by decide : (0 : Fin 7) ∉ ({4,5,6} : Finset (Fin 7))) hi'
  have hf' : exactOn {{r 0,r i'}} f := by
    have hm : ∀ k ∈ ({forestOrder x i} : Finset (Fin 7 × Fin 7)), k.1 < k.2 := by
      intro k hk
      rw [Finset.mem_singleton.mp hk]
      exact forestOrder_lt hxi
    have hh : exactOn (({forestOrder x i} : Finset (Fin 7 × Fin 7)).image (forestEnds t)) f :=
      (forest_exactOn_iff_owns G A T t htinj ht _ hm f).mpr hf
    simpa only [Finset.image_singleton, forestEnds_order, r, hs0, hsi] using hh
  have hpath' : Within G.graph
      (fun z => z ∈ A ∪ T ∧ (f z = f (r 1) ∨ f z = f (r 3))) (r 1) (r 3) := by
    simpa only [r, hs1, hs3] using hpath
  have hpack (a b c d e h : Fin 7) (hn : [a,b,c,d,e,h].Nodup)
      (hab : ¬ G.graph.Adj (r a) (r b)) (hcd : ¬ G.graph.Adj (r c) (r d))
      (heh : ¬ G.graph.Adj (r e) (r h)) :
      kpair a b ∈ E ∧ kpair c d ∈ E ∧ kpair e h ∈ E ∧
        [(kpair a b).1,(kpair a b).2,(kpair c d).1,(kpair c d).2,
          (kpair e h).1,(kpair e h).2].Nodup := by
    have h₁ : a ≠ b := by intro he; simp [List.nodup_cons, he] at hn
    have h₂ : c ≠ d := by intro he; simp [List.nodup_cons, he] at hn
    have h₃ : e ≠ h := by intro he; simp [List.nodup_cons, he] at hn
    exact ⟨(horient _ _ (fun he => h₁ (hs he))).mpr hab,
      (horient _ _ (fun he => h₂ (hs he))).mpr hcd,
      (horient _ _ (fun he => h₃ (hs he))).mpr heh,
      forestOrder_nodup s hs a b c d e h hn⟩
  have hsort (k : Fin 7 × Fin 7) (hk : k ∈ E) : k.1 < k.2 :=
    ((hE k.1 k.2).mp hk).1
  have hNoColor (a b c d e h : Fin 7) (hn : [a,b,c,d,e,h].Nodup)
      (hab : ¬ G.graph.Adj (r a) (r b)) (hcd : ¬ G.graph.Adj (r c) (r d))
      (heh : ¬ G.graph.Adj (r e) (r h)) : ¬ ∃ g, exactOn {{r a,r b},{r c,r d}} g := by
    obtain ⟨hq,he,hp,hn'⟩ := hpack a b c d e h hn hab hcd heh
    rintro ⟨g,hg⟩
    apply hNC _ hq _ he _ hp hn'
    let m : Finset (Fin 7 × Fin 7) := {kpair a b,kpair c d}
    have hm : ∀ k ∈ m, k.1 < k.2 := by
      intro k hk
      simp only [m, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hsort _ hq
      · exact hsort _ he
    have hg' : exactOn (m.image (forestEnds t)) g := by
      simpa only [m, Finset.image_insert, Finset.image_singleton, kpair, forestEnds_order, r]
        using hg
    exact ⟨g, (forest_exactOn_iff_owns G A T t htinj ht m hm g).mp hg'⟩
  have hNoPaths (u v : Fin 7) (hu : u ∈ I) (hv : v ∈ J) (huv : u ≠ v) :
      ¬ ∃ X Y Z : Finset (Fin G.n),
        X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Z ⊆ A ∪ T ∧
        Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
        X ∩ T = {r 0,r u} ∧ Y ∩ T = {r 1,r v} ∧ Z ∩ T = {r 2,r 3} ∧
        ∀ W ∈ [X,Y,Z], ∀ a ∈ W, ∀ b ∈ W, Within G.graph (fun z => z ∈ W) a b := by
    have hvI : v ∈ I := hJI hv
    have hbounds : (0 : Fin 7) < u ∧ (1 : Fin 7) < v ∧
        ([0,u,1,v,2,3] : List (Fin 7)).Nodup := by
      change u ∈ ({4,5,6} : Finset (Fin 7)) at hu
      change v ∈ ({4,5,6} : Finset (Fin 7)) at hvI
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hvI
      rcases hu with hu | hu | hu <;> rcases hvI with hvI | hvI | hvI <;>
        subst u <;> subst v
      all_goals first | exact (huv rfl).elim | decide
    have h0 := (hrow 0 u hbounds.1).mpr (Or.inr (Or.inl ⟨rfl,Or.inl hu⟩))
    have h1 := (hrow 1 v hbounds.2.1).mpr (Or.inr (Or.inr ⟨rfl,Or.inr hv⟩))
    have h2 := (hrow 2 3 (by decide)).mpr (Or.inl ⟨rfl,rfl⟩)
    obtain ⟨hq,he,hp,hn⟩ := hpack 0 u 1 v 2 3 hbounds.2.2 h0 h1 h2
    rintro ⟨X,Y,Z,hXYZ⟩
    apply hNP _ hq _ he _ hp hn
    apply forest_path_family G A T t (kpair 0 u) (kpair 1 v) (kpair 2 3) hn X Y Z
    simpa only [kpair, forestEnds_order, r] using hXYZ
  obtain ⟨M,hMroot,hMsup⟩ :=
    DegreeOneRowCompletionFromSeed.degree_one_row_completion_from_seed
      G T A r J true i' f hrinj hr hAT hJI hJcard hi' hrow hf' hpath'
      hNoColor hNoPaths j' hj'
  let R : Finset (Fin 7) := Finset.univ \ {x,j}
  let Q := T \ {r 0,r j'}
  have hQ : image t R = Q := by
    have hQ' : Q = T \ {t x,t j} := by simp only [Q, r, hs0, hsj]
    rw [hQ']
    ext z
    simp only [R, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, ht]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,rfl⟩, by simpa only [htinj.eq_iff] using ha⟩
    · rintro ⟨⟨a,rfl⟩,ha⟩
      exact ⟨a, by simpa only [htinj.eq_iff] using ha, rfl⟩
  let e : (↥R) → (↥Q) := fun a =>
    ⟨t a, by
      rw [← hQ]
      exact Finset.mem_image.mpr ⟨a.val,a.property,rfl⟩⟩
  have he : Function.Injective e := by
    intro a b hab
    exact Subtype.ext (htinj (congrArg (fun z : ↥Q => z.val) hab))
  obtain ⟨N,hN⟩ := forest_reindex_model M e he
  have hnA (a : Fin 7) : t a ∉ A :=
    fun ha => (Finset.disjoint_left.mp hAT) ha ((ht _).mpr ⟨a,rfl⟩)
  have hNr (a : ↥R) : N.bag a (t a) :=
    (hN a (t a)).mpr (hMroot (e a))
  have hNs (a : ↥R) (z : Fin G.n) (hz : N.bag a z) : z ∈ A ∪ image t R := by
    rw [hQ]
    exact hMsup (e a) z ((hN a z).mp hz)
  obtain ⟨X,hX,hdis,hconn,hadj⟩ :=
    ModelToRooted.model_to_rooted G t A R htinj hnA N hNr hNs
  refine ⟨X,hX,hdis,hconn,?_⟩
  intro a b hab ha hb _
  exact hadj a b hab (Or.inr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ha⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hb⟩⟩)

end PaperFour.DegreeOneForestRelabelsToOwnedSevenRootCompletions

#print axioms PaperFour.DegreeOneForestRelabelsToOwnedSevenRootCompletions.degree_one_forest_relabels_to_owned_seven_root_completions
