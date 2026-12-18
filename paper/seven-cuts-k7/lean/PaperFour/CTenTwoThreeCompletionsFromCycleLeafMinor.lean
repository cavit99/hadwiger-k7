import PaperFour.RootSupport
import PaperFour.RootSingletons
import PaperFour.ModelToRooted

namespace PaperFour.CTenTwoThreeCompletionsFromCycleLeafMinor
open C21 C21.Graph Finset
open scoped Classical
private def cycleLeafSlot (k : Fin 7) (i : Fin 5) : Fin 7 :=
  match i.val with
  | 0 => 1
  | 1 => 4
  | 2 => if k = 2 then 5 else 6
  | 3 => if k = 2 then 6 else 5
  | _ => if k = 2 then 3 else 2

private theorem cycleLeafSlot_data (k : Fin 7) (hk : k ∈ ({2,3} : Finset (Fin 7))) :
    let s := cycleLeafSlot k
    let E := ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] :
      List (Fin 7 × Fin 7))
    let F : Finset (Fin 5 × Fin 5) := {(0,2),(0,3),(1,2),(1,3),(2,4)}
    (∀ a b : Fin 5, s a = s b → a = b) ∧
    (∀ j : Fin 7, (∃ a : Fin 5, s a = j) ↔ j ∉ ({0,k} : Finset (Fin 7))) ∧
    (∀ a b : Fin 5, ((a,b) ∈ F ∨ (b,a) ∈ F) ↔
      ((s a,s b) ∈ E ∨ (s b,s a) ∈ E)) ∧
    (∀ a b : Fin 5, (a,b) ∈ F →
      [0,k,s a,s b].Nodup ∧ [0,k,s b,s a].Nodup) := by
  have hk' : k = 2 ∨ k = 3 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hk
  rcases hk' with h | h <;> subst k <;> refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    first
    | intro a b
      fin_cases a <;> fin_cases b <;> decide
    | intro j
      fin_cases j
      all_goals
        constructor
        · rintro ⟨a, ha⟩
          first
          | decide
          | fin_cases a <;> revert ha <;> decide
        · intro hj
          first
          | refine ⟨0, ?_⟩ <;> decide
          | refine ⟨1, ?_⟩ <;> decide
          | refine ⟨2, ?_⟩ <;> decide
          | refine ⟨3, ?_⟩ <;> decide
          | refine ⟨4, ?_⟩ <;> decide
          | exfalso
            revert hj
            decide
private theorem cycleLeaf_surviving_model
    (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (k : Fin 7) (g : Fin G.n → Fin 6)
    (hT : ∀ z : Fin G.n, z ∈ T ↔ ∃ i : Fin 7, t i = z)
    (hk : k ∈ ({2,3} : Finset (Fin 7))) :
    let s := cycleLeafSlot k
    let E := ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] :
      List (Fin 7 × Fin 7))
    (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) →
    (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) →
    (∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ i = 0 ∧ j = k)) →
    (∀ e ∈ E, [0,k,e.1,e.2].Nodup →
      Within G.graph (fun z => z ∈ A ∪ T ∧
        (g z = g (t e.1) ∨ g z = g (t e.2))) (t e.1) (t e.2)) →
    let F : Finset (Fin 5 × Fin 5) := {(0,2),(0,3),(1,2),(1,3),(2,4)}
    (∀ (D : Finset (Fin G.n)) (r : Fin 5 → Fin G.n)
      (c : Fin G.n → Fin 5) (K : SimpleGraph (Fin 5)),
      (∀ i j : Fin 5, K.Adj i j ↔ (i,j) ∈ F ∨ (j,i) ∈ F) →
      (∀ i : Fin 5, r i ∈ D ∧ c (r i) = i) →
      (∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → c u ≠ c v) →
      (∀ e ∈ F, Within G.graph (fun z => z ∈ D ∧ (c z = e.1 ∨ c z = e.2))
        (r e.1) (r e.2)) →
      ∃ M : C21.Model K G.graph,
        (∀ i : Fin 5, M.bag i (r i)) ∧
        (∀ (i : Fin 5) (z : Fin G.n), M.bag i z → z ∈ D)) →
    ∃ (K : SimpleGraph (Fin 5)) (M : C21.Model K G.graph),
      (∀ a b : Fin 5, K.Adj a b ↔ (a,b) ∈ F ∨ (b,a) ∈ F) ∧
      (∀ a : Fin 5, M.bag a (t (s a))) ∧
      (∀ (a : Fin 5) (z : Fin G.n), M.bag a z →
        z ∈ A ∪ Finset.image t (Finset.univ.image s)) := by
  classical
  intro s E hE hproper hrepeat hpaths F hKM
  obtain ⟨hs, hsurv, hshape, hnodup⟩ := cycleLeafSlot_data k hk
  have hout (a : Fin 5) : s a ∉ ({0,k} : Finset (Fin 7)) :=
    (hsurv (s a)).mp ⟨a,rfl⟩
  have huniq (a : Fin 5) (j : Fin 7) (h : g (t (s a)) = g (t j)) : s a = j := by
    rcases lt_trichotomy (s a) j with hlt | he | hgt
    · have hzero : s a = 0 := ((hrepeat (s a) j hlt).mp h).1
      exact (hout a (by rw [hzero]; simp)).elim
    · exact he
    · have hk' : s a = k := ((hrepeat j (s a) hgt).mp h.symm).2
      exact (hout a (by rw [hk']; simp)).elim
  let r : Fin 5 → Fin G.n := fun a => t (s a)
  let D : Finset (Fin G.n) := (A ∪ T).filter (fun z => ∃ a : Fin 5, g (r a) = g z)
  let c : Fin G.n → Fin 5 := fun z =>
    if h : ∃ a : Fin 5, g (r a) = g z then Classical.choose h else 0
  have hc (z : Fin G.n) (h : ∃ a : Fin 5, g (r a) = g z) :
      g (r (c z)) = g z := by
    simpa only [c, dif_pos h] using Classical.choose_spec h
  have hslot (z : Fin G.n) (a : Fin 5) (h : g z = g (r a)) : c z = a :=
    hs _ _ (huniq (c z) (s a) ((hc z ⟨a,h.symm⟩).trans h))
  have hr (a : Fin 5) : r a ∈ D ∧ c (r a) = a :=
    ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_union.mpr (Or.inr ((hT _).mpr ⟨s a,rfl⟩)), a, rfl⟩,
      hslot (r a) a rfl⟩
  have hproperD (u : Fin G.n) (hu : u ∈ D) (v : Fin G.n) (hv : v ∈ D)
      (he : G.graph.Adj u v) : c u ≠ c v := by
    obtain ⟨hu',huC⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv',hvC⟩ := Finset.mem_filter.mp hv
    intro heq
    exact hproper u hu' v hv' he
      ((hc u huC).symm.trans ((congrArg (fun a => g (r a)) heq).trans (hc v hvC)))
  have hsymm (a b : Fin 5) (h : (a,b) ∈ F ∨ (b,a) ∈ F) :
      (b,a) ∈ F ∨ (a,b) ∈ F :=
    h.elim Or.inr Or.inl
  have hloop (a : Fin 5) : ¬ ((a,a) ∈ F ∨ (a,a) ∈ F) := by
    intro h
    rcases (hshape a a).mp h with he | he
    · exact (lt_irrefl _) ((hE _ _).mp he).1
    · exact (lt_irrefl _) ((hE _ _).mp he).1
  let K : SimpleGraph (Fin 5) :=
    { Adj := fun a b => (a,b) ∈ F ∨ (b,a) ∈ F
      symm := by
        first
        | intro a b h
          exact hsymm a b h
        | exact ⟨fun {a b} h => hsymm a b h⟩
        | exact ⟨fun a b h => hsymm a b h⟩
      loopless := by
        first
        | exact hloop
        | exact ⟨hloop⟩ }
  have hpathsD (e : Fin 5 × Fin 5) (he : e ∈ F) :
      Within G.graph (fun z => z ∈ D ∧ (c z = e.1 ∨ c z = e.2)) (r e.1) (r e.2) := by
    obtain ⟨a,b⟩ := e
    have hp : Within G.graph (fun z => z ∈ A ∪ T ∧
        (g z = g (r a) ∨ g z = g (r b))) (r a) (r b) := by
      rcases (hshape a b).mp (Or.inl he) with hab | hba
      · exact hpaths (s a,s b) hab (hnodup a b he).1
      · exact (hpaths (s b,s a) hba (hnodup a b he).2).reverse.mono
          (fun z hz => ⟨hz.1, hz.2.elim Or.inr Or.inl⟩)
    refine hp.mono (fun z hz => ?_)
    rcases hz.2 with ha | hb
    · exact ⟨Finset.mem_filter.mpr ⟨hz.1,a,ha.symm⟩, Or.inl (hslot z a ha)⟩
    · exact ⟨Finset.mem_filter.mpr ⟨hz.1,b,hb.symm⟩, Or.inr (hslot z b hb)⟩
  obtain ⟨M,hMr,hMD⟩ := hKM D r c K (fun _ _ => Iff.rfl) hr hproperD hpathsD
  have hsupport (a : Fin 5) (z : Fin G.n) (hz : M.bag a z) :
      z ∈ A ∪ Finset.image t (Finset.univ.image s) := by
    obtain ⟨hzU,b,hb⟩ := Finset.mem_filter.mp (hMD a z hz)
    rcases Finset.mem_union.mp hzU with hzA | hzT
    · exact Finset.mem_union.mpr (Or.inl hzA)
    · obtain ⟨j,hj⟩ := (hT z).mp hzT
      have hbj : s b = j := huniq b j (hb.trans (congrArg g hj).symm)
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨s b, Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩, (congrArg t hbj).trans hj⟩))
  exact ⟨K,M,fun _ _ => Iff.rfl,hMr,hsupport⟩
private theorem cycleLeaf_model_disjoint {V W : Type} {H : SimpleGraph W}
    {L : SimpleGraph V} (M : C21.Model H L) {i j : W} (hij : i ≠ j)
    {z : V} (hi : M.bag i z) (hj : M.bag j z) : False := by
  first
  | exact M.disjoint hij hi hj
  | exact M.disjoint hij z hi hj
  | exact Set.disjoint_left.mp (M.disjoint hij) hi hj
  | cases M <;> solve_by_elim
  | have hd : Disjoint (M.bag i : Set V) (M.bag j : Set V) := by
      first | cases M <;> solve_by_elim | exact?
    exact Set.disjoint_left.mp hd hi hj

private theorem cycleLeaf_model_within {V W : Type} {H : SimpleGraph W}
    {L : SimpleGraph V} (M : C21.Model H L) (i : W)
    {u v : V} (hu : M.bag i u) (hv : M.bag i v) :
    Within L (M.bag i) u v := by
  first
  | exact M.connected i u hu v hv
  | exact M.connected i u v hu hv
  | exact M.connected i hu hv
  | cases M <;> solve_by_elim
  | have hr : (L.induce (M.bag i)).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
      first
      | cases M <;> solve_by_elim
      | have hc : (L.induce (M.bag i)).Connected := by
          first | exact M.connected i | cases M <;> solve_by_elim | exact?
        exact hc.preconnected ⟨u,hu⟩ ⟨v,hv⟩
    obtain ⟨p⟩ := hr
    have lift {a b : (M.bag i : Set V)} (q : (L.induce (M.bag i)).Walk a b) :
        Within L (M.bag i) a.val b.val := by
      induction q with
      | nil => exact .refl (Subtype.property _)
      | cons e q ih =>
          exact ((Within.refl (Subtype.property _)).step
            (show L.Adj _ _ from e) (Subtype.property _)).trans ih
    exact lift p
  | exact?

private theorem cycleLeaf_model_contact {V W : Type} {H : SimpleGraph W}
    {L : SimpleGraph V} (M : C21.Model H L) {i j : W} (hij : H.Adj i j) :
    ∃ u, M.bag i u ∧ ∃ v, M.bag j v ∧ L.Adj u v := by
  first
  | exact M.adj hij
  | exact M.adjacent hij
  | cases M <;> solve_by_elim
  | have h : ∃ u v, M.bag i u ∧ M.bag j v ∧ L.Adj u v := by
      first | exact M.adj hij | exact M.adjacent hij | cases M <;> solve_by_elim
    obtain ⟨u,v,hu,hv,he⟩ := h
    exact ⟨u,hu,v,hv,he⟩
  | have h : ∃ u v, L.Adj u v ∧ M.bag i u ∧ M.bag j v := by
      first | exact M.adj hij | exact M.adjacent hij | cases M <;> solve_by_elim
    obtain ⟨u,v,he,hu,hv⟩ := h
    exact ⟨u,hu,v,hv,he⟩
  | have h : ∃ u v, M.bag i u ∧ L.Adj u v ∧ M.bag j v := by
      cases M <;> solve_by_elim
    obtain ⟨u,v,hu,he,hv⟩ := h
    exact ⟨u,hu,v,hv,he⟩
  | exact?

theorem cten_two_three_completions_from_cycle_leaf_minor : ∀ (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (k : Fin 7) (g : Fin G.n → Fin 6), Function.Injective t → (∀ z : Fin G.n, z ∈ T ↔ ∃ i : Fin 7, t i = z) → Disjoint A T → k ∈ ({2,3} : Finset (Fin 7)) → let E := ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)); (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) → (∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ i = 0 ∧ j = k)) → (∀ e ∈ E, [0,k,e.1,e.2].Nodup → Within G.graph (fun z => z ∈ A ∪ T ∧ (g z = g (t e.1) ∨ g z = g (t e.2))) (t e.1) (t e.2)) → let F : Finset (Fin 5 × Fin 5) := {(0,2),(0,3),(1,2),(1,3),(2,4)}; (∀ (D : Finset (Fin G.n)) (r : Fin 5 → Fin G.n) (c : Fin G.n → Fin 5) (K : SimpleGraph (Fin 5)), (∀ i j : Fin 5, K.Adj i j ↔ (i,j) ∈ F ∨ (j,i) ∈ F) → (∀ i : Fin 5, r i ∈ D ∧ c (r i) = i) → (∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → c u ≠ c v) → (∀ e ∈ F, Within G.graph (fun z => z ∈ D ∧ (c z = e.1 ∨ c z = e.2)) (r e.1) (r e.2)) → ∃ M : C21.Model K G.graph, (∀ i : Fin 5, M.bag i (r i)) ∧ (∀ (i : Fin 5) (z : Fin G.n), M.bag i z → z ∈ D)) → ∃ X : Fin 7 → Finset (Fin G.n), (∀ i : Fin 7, t i ∈ X i ∧ X i ⊆ insert (t i) A) ∧ (∀ i j : Fin 7, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i : Fin 7, ∀ u ∈ X i, ∀ v ∈ X i, Within G.graph (fun z => z ∈ X i) u v) ∧ (∀ i j : Fin 7, i ≠ j → i ∉ ({0,k} : Finset (Fin 7)) → j ∉ ({0,k} : Finset (Fin 7)) → ¬ G.graph.Adj (t i) (t j) → ∃ u ∈ X i, ∃ v ∈ X j, G.graph.Adj u v) := by
  classical
  intro G A T t k g ht hT hAT hk E hE hproper hrepeat hpaths F hKM
  obtain ⟨K,M,hK,hMr,hMD⟩ :=
    cycleLeaf_surviving_model G A T t k g hT hk hE hproper hrepeat hpaths hKM
  obtain ⟨hs,hsurv,hshape,_⟩ := cycleLeafSlot_data k hk
  let s := cycleLeafSlot k
  let R : Finset (Fin 7) := Finset.univ.image s
  have hR (j : Fin 7) : j ∈ R ↔ ∃ a : Fin 5, s a = j := by
    simp only [R, Finset.mem_image, Finset.mem_univ, true_and]
  let idx (j : Fin 7) (hj : j ∈ R) : Fin 5 := Classical.choose ((hR j).mp hj)
  have hidx (j : Fin 7) (hj : j ∈ R) : s (idx j hj) = j :=
    Classical.choose_spec ((hR j).mp hj)
  let Y : Fin 7 → Finset (Fin G.n) := fun j =>
    if hj : j ∈ R then Finset.univ.filter (M.bag (idx j hj)) else ∅
  have hsR (a : Fin 5) : s a ∈ R := (hR (s a)).mpr ⟨a,rfl⟩
  have hY (a : Fin 5) : Y (s a) = Finset.univ.filter (M.bag a) := by
    have ha : idx (s a) (hsR a) = a :=
      hs (idx (s a) (hsR a)) a (hidx (s a) (hsR a))
    simp only [Y, dif_pos (hsR a), ha]
  have hYroot : ∀ j ∈ R, t j ∈ Y j ∧ Y j ⊆ A ∪ Finset.image t R := by
    intro j hj
    obtain ⟨a,ha⟩ := (hR j).mp hj
    rw [← ha, hY]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMr a⟩, ?_⟩
    intro z hz
    exact hMD a z (Finset.mem_filter.mp hz).2
  have hYdisj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (Y i) (Y j) := by
    intro i hi j hj hij
    obtain ⟨a,ha⟩ := (hR i).mp hi
    obtain ⟨b,hb⟩ := (hR j).mp hj
    have hab : a ≠ b := fun h => hij (ha.symm.trans ((congrArg s h).trans hb))
    simp only [← ha, ← hb, hY]
    apply Finset.disjoint_left.mpr
    intro z hu hv
    exact cycleLeaf_model_disjoint M hab
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have htA (j : Fin 7) : t j ∉ A :=
    fun hj => Finset.disjoint_left.mp hAT hj ((hT _).mpr ⟨j,rfl⟩)
  let X : Fin 7 → Finset (Fin G.n) := fun j => if j ∈ R then Y j else {t j}
  have hX : (∀ j, t j ∈ X j ∧ X j ⊆ insert (t j) A) ∧
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) :=
    PaperFour.RootSingletons.root_singletons G t A R Y ht htA hYroot hYdisj
  have hXR (a : Fin 5) : X (s a) = Finset.univ.filter (M.bag a) := by
    simpa only [X, if_pos (hsR a)] using hY a
  refine ⟨X,hX.1,hX.2,?_,?_⟩
  · intro j u hu v hv
    by_cases hj : j ∈ R
    · obtain ⟨a,ha⟩ := (hR j).mp hj
      rw [← ha, hXR] at hu hv ⊢
      exact (cycleLeaf_model_within M a (Finset.mem_filter.mp hu).2
        (Finset.mem_filter.mp hv).2).mono
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z,hz⟩)
    · have he : X j = {t j} := if_neg hj
      rw [he] at hu hv ⊢
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
      exact .refl (Finset.mem_singleton_self _)
  · intro i j hij hi hj hmiss
    obtain ⟨a,ha⟩ := (hsurv i).mpr hi
    obtain ⟨b,hb⟩ := (hsurv j).mpr hj
    change s a = i at ha
    change s b = j at hb
    have he : K.Adj a b := by
      apply (hK a b).mpr
      apply (hshape a b).mpr
      change (s a,s b) ∈ E ∨ (s b,s a) ∈ E
      rw [ha,hb]
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact Or.inl ((hE i j).mpr ⟨hlt,hmiss⟩)
      · exact (hij heq).elim
      · exact Or.inr ((hE j i).mpr ⟨hgt,fun h => hmiss h.symm⟩)
    obtain ⟨u,hu,v,hv,huv⟩ := cycleLeaf_model_contact M he
    refine ⟨u,?_,v,?_,huv⟩
    · rw [← ha,hXR]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
    · rw [← hb,hXR]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩

end PaperFour.CTenTwoThreeCompletionsFromCycleLeafMinor

#print axioms PaperFour.CTenTwoThreeCompletionsFromCycleLeafMinor.cten_two_three_completions_from_cycle_leaf_minor
