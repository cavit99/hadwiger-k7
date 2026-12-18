import PaperFour.FourRootModelFromRimWalks
import PaperFour.SidePath
import PaperFour.LinkAll

namespace PaperFour.FourRootAllPairingsModel
open C21 C21.Graph Finset
open scoped Classical
private theorem pairing_support_append_cons {V : Type} {G : SimpleGraph V}
    {u v w z : V} (p : G.Walk u v) (e : G.Adj v w) (q : G.Walk w z) :
    (p.append (.cons e q)).support = p.support ++ q.support := by
  induction p with
  | nil => rfl
  | cons f p ih =>
      change _ :: (p.append (.cons e q)).support = _ :: (p.support ++ q.support)
      rw [ih]

theorem path_supported_of_within {V : Type} {G : SimpleGraph V}
    {B : V → Prop} {u v : V} (h : Within G B u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, B x := by
  have hw : ∃ p : G.Walk u v, ∀ x ∈ p.support, B x := by
    induction h with
    | refl hu =>
        refine ⟨.nil, ?_⟩
        intro x hx
        have he := List.mem_singleton.mp hx
        exact he.symm ▸ hu
    | step q e hv ih =>
        obtain ⟨p, hp⟩ := ih
        refine ⟨p.append (.cons e .nil), ?_⟩
        rw [pairing_support_append_cons]
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hp x hx
        · have he := List.mem_singleton.mp hx
          exact he.symm ▸ hv
  obtain ⟨p, hp⟩ := hw
  refine ⟨p.bypass, p.bypass_isPath, ?_⟩
  intro x hx
  apply hp x
  first
  | exact p.support_bypass_subset hx
  | exact p.support_bypass_sublist.subset hx

private theorem pairing_nodup_append {V : Type} {L K : List V}
    (hL : L.Nodup) (hK : K.Nodup) (hLK : ∀ x ∈ L, x ∉ K) :
    (L ++ K).Nodup := by
  induction L with
  | nil => exact hK
  | cons x L ih =>
      obtain ⟨hx, hn⟩ := List.nodup_cons.mp hL
      change (x :: (L ++ K)).Nodup
      refine List.nodup_cons.mpr ⟨?_, ih hn ?_⟩
      · intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hx hm
        · exact hLK x (List.mem_cons.mpr (Or.inl rfl)) hm
      · intro y hy
        exact hLK y (List.mem_cons.mpr (Or.inr hy))

private theorem pairing_start_mem {V : Type} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) : u ∈ p.support := by
  cases p <;> simp [SimpleGraph.Walk.support]

private theorem pairing_end_mem {V : Type} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) : v ∈ p.support := by
  induction p with
  | nil => simp [SimpleGraph.Walk.support]
  | cons e p ih => exact List.mem_cons.mpr (Or.inr ih)

private theorem pairing_edge_mem_support {V : Type} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) :
    ∀ (e : Sym2 V), e ∈ p.edges → ∀ x : V, x ∈ e → x ∈ p.support := by
  induction p with
  | nil =>
      intro e he
      simp [SimpleGraph.Walk.edges] at he
  | cons f p ih =>
      intro e he x hx
      change e ∈ _ :: p.edges at he
      rcases List.mem_cons.mp he with he | he
      · rw [he] at hx
        rcases Sym2.mem_iff.mp hx with hx | hx
        · exact List.mem_cons.mpr (Or.inl hx)
        · apply List.mem_cons.mpr
          right
          rw [hx]
          exact pairing_start_mem p
      · exact List.mem_cons.mpr (Or.inr (ih e he x hx))

theorem rim_cycle_of_disjoint_paths {V : Type} {G : SimpleGraph V}
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (P : G.Walk b c) (Q : G.Walk d a) (hbc : b ≠ c)
    (hP : P.IsPath) (hQ : Q.IsPath)
    (hPQ : ∀ x ∈ P.support, x ∉ Q.support) :
    ((SimpleGraph.Walk.cons hab P).append
      (SimpleGraph.Walk.cons hcd Q)).IsCycle := by
  let Z := P.append (.cons hcd Q)
  have hZ : Z.support.Nodup := by
    change (P.append (.cons hcd Q)).support.Nodup
    rw [pairing_support_append_cons]
    exact pairing_nodup_append hP.support_nodup hQ.support_nodup hPQ
  have edgeNodup {u v : V} (p : G.Walk u v) :
      p.support.Nodup → p.edges.Nodup := by
    induction p with
    | nil =>
        intro _
        simp [SimpleGraph.Walk.edges]
    | cons e p ih =>
        intro hp
        change (_ :: p.support).Nodup at hp
        change (_ :: p.edges).Nodup
        obtain ⟨hu, hp⟩ := List.nodup_cons.mp hp
        refine List.nodup_cons.mpr ⟨?_, ih hp⟩
        intro hm
        exact hu (pairing_edge_mem_support p _ hm _ (Sym2.mem_iff.mpr (Or.inl rfl)))
  have ha : a ∈ Sym2.mk a b := Sym2.mem_iff.mpr (Or.inl rfl)
  have hb : b ∈ Sym2.mk a b := Sym2.mem_iff.mpr (Or.inr rfl)
  have habZ : Sym2.mk a b ∉ Z.edges := by
    intro he
    change Sym2.mk a b ∈ (P.append (.cons hcd Q)).edges at he
    rw [SimpleGraph.Walk.edges_append] at he
    change Sym2.mk a b ∈ P.edges ++ (Sym2.mk c d :: Q.edges) at he
    rcases List.mem_append.mp he with he | he
    · exact hPQ a (pairing_edge_mem_support P _ he a ha) (pairing_end_mem Q)
    · rcases List.mem_cons.mp he with he | he
      · have hb' : b ∈ Sym2.mk c d := he ▸ hb
        rcases Sym2.mem_iff.mp hb' with h | h
        · exact hbc h
        · apply hPQ b (pairing_start_mem P)
          rw [h]
          exact pairing_start_mem Q
      · exact hPQ b (pairing_start_mem P) (pairing_edge_mem_support Q _ he b hb)
  let W := SimpleGraph.Walk.cons hab Z
  change W.IsCycle
  have hs : W.support.tail.Nodup := hZ
  have he : W.edges.Nodup := by
    change (Sym2.mk a b :: Z.edges).Nodup
    exact List.nodup_cons.mpr ⟨habZ, edgeNodup Z hZ⟩
  have ht : W.IsTrail := by
    first | exact he | exact ⟨he⟩
  have hn : W ≠ .nil := by
    intro h
    change SimpleGraph.Walk.cons hab Z = .nil at h
    cases h
  first
  | exact ⟨⟨ht, hn⟩, hs⟩
  | exact ⟨ht, hn, hs⟩
  | repeat' first
      | assumption
      | (intro h; cases h <;> contradiction)
      | constructor
private def PairingLinked (G : Graph) (t : Fin 7 → Fin G.n)
    (A : Finset (Fin G.n)) (a b c d : Fin 7) : Prop :=
  ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧
    t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧
    X ⊆ insert (t a) (insert (t b) A) ∧
    Y ⊆ insert (t c) (insert (t d) A) ∧
    (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧
    (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y)

private theorem pairingLinked_flip {G : Graph} {t : Fin 7 → Fin G.n}
    {A : Finset (Fin G.n)} {a b c d : Fin 7}
    (h : PairingLinked G t A a b c d) : PairingLinked G t A a b d c := by
  obtain ⟨X, Y, hXY, ha, hb, hc, hd, hX, hY, hCX, hCY⟩ := h
  refine ⟨X, Y, hXY, ha, hb, hd, hc, hX, ?_, hCX, hCY⟩
  intro x hx
  have hm := hY hx
  simp only [Finset.mem_insert] at hm ⊢
  tauto

private theorem pairing_reindex {I V : Type} [Fintype I] [Fintype V]
    (G : SimpleGraph V) (e : I → Fin 4) (he : Function.Injective e)
    (M : C21.Model (⊤ : SimpleGraph (Fin 4)) G) :
    ∃ N : C21.Model (⊤ : SimpleGraph I) G, ∀ i, N.bag i = M.bag (e i) := by
  have hne (i j : I) (h : i ≠ j) : e i ≠ e j := fun hij => h (he hij)
  have hadj (i j : I) (h : (⊤ : SimpleGraph I).Adj i j) :
      (⊤ : SimpleGraph (Fin 4)).Adj (e i) (e j) := hne i j h
  refine ⟨{ bag := fun i => M.bag (e i)
            inhabited := ?_
            exclusive := ?_
            connected := ?_
            contact := ?_ }, ?_⟩
  · intro i
    first
    | exact M.inhabited (e i)
    | solve_by_elim [M.inhabited]
  · first
    | intro i j hij
      exact M.exclusive (e i) (e j) (hne i j hij)
    | intro i j hij
      solve_by_elim [M.exclusive, hne, hadj]
    | intros
      solve_by_elim [M.exclusive, hne, hadj]
    | intros
      apply he
      solve_by_elim [M.exclusive]
  · first
    | intro i
      exact M.connected (e i)
    | intro i
      solve_by_elim [M.connected]
    | intros
      solve_by_elim [M.connected]
  · intro i j hij
    first
    | exact M.contact (e i) (e j) (hadj i j hij)
    | exact M.contact (hadj i j hij)
    | solve_by_elim [M.contact, hadj, hne]
  · intro i
    rfl
private theorem pairing_ordered_model (G : Graph) (t : Fin 7 → Fin G.n)
    (A : Finset (Fin G.n)) (a b c d : Fin 7) (U : Finset (Fin 7))
    (ht : Function.Injective t) (hn : [a,b,c,d].Nodup)
    (hU : ∀ i, i ∈ U ↔ i ∈ [a,b,c,d])
    (hab : G.graph.Adj (t a) (t b)) (hcd : G.graph.Adj (t c) (t d))
    (hRim : PairingLinked G t A a d b c)
    (hCross : PairingLinked G t A a c b d) :
    ∃ M : C21.Model (⊤ : SimpleGraph (↥U)) G.graph,
      (∀ i : ↥U, M.bag i (t i.val)) ∧
      (∀ i x, M.bag i x → x ∈ A ∪ U.image t) := by
  obtain ⟨X, Y, hXY, haX, hdX, hbY, hcY, hX, hY, hCX, hCY⟩ := hRim
  obtain ⟨D, E, hDE, haD, hcD, hbE, hdE, hD, hE, hCD, hCE⟩ := hCross
  obtain ⟨P, hP, hPs⟩ := path_supported_of_within (hCY _ hbY _ hcY)
  obtain ⟨Q, hQ, hQs⟩ := path_supported_of_within (hCX _ hdX _ haX)
  obtain ⟨R, hR, hRs⟩ := path_supported_of_within (hCD _ haD _ hcD)
  obtain ⟨S, hS, hSs⟩ := path_supported_of_within (hCE _ hbE _ hdE)
  have hPQ : ∀ x ∈ P.support, x ∉ Q.support := by
    intro x hp hq
    exact Finset.disjoint_left.mp hXY (hQs x hq) (hPs x hp)
  have hRS : ∀ x ∈ R.support, x ∉ S.support := by
    intro x hr hs
    exact Finset.disjoint_left.mp hDE (hRs x hr) (hSs x hs)
  have hbc : t b ≠ t c := by
    intro h
    have he := ht h
    subst c
    simp at hn
  have htn : [t a,t b,t c,t d].Nodup := by
    first
    | simpa [List.nodup_cons, ht.eq_iff] using hn
    | change ([a,b,c,d].map t).Nodup
      exact hn.map ht
    | change ([a,b,c,d].map t).Nodup
      exact List.Nodup.map ht hn
  have hCycle := rim_cycle_of_disjoint_paths hab hcd P Q hbc hP hQ hPQ
  obtain ⟨M, hM, hcover⟩ :=
    PaperFour.FourRootModelFromRimWalks.four_root_model_from_rim_walks
      (Fin G.n) G.graph (t a) (t b) (t c) (t d) hab hcd P Q R S
      htn hCycle hR hS hRS
  have hsub (i j : Fin 7) (hi : i ∈ [a,b,c,d]) (hj : j ∈ [a,b,c,d]) :
      insert (t i) (insert (t j) A) ⊆ A ∪ U.image t := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxi | hx
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨i, (hU i).mpr hi, hxi.symm⟩))
    · rcases Finset.mem_insert.mp hx with hxj | hx
      · exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_image.mpr ⟨j, (hU j).mpr hj, hxj.symm⟩))
      · exact Finset.mem_union.mpr (Or.inl hx)
  have hindex (i : ↥U) : ∃ k : Fin 4, [a,b,c,d].get k = i.val := by
    have hi := (hU i.val).mp i.property
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩
  let e : ↥U → Fin 4 := fun i => Classical.choose (hindex i)
  have he (i : ↥U) : [a,b,c,d].get (e i) = i.val :=
    Classical.choose_spec (hindex i)
  have hei : Function.Injective e := by
    intro i j h
    apply Subtype.ext
    exact (he i).symm.trans ((congrArg (fun k : Fin 4 => [a,b,c,d].get k) h).trans (he j))
  have hmapping (k : Fin 4) : [t a,t b,t c,t d].get k = t ([a,b,c,d].get k) := by
    fin_cases k <;> rfl
  obtain ⟨N, hN⟩ := pairing_reindex G.graph e hei M
  refine ⟨N, ?_, ?_⟩
  · intro i
    rw [hN i, ← he i, ← hmapping (e i)]
    exact hM (e i)
  · intro i x hx
    rw [hN i] at hx
    rcases hcover (e i) x hx with hp | hq | hr | hs
    · exact hsub b c (by simp) (by simp) (hY (hPs x hp))
    · exact hsub a d (by simp) (by simp) (hX (hQs x hq))
    · exact hsub a c (by simp) (by simp) (hD (hRs x hr))
    · exact hsub b d (by simp) (by simp) (hE (hSs x hs))

theorem four_root_all_pairings_model : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A : Finset (Fin G.n)) (a b c d : Fin 7), Function.Injective t → [a,b,c,d].Nodup → (∀ i, t i ∉ A) → let linked := fun i j k l : Fin 7 => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t i ∈ X ∧ t j ∈ X ∧ t k ∈ Y ∧ t l ∈ Y ∧ X ⊆ insert (t i) (insert (t j) A) ∧ Y ⊆ insert (t k) (insert (t l) A) ∧ (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y); ((G.graph.Adj (t a) (t b) ∧ G.graph.Adj (t c) (t d)) ∨ (G.graph.Adj (t a) (t c) ∧ G.graph.Adj (t b) (t d)) ∨ (G.graph.Adj (t a) (t d) ∧ G.graph.Adj (t b) (t c))) → linked a b c d ∧ linked a c b d ∧ linked a d b c → let U := ([a,b,c,d] : List (Fin 7)).toFinset; ∃ M : C21.Model (⊤ : SimpleGraph (↥U)) G.graph, (∀ i : ↥U, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ A ∪ U.image t) := by
  intro G t A a b c d ht hn _
  dsimp only
  intro hm hlinks
  have h₁ : PairingLinked G t A a b c d := hlinks.1
  have h₂ : PairingLinked G t A a c b d := hlinks.2.1
  have h₃ : PairingLinked G t A a d b c := hlinks.2.2
  let U := ([a,b,c,d] : List (Fin 7)).toFinset
  have hU (i : Fin 7) : i ∈ U ↔ i ∈ [a,b,c,d] := by simp [U]
  rcases hm with ⟨hab, hcd⟩ | ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · exact pairing_ordered_model G t A a b c d U ht hn hU hab hcd h₃ h₂
  · have hn' : [a,c,b,d].Nodup := by
      simpa [List.nodup_cons, eq_comm, and_comm, and_left_comm, and_assoc] using hn
    have hu' (i : Fin 7) : i ∈ U ↔ i ∈ [a,c,b,d] := by
      rw [hU]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    exact pairing_ordered_model G t A a c b d U ht hn' hu' hac hbd
      (pairingLinked_flip h₃) h₁
  · have hn' : [a,d,b,c].Nodup := by
      simpa [List.nodup_cons, eq_comm, and_comm, and_left_comm, and_assoc] using hn
    have hu' (i : Fin 7) : i ∈ U ↔ i ∈ [a,d,b,c] := by
      rw [hU]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    exact pairing_ordered_model G t A a d b c U ht hn' hu' had hbc
      (pairingLinked_flip h₂) (pairingLinked_flip h₁)

end PaperFour.FourRootAllPairingsModel

#print axioms PaperFour.FourRootAllPairingsModel.four_root_all_pairings_model
