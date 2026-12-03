module

public import Paper2.BranchBound
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- The external vertex neighbourhood of a set of vertices. -/
def boundary (G : SimpleGraph V) (D : Set V) : Set V :=
  {v | v ∉ D ∧ ∃ w ∈ D, G.Adj v w}

private theorem singleton_connected (G : SimpleGraph V) (v : V) :
    (G.induce {v}).Connected := by
  refine (connected_iff_exists_forall_reachable _).2 ⟨⟨v, rfl⟩, ?_⟩
  rintro ⟨w, hw⟩
  have he : (⟨w, hw⟩ : ↥({v} : Set V)) = ⟨v, rfl⟩ := Subtype.ext hw
  exact he ▸ Reachable.rfl

/-- Adding a root adjacent to an existing connected branch set preserves connectivity. -/
private theorem connected_insert_of_contact {D : Set V} {v : V}
    (hD : (G.induce D).Connected) (h : ∃ w ∈ D, G.Adj v w) :
    (G.induce (insert v D)).Connected := by
  obtain ⟨w, hw, hadj⟩ := h
  rw [← singleton_union]
  exact connected_induce_union (singleton_connected G v).preconnected
    hD.preconnected (mem_singleton _) hw hadj

/-- Attach one private connected set to each root except the last. A set
attached to the smaller root pays for every subsequent root contact. -/
theorem clique_minor_of_common_contacts {s t : ℕ}
    (root : Fin (s + 1) ↪ V) (B : Fin s → Set V)
    (C : MinorModel (clique t) G)
    (hB : ∀ i, (G.induce (B i)).Connected)
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hroot : ∀ i j, root i ∉ B j)
    (hBc : ∀ i j, Disjoint (B i) (C.bag j))
    (hrootc : ∀ i j, root i ∉ C.bag j)
    (hb : ∀ i j, ∃ x ∈ B j, G.Adj (root i) x)
    (hc : ∀ i j, ∃ x ∈ C.bag j, G.Adj (root i) x) :
    IsMinor (clique (s + 1 + t)) G := by
  let D (i : Fin (s + 1)) : Set V := Fin.lastCases ∅ B i
  have hDroot (i j : Fin (s + 1)) : root i ∉ D j := by
    induction j using Fin.lastCases with
    | last => simp [D]
    | cast j => simpa [D] using hroot i j
  have hDcore (i : Fin (s + 1)) (j : Fin t) : Disjoint (D i) (C.bag j) := by
    induction i using Fin.lastCases with
    | last => simp [D]
    | cast i => simpa [D] using hBc i j
  have hDd : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j hij
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp [D]
    · simp [D]
    · simp [D]
    · rename_i i j
      simpa [D] using hdis (show i ≠ j from fun he => hij (congrArg Fin.castSucc he))
  let L (i : Fin (s + 1)) := insert (root i) (D i)
  have hL (i : Fin (s + 1)) : (G.induce (L i)).Connected := by
    induction i using Fin.lastCases with
    | last =>
      dsimp only [L]
      rw [show D (Fin.last s) = ∅ by simp [D]]
      rw [show insert (root (Fin.last s)) (∅ : Set V) = {root (Fin.last s)} by ext v; simp]
      exact singleton_connected G _
    | cast i =>
      dsimp only [L]
      rw [show D i.castSucc = B i by simp [D]]
      exact connected_insert_of_contact (hB i) (hb i.castSucc i)
  have hLd : Pairwise (fun i j => Disjoint (L i) (L j)) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    intro x hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hij (root.injective (hx.symm.trans hy))
    · exact hDroot i j (hx ▸ hy)
    · exact hDroot j i (hy ▸ hx)
    · exact Set.disjoint_left.1 (hDd hij) hx hy
  have hLc (i : Fin (s + 1)) (j : Fin t) : Disjoint (L i) (C.bag j) := by
    refine Set.disjoint_left.2 ?_
    rintro x (hx | hx) hy
    · exact hrootc i j (hx ▸ hy)
    · exact Set.disjoint_left.1 (hDcore i j) hx hy
  have contact (i j : Fin (s + 1)) (h : i ≠ j) :
      ∃ x ∈ L i, ∃ y ∈ L j, G.Adj x y := by
    by_cases hi : i = Fin.last s
    · induction j using Fin.lastCases with
      | last => exact (h hi).elim
      | cast j =>
        obtain ⟨y, hy, hadj⟩ := hb i j
        exact ⟨root i, Or.inl rfl, y, Or.inr (by simpa [D] using hy), hadj⟩
    · induction i using Fin.lastCases with
      | last => exact (hi rfl).elim
      | cast i =>
        obtain ⟨x, hx, hadj⟩ := hb j i
        exact ⟨x, Or.inr (by simpa [D] using hx), root j, Or.inl rfl, hadj.symm⟩
  let M : MinorModel (⊤ : SimpleGraph (Fin (s + 1) ⊕ Fin t)) G :=
    { bag := Sum.elim L C.bag
      connected := fun i => Sum.rec hL C.connected i
      disjoint := by
        rintro (i | i) (j | j) h
        · exact hLd fun he => h (congrArg Sum.inl he)
        · exact hLc i j
        · exact (hLc j i).symm
        · exact C.disjoint fun he => h (congrArg Sum.inr he)
      contact := by
        rintro (i | i) (j | j) h
        · exact contact _ _ fun he => h (congrArg Sum.inl he)
        · obtain ⟨x, hx, he⟩ := hc i j
          exact ⟨root i, Or.inl rfl, x, hx, he⟩
        · obtain ⟨x, hx, he⟩ := hc j i
          exact ⟨x, hx, root j, Or.inl rfl, he.symm⟩
        · exact C.contact (show (clique t).Adj i j from fun he => h (congrArg Sum.inr he)) }
  let e : Fin (s + 1 + t) ≃ Fin (s + 1) ⊕ Fin t := finSumFinEquiv.symm
  let hom : clique (s + 1 + t) →g (⊤ : SimpleGraph (Fin (s + 1) ⊕ Fin t)) :=
    ⟨e, fun h he => h (e.injective he)⟩
  exact ⟨(MinorModel.ofHom hom e.injective).comp M⟩

private theorem connected_walk_interval {u v : V} (p : G.Walk u v) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ p.length) :
    (G.induce (p.getVert '' Icc a b)).Connected := by
  let B := p.getVert '' Icc a b
  let root : B := ⟨p.getVert a, a, ⟨le_rfl, hab⟩, rfl⟩
  apply (connected_iff_exists_forall_reachable _).2
  refine ⟨root, ?_⟩
  have reachable : ∀ n (han : a ≤ n) (hnb : n ≤ b),
      (G.induce B).Reachable root ⟨p.getVert n, n, ⟨han, hnb⟩, rfl⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro han hnb
      by_cases he : a = n
      · subst n
        exact Reachable.rfl
      · have hprev : a ≤ n - 1 := by omega
        have hlt : n - 1 < n := by omega
        have hwn := p.adj_getVert_succ (i := n - 1) (by omega)
        have hnext : n - 1 + 1 = n := by omega
        rw [hnext] at hwn
        exact (ih _ hlt hprev (by omega)).trans
          (show (G.induce B).Adj ⟨p.getVert (n - 1), n - 1, ⟨hprev, by omega⟩, rfl⟩
            ⟨p.getVert n, n, ⟨han, hnb⟩, rfl⟩ from hwn).reachable
  rintro ⟨_, n, hn, rfl⟩
  exact reachable n hn.1 hn.2

/-- Three marked vertices on a cycle supply the moving triangle. The
three omitted connected marks supply the private sets of three roots. -/
theorem k7_minor_of_marked_cycle (root : Fin 4 ↪ V) (B : Fin 3 → Set V)
    (hB : ∀ i, (G.induce (B i)).Connected)
    (hdis : Pairwise fun i j => Disjoint (B i) (B j))
    (hroot : ∀ i j, root i ∉ B j)
    (hb : ∀ i j, ∃ v ∈ B j, G.Adj (root i) v)
    {u : V} (C : G.Walk u u) (hC : C.IsCycle)
    (hCu : ∀ i, root i ∉ C.support)
    (hCB : ∀ i, Disjoint (B i) {v | v ∈ C.support})
    {j k : ℕ} (hj : 0 < j) (hjk : j < k) (hk : k < C.length)
    (hroot_mark : ∀ i, G.Adj (root i) u ∧ G.Adj (root i) (C.getVert j) ∧
      G.Adj (root i) (C.getVert k)) : HasK7Minor G := by
  let lower : Fin 3 → ℕ := ![0, j, k]
  let upper : Fin 3 → ℕ := ![j - 1, k - 1, C.length - 1]
  let bag (i : Fin 3) := C.getVert '' Icc (lower i) (upper i)
  have hedge01 : G.Adj (C.getVert (j - 1)) (C.getVert j) := by
    simpa only [show j - 1 + 1 = j by omega] using C.adj_getVert_succ (i := j - 1) (by omega)
  have hedge12 : G.Adj (C.getVert (k - 1)) (C.getVert k) := by
    simpa only [show k - 1 + 1 = k by omega] using C.adj_getVert_succ (i := k - 1) (by omega)
  have hedge20 : G.Adj (C.getVert (C.length - 1)) (C.getVert 0) := by
    simpa only [show C.length - 1 + 1 = C.length by omega, Walk.getVert_length, Walk.getVert_zero]
      using C.adj_getVert_succ (i := C.length - 1) (by omega)
  have hbounds (i : Fin 3) : lower i ≤ upper i ∧ upper i < C.length := by
    fin_cases i <;> simp [lower, upper] <;> omega
  have hlo (i : Fin 3) : C.getVert (lower i) ∈ bag i :=
    ⟨lower i, ⟨le_rfl, (hbounds i).1⟩, rfl⟩
  have hup (i : Fin 3) : C.getVert (upper i) ∈ bag i :=
    ⟨upper i, ⟨(hbounds i).1, le_rfl⟩, rfl⟩
  have hpairs (i j : Fin 3) (hne : i ≠ j) :
      ∃ x ∈ bag i, ∃ y ∈ bag j, G.Adj x y := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact ⟨_, hup 0, _, hlo 1, hedge01⟩
    · exact ⟨_, hlo 0, _, hup 2, hedge20.symm⟩
    · exact ⟨_, hlo 1, _, hup 0, hedge01.symm⟩
    · exact (hne rfl).elim
    · exact ⟨_, hup 1, _, hlo 2, hedge12⟩
    · exact ⟨_, hup 2, _, hlo 0, hedge20⟩
    · exact ⟨_, hlo 2, _, hup 1, hedge12.symm⟩
    · exact (hne rfl).elim
  let M : MinorModel (clique 3) G :=
    { bag := bag
      connected := fun i => connected_walk_interval C (hbounds i).1 (hbounds i).2.le
      disjoint := by
        intro i i' hne
        refine Set.disjoint_left.2 ?_
        rintro x ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
        have hl := (hbounds i).2
        have hl' := (hbounds i').2
        have hab : a = b := hC.getVert_injOn' (show a ≤ C.length - 1 by have := ha.2; omega)
          (show b ≤ C.length - 1 by have := hb.2; omega) he.symm
        subst b
        fin_cases i <;> fin_cases i'
        all_goals first | exact (hne rfl).elim | exact (by
          simp [lower, upper] at ha hb
          omega)
      contact := by intro i j h; exact hpairs i j h.ne }
  have hs (i : Fin 3) : bag i ⊆ {v | v ∈ C.support} := by
    rintro v ⟨a, _, rfl⟩
    exact C.getVert_mem_support a
  apply clique_minor_of_common_contacts (s := 3) root B M hB hdis hroot
    (fun i j => (hCB i).mono_right (hs j)) (fun i j h => hCu i (hs j h)) hb
  intro i n
  refine ⟨_, hlo n, ?_⟩
  fin_cases n
  · simpa [lower] using (hroot_mark i).1
  · simpa [lower] using (hroot_mark i).2.1
  · simpa [lower] using (hroot_mark i).2.2

/-- Of six connected sets seeing five vertices, enlarge one away from the
five vertices until it sees a second set. The other four sets supply the
adjacencies among the five roots. -/
theorem k7_minor_of_five_common_contacts [Finite V] (hG : IsSevenConnected G)
    (root : Fin 5 ↪ V) (B : Fin 6 → Set V) (hB : ∀ i, (G.induce (B i)).Connected)
    (hdis : Pairwise fun i j => Disjoint (B i) (B j))
    (hroot : ∀ i j, root i ∉ B j) (hb : ∀ i j, ∃ x ∈ B j, G.Adj (root i) x) :
    HasK7Minor G := by
  let U := range root
  let S := (U ∪ ⋃ i : Fin 5, B i.succ)ᶜ
  have hBS : B 0 ⊆ S := by
    intro x hx
    rintro (⟨j, rfl⟩ | hy)
    · exact hroot j 0 hx
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      exact Set.disjoint_left.1 (hdis (Fin.succ_ne_zero j).symm) hx hj
  obtain ⟨x, hx⟩ := (hB 0).nonempty
  let K := (G.induce S).connectedComponentMk ⟨x, hBS hx⟩
  let D : Set V := Subtype.val '' K.supp
  have hDS : D ⊆ S := fun _ ⟨y, _, he⟩ => he ▸ y.2
  have hBD : B 0 ⊆ D := by
    intro y hy
    refine ⟨⟨y, hBS hy⟩, ?_, rfl⟩
    have hxy := ((hB 0).preconnected ⟨y, hy⟩ ⟨x, hx⟩).map (G.induceHomOfLE hBS).toHom
    exact ConnectedComponent.eq.2 hxy
  have hD : (G.induce D).Connected := by
    let f : K.toSimpleGraph →g G.induce D :=
      ⟨fun v => ⟨v.val.val, v.val, v.2, rfl⟩, fun h => h⟩
    apply K.connected_toSimpleGraph.map f
    rintro ⟨v, w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩
  have hDU : Disjoint D U := Set.disjoint_left.2 (fun _ hd hu => hDS hd (Or.inl hu))
  have hDB (j : Fin 5) : Disjoint D (B j.succ) :=
    Set.disjoint_left.2 (fun _ hd hj => hDS hd (Or.inr (mem_iUnion.2 ⟨j, hj⟩)))
  have hattach : ∃ j : Fin 5, ∃ v ∈ D, ∃ w ∈ B j.succ, G.Adj v w := by
    by_contra! hn
    let R := (U ∪ D)ᶜ
    have hr : R.Nonempty := by
      obtain ⟨y, hy⟩ := (hB (1 : Fin 6)).nonempty
      refine ⟨y, ?_⟩
      rintro (⟨i, rfl⟩ | hd)
      · exact hroot i 1 hy
      · exact Set.disjoint_left.1 (hDB 0) hd hy
    have hcut := hG.2 D R ⟨x, hBD hx⟩ hr
      (Set.disjoint_left.2 (fun _ hd hR => hR (Or.inr hd))) (by
        intro v hv w hw hvw
        by_cases hs : w ∈ S
        · obtain ⟨v', hv', rfl⟩ := hv
          have hm := K.mem_supp_of_adj_mem_supp hv'
            (show (G.induce S).Adj v' ⟨w, hs⟩ from hvw)
          exact hw (Or.inr ⟨⟨w, hs⟩, hm, rfl⟩)
        · have hw' : w ∈ U ∪ ⋃ j : Fin 5, B j.succ := Classical.not_not.1 hs
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hw'.resolve_left (fun hu => hw (Or.inl hu)))
          exact hn j v hv w hj hvw)
    have hsep : (D ∪ R)ᶜ = U := by
      ext v
      have hdu (h : v ∈ D) : v ∉ U := fun hu => Set.disjoint_left.1 hDU h hu
      by_cases hv : v ∈ D
      · simp [R, hv, show v ∉ U from hdu hv]
      · by_cases hU : v ∈ U <;> simp [R, hv, hU]
    rw [hsep] at hcut
    have hU : U.ncard = 5 := by simp [U, ncard_range_of_injective root.injective]
    omega
  obtain ⟨j, v, hv, w, hw, hadj⟩ := hattach
  let C : MinorModel (clique 2) G :=
    { bag := Fin.cases D (fun _ => B j.succ)
      connected := by
        intro i
        induction i using Fin.cases
        · exact hD
        · exact hB _
      disjoint := by
        intro i i' h
        fin_cases i <;> fin_cases i'
        · exact (h rfl).elim
        · exact hDB _
        · exact (hDB j).symm
        · exact (h rfl).elim
      contact := by
        intro i i' h
        fin_cases i <;> fin_cases i'
        · exact (h rfl).elim
        · exact ⟨v, hv, w, hw, hadj⟩
        · exact ⟨w, hw, v, hv, hadj.symm⟩
        · exact (h rfl).elim }
  let c (i : Fin 4) : Fin 6 := (j.succAbove i).succ
  have hc : Function.Injective c := (Fin.succ_injective _).comp Fin.succAbove_right_injective
  apply clique_minor_of_common_contacts (s := 4) root (B ∘ c) C
    (fun i => hB (c i)) (fun _ _ h => hdis (hc.ne h))
    (fun i j' => hroot i (c j')) ?_ ?_ (fun i j' => hb i (c j')) ?_
  · intro i i'
    fin_cases i'
    · exact (hDB (j.succAbove i)).symm
    · exact hdis (fun h => Fin.succAbove_ne j i ((Fin.succ_injective _) h))
  · intro i i'
    fin_cases i'
    · exact fun h => Set.disjoint_left.1 hDU h (mem_range_self i)
    · exact hroot i j.succ
  · intro i i'
    fin_cases i'
    · obtain ⟨y, hy, he⟩ := hb i 0
      exact ⟨y, hBD hy, he⟩
    · exact hb i j.succ

/-- An attachment class with at least five contacts contains at most five
members. This covers both larger-attachment cases of Lemma 2.1. -/
theorem large_attachment_class_le [Finite V] {I : Type} [Finite I]
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (U : Set V) (D : I → Set V)
    (hU : 5 ≤ U.ncard) (hD : ∀ i, (G.induce (D i)).Connected)
    (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hcontact : ∀ i, U ⊆ boundary G (D i)) : Nat.card I ≤ 5 := by
  classical
  by_contra! hn
  let := Fintype.ofFinite I
  have hi : 6 ≤ Fintype.card I := by rw [← Nat.card_eq_fintype_card]; omega
  let e : Fin 6 ↪ I := (Fin.castLEEmb hi).trans (Fintype.equivFin I).symm.toEmbedding
  have H (m : ℕ) (hm : m ≤ U.ncard) :
      ∃ root : Fin m ↪ V, ∀ j, root j ∈ U := by
    let := Fintype.ofFinite U
    have he : m ≤ Fintype.card U := by
      rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    let root : Fin m ↪ U := (Fin.castLEEmb he).trans (Fintype.equivFin U).symm.toEmbedding
    exact ⟨root.trans (Function.Embedding.subtype _), fun j => (root j).2⟩
  have hd' : Pairwise fun i j => Disjoint (D (e i)) (D (e j)) :=
    fun _ _ h => hd (e.injective.ne h)
  apply hfree
  by_cases h6 : 6 ≤ U.ncard
  · obtain ⟨root, hr⟩ := H 6 h6
    exact k7_minor_of_six_common_contacts root root.injective (D ∘ e)
      (fun i => hD (e i)) hd' (fun i j => (hcontact (e j) (hr i)).1)
      (fun i j => (hcontact (e j) (hr i)).2)
  · obtain ⟨root, hr⟩ := H 5 hU
    exact k7_minor_of_five_common_contacts hG root (D ∘ e)
      (fun i => hD (e i)) hd' (fun i j => (hcontact (e j) (hr i)).1)
      (fun i j => (hcontact (e j) (hr i)).2)

/-- A low-contact component has at least four attachments in the exceptional set. -/
theorem boundary_exceptional_card [Finite V] (hG : IsSevenConnected G)
    {A W D : Set V} (hW : 4 ≤ W.ncard) (hD : D.Nonempty)
    (hDW : Disjoint D W) (hsub : boundary G D ⊆ A ∪ W)
    (hcontact : (boundary G D ∩ W).ncard ≤ 3) :
    4 ≤ (boundary G D ∩ A).ncard := by
  let B := (D ∪ boundary G D)ᶜ
  have hB : B.Nonempty := by
    obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_ncard_lt_ncard
      (show (boundary G D ∩ W).ncard < W.ncard by omega)
    exact ⟨v, fun h => h.elim
      (fun hD => Set.disjoint_left.1 hDW hD hv) (fun hN => hv' ⟨hN, hv⟩)⟩
  have hsize := hG.2 D B hD hB (disjoint_left.2 (fun _ hx hy => hy (Or.inl hx)))
    (by
      intro a ha b hb hab
      exact hb (Or.inr ⟨fun hm => hb (Or.inl hm), a, ha, hab.symm⟩))
  have hset : (D ∪ B)ᶜ = boundary G D := by
    ext v
    dsimp [B, boundary]
    by_cases hv : v ∈ D <;> simp [hv]
  have hbound : boundary G D ⊆ (boundary G D ∩ A) ∪ (boundary G D ∩ W) := by
    intro v hv
    exact (hsub hv).elim (fun ha => Or.inl ⟨hv, ha⟩) (fun hw => Or.inr ⟨hv, hw⟩)
  have hsum := (ncard_le_ncard hbound).trans (ncard_union_le _ _)
  rw [hset] at hsize
  omega

/-- Count low-contact components and their contacts by the fibres of their
exact attachment sets. Each fibre bound is a separate graph-theoretic step. -/
theorem count_low_contacts {I : Type} [Finite I] [Finite V] (A W : Set V)
    (D : I → Set V) (hcontact : ∀ i, (boundary G (D i) ∩ W).ncard ≤ 3)
    (hfiber : ∀ U ⊆ A, {i | boundary G (D i) ∩ A = U}.ncard ≤ 97) :
    Nat.card I ≤ 97 * 2 ^ A.ncard ∧
      (⋃ i, boundary G (D i) ∩ W).ncard ≤ 291 * 2 ^ A.ncard := by
  classical
  let := Fintype.ofFinite I
  let A' := (Set.toFinite A).toFinset
  let f (i : I) := (Set.toFinite (boundary G (D i) ∩ A)).toFinset
  have hmap (i : I) : f i ∈ A'.powerset := by
    rw [Finset.mem_powerset]
    intro v hv
    exact (Set.toFinite A).mem_toFinset.2 ((Set.toFinite _).mem_toFinset.1 hv).2
  have hterm (U : Finset V) (hU : U ∈ A'.powerset) :
      (Finset.univ.filter (fun i => f i = U)).card ≤ 97 := by
    have hsub : (U : Set V) ⊆ A := by
      simpa [A'] using Finset.coe_subset.2 (Finset.mem_powerset.1 hU)
    have he : (↑(Finset.univ.filter (fun i => f i = U)) : Set I) =
        {i | boundary G (D i) ∩ A = (U : Set V)} := by
      ext i
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, mem_ofPred_eq, true_and]
      constructor
      · intro h
        simpa [f] using congrArg (fun S : Finset V => (S : Set V)) h
      · intro h
        apply Finset.coe_injective
        simpa [f] using h
    rw [← ncard_coe_finset, he]
    exact hfiber (U : Set V) hsub
  have hcard : Nat.card I ≤ 97 * 2 ^ A.ncard := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    calc
      _ = ∑ U ∈ A'.powerset, (Finset.univ.filter (fun i => f i = U)).card :=
        Finset.card_eq_sum_card_fiberwise (fun i _ => hmap i)
      _ ≤ ∑ _ ∈ A'.powerset, 97 := Finset.sum_le_sum hterm
      _ = _ := by simp [A', ← ncard_eq_toFinset_card A, Nat.mul_comm]
  refine ⟨hcard, ?_⟩
  calc
    _ ≤ ∑ i, (boundary G (D i) ∩ W).ncard := ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _ : I, 3 := Finset.sum_le_sum fun i _ => hcontact i
    _ = 3 * Nat.card I := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]
    _ ≤ _ := by
      simpa [← Nat.mul_assoc] using Nat.mul_le_mul_left 3 hcard

/-- The component vertex set, viewed in the original host. -/
def componentVertices {X : Set V} (D : (delete G X).ConnectedComponent) : Set V :=
  Subtype.val '' D.supp

/-- The vertices of a component of a vertex-deleted graph induce a connected
subgraph of the host. -/
theorem componentVertices_connected {X : Set V} (D : (delete G X).ConnectedComponent) :
    (G.induce (componentVertices D)).Connected := by
  let map : D.toSimpleGraph →g G.induce (componentVertices D) :=
    ⟨fun v => ⟨v.val.val, v.val, v.2, rfl⟩, fun h => h⟩
  apply D.connected_toSimpleGraph.map map
  rintro ⟨v, w, hw, rfl⟩
  exact ⟨⟨w, hw⟩, rfl⟩

/-- Distinct components have disjoint vertex sets in the host. -/
theorem componentVertices_disjoint {X : Set V} :
    Pairwise fun D E : (delete G X).ConnectedComponent =>
      Disjoint (componentVertices D) (componentVertices E) := by
  intro D E hne
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, he⟩
  have hvw : w = v := Subtype.ext he
  subst w
  exact hne (hv.symm.trans hw)

/-- Every external neighbour of a component belongs to the deletion set. -/
theorem componentVertices_boundary_subset {X : Set V} (D : (delete G X).ConnectedComponent) :
    boundary G (componentVertices D) ⊆ X := by
  intro x hx
  by_contra hx'
  obtain ⟨y, ⟨v, hv, rfl⟩, hxy⟩ := hx.2
  have hm : ⟨x, hx'⟩ ∈ D.supp := D.mem_supp_of_adj_mem_supp hv hxy.symm
  exact hx.1 ⟨⟨x, hx'⟩, hm, rfl⟩

/-- Reduction of Lemma 2.1(2) to its four-attachment case. The component
neighbourhood outside each component is computed in the original graph. -/
theorem low_contact_of_four_attachment_bound [Finite V]
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (A W : Set V)
    (hW : 4 ≤ W.ncard)
    (hcontact : ∀ D : (delete G (A ∪ W)).ConnectedComponent,
      (boundary G (componentVertices D) ∩ W).ncard ≤ 3)
    (hfour : ∀ U ⊆ A, U.ncard = 4 →
      {D : (delete G (A ∪ W)).ConnectedComponent |
        boundary G (componentVertices D) ∩ A = U}.ncard ≤ 97) :
    Nat.card (delete G (A ∪ W)).ConnectedComponent ≤ 97 * 2 ^ A.ncard ∧
      (⋃ D : (delete G (A ∪ W)).ConnectedComponent, boundary G (componentVertices D) ∩ W).ncard ≤
        291 * 2 ^ A.ncard := by
  let J := delete G (A ∪ W)
  let := Finite.of_surjective J.connectedComponentMk (fun D => D.exists_rep)
  have inside (D : J.ConnectedComponent) : componentVertices D ⊆ (A ∪ W)ᶜ :=
    fun _ ⟨v, _, he⟩ => he ▸ v.2
  have hmin (D : J.ConnectedComponent) : 4 ≤ (boundary G (componentVertices D) ∩ A).ncard :=
    boundary_exceptional_card hG hW (by
      obtain ⟨v, hv⟩ := D.nonempty_supp
      exact ⟨v.val, v, hv, rfl⟩)
      (Set.disjoint_left.2 (fun _ h hw => inside D h (Or.inr hw))) (componentVertices_boundary_subset D) (hcontact D)
  apply count_low_contacts A W (fun D : J.ConnectedComponent => componentVertices D) hcontact
  intro U hU
  by_cases h4 : U.ncard = 4
  · exact hfour U hU h4
  let I := {D : J.ConnectedComponent | boundary G (componentVertices D) ∩ A = U}
  change I.ncard ≤ 97
  by_contra! h
  have hIn : I.Nonempty := (ncard_pos (Set.toFinite _)).1 (by omega)
  obtain ⟨D, hD⟩ := hIn
  have hU' : 5 ≤ U.ncard := by
    have hm := hmin D
    change boundary G (componentVertices D) ∩ A = U at hD
    rw [hD] at hm
    omega
  have hfiber := large_attachment_class_le (I := I) hG hfree U
    (fun D => componentVertices D.val) hU' (fun D => componentVertices_connected D.val)
    (fun _ _ hDE => componentVertices_disjoint (fun he => hDE (Subtype.ext he))) (fun D => by
      rw [← show boundary G (componentVertices D.val) ∩ A = U from D.2]
      exact inter_subset_left)
  rw [Nat.card_coe_set_eq] at hfiber
  omega

end Paper2.HighTangle
