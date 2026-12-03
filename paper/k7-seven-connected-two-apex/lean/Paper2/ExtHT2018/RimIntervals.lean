module

public import Paper2.ExtHT2018.RimOrder

/-! A rooted four-clique minor from four cyclic intervals and two crossing paths. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

private def rimInterval (f : Fin n ↪ V) (a b : ℕ) : Set V :=
  f '' {i | a ≤ i.val ∧ i.val < b}

private theorem rimInterval_connected (f : Fin n ↪ V)
    (hstep : ∀ i j : Fin n, i.val + 1 = j.val → G.Adj (f i) (f j))
    {a b : ℕ} (hab : a < b) (hbn : b ≤ n) :
    (G.induce (rimInterval f a b)).Connected := by
  let root : (rimInterval f a b) := ⟨f ⟨a, hab.trans_le hbn⟩, ⟨_, ⟨le_rfl, hab⟩, rfl⟩⟩
  have link (k : ℕ) (hk : a ≤ k) (hk' : k < b) :
      (G.induce (rimInterval f a b)).Reachable root
        ⟨f ⟨k, hk'.trans_le hbn⟩, ⟨_, ⟨hk, hk'⟩, rfl⟩⟩ := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases he : a = k
      · subst k
        exact Reachable.rfl
      · have hprev : a ≤ k - 1 := by omega
        have hprev' : k - 1 < b := by omega
        have hsmall : k - 1 < k := by omega
        exact (ih _ hsmall hprev hprev').trans
          (show (G.induce (rimInterval f a b)).Adj
              ⟨f ⟨k - 1, hprev'.trans_le hbn⟩, ⟨_, ⟨hprev, hprev'⟩, rfl⟩⟩
              ⟨f ⟨k, hk'.trans_le hbn⟩, ⟨_, ⟨hk, hk'⟩, rfl⟩⟩
            from hstep _ _ (by change k - 1 + 1 = k; omega)).reachable
  have reach (v : rimInterval f a b) : (G.induce (rimInterval f a b)).Reachable root v := by
    obtain ⟨_, i, hi, rfl⟩ := v
    exact link i.val hi.1 hi.2
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (reach u).symm.trans (reach v), ⟨root⟩⟩

private def rimFourCycle : SimpleGraph (Fin 4) :=
  addEdge (addEdge (addEdge (addEdge ⊥ 0 1) 1 2) 2 3) 3 0

private theorem rimFourCycle_with_chords :
    addEdge (addEdge rimFourCycle 1 3) 2 0 = ⊤ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rimFourCycle, addEdge, SimpleGraph.fromRel]

private theorem walk_prefix_ends {x y : V} (p : G.Walk x y) (hp : p.IsPath) (hne : x ≠ y)
    {z : V} (hz : z ∈ p.dropLast.support) : z ∈ p.support ∧ z ≠ y := by
  have h := p.support_dropLast_concat (Walk.not_nil_of_ne hne)
  have hnd := hp.support_nodup
  rw [← h, List.nodup_append'] at hnd
  exact ⟨by rw [← h]; exact List.mem_append_left _ hz,
    fun he => hnd.2.2 hz (he.symm ▸ List.mem_singleton_self y)⟩

/-- Contract successive rim intervals to four connected bags. The
crossing paths add the two missing contacts while preserving the
vertices in each interval. -/
theorem exists_minorModel_of_rim_intervals
    (f : Fin n ↪ V) (hstep : ∀ i j : Fin n, i.val + 1 = j.val → G.Adj (f i) (f j))
    (hclose : ∀ i j : Fin n, i.val + 1 = n → j.val = 0 → G.Adj (f i) (f j))
    {r t u v : ℕ} (hr : 0 < r) (ht : r < t) (hu : t < u) (hv : u < v) (hn : v ≤ n)
    {a b c d : Fin n}
    (ha : r ≤ a.val ∧ a.val < t) (hb : t ≤ b.val ∧ b.val < u)
    (hc : u ≤ c.val ∧ c.val < v) (hd : d.val < r ∨ v ≤ d.val)
    (p : G.Walk (f a) (f c)) (q : G.Walk (f b) (f d))
    (hp : p.IsPath) (hq : q.IsPath)
    (hpmeet : ∀ x ∈ p.support, x ∈ range f → x = f a ∨ x = f c)
    (hqmeet : ∀ x ∈ q.support, x ∈ range f → x = f b ∨ x = f d)
    (hdj : p.support.Disjoint q.support) :
    ∃ L : MinorModel (⊤ : SimpleGraph (Fin 4)) G,
      (∀ i, L.bag i ⊆ range f ∪ {x | x ∈ p.support} ∪ {x | x ∈ q.support}) ∧
      (∀ i : Fin n, (i.val < r ∨ v ≤ i.val) → f i ∈ L.bag 0) ∧
      (∀ i : Fin n, r ≤ i.val → i.val < t → f i ∈ L.bag 1) ∧
      (∀ i : Fin n, t ≤ i.val → i.val < u → f i ∈ L.bag 2) ∧
      ∀ i : Fin n, u ≤ i.val → i.val < v → f i ∈ L.bag 3 := by
  classical
  let colour (i : Fin n) : Fin 4 :=
    if i.val < r ∨ v ≤ i.val then 0 else if i.val < t then 1 else if i.val < u then 2 else 3
  let bag (i : Fin 4) : Set V := f '' {j | colour j = i}
  have h0 (i : Fin n) : colour i = 0 ↔ i.val < r ∨ v ≤ i.val := by
    simp only [colour]
    split_ifs <;> simp_all
  have h1 (i : Fin n) : colour i = 1 ↔ r ≤ i.val ∧ i.val < t := by
    simp only [colour]
    split_ifs <;> simp only [Fin.isValue, Fin.reduceEq, true_iff, false_iff] <;> omega
  have h2 (i : Fin n) : colour i = 2 ↔ t ≤ i.val ∧ i.val < u := by
    simp only [colour]
    split_ifs <;> simp only [Fin.isValue, Fin.reduceEq, true_iff, false_iff] <;> omega
  have h3 (i : Fin n) : colour i = 3 ↔ u ≤ i.val ∧ i.val < v := by
    simp only [colour]
    split_ifs <;> simp only [Fin.isValue, Fin.reduceEq, true_iff, false_iff] <;> omega
  have bag0 : bag 0 = rimInterval f 0 r ∪ rimInterval f v n := by
    rw [rimInterval, rimInterval, ← Set.image_union]
    apply congrArg (fun A => f '' A)
    ext i
    change colour i = 0 ↔ (0 ≤ i.val ∧ i.val < r) ∨ (v ≤ i.val ∧ i.val < n)
    simp [h0, i.isLt]
  have bag1 : bag 1 = rimInterval f r t := by
    apply congrArg (fun A => f '' A)
    ext i
    exact h1 i
  have bag2 : bag 2 = rimInterval f t u := by
    apply congrArg (fun A => f '' A)
    ext i
    exact h2 i
  have bag3 : bag 3 = rimInterval f u v := by
    apply congrArg (fun A => f '' A)
    ext i
    exact h3 i
  have hBag i : bag i ⊆ range f := by
    rintro x ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  have hzero {i : Fin n} (h : i.val < r ∨ v ≤ i.val) : f i ∈ bag 0 :=
    ⟨i, (h0 _).2 h, rfl⟩
  have hone {i : Fin n} (h : r ≤ i.val) (h' : i.val < t) : f i ∈ bag 1 :=
    ⟨i, (h1 _).2 ⟨h,h'⟩, rfl⟩
  have htwo {i : Fin n} (h : t ≤ i.val) (h' : i.val < u) : f i ∈ bag 2 :=
    ⟨i, (h2 _).2 ⟨h,h'⟩, rfl⟩
  have hthree {i : Fin n} (h : u ≤ i.val) (h' : i.val < v) : f i ∈ bag 3 :=
    ⟨i, (h3 _).2 ⟨h,h'⟩, rfl⟩
  let z : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n-1, by omega⟩
  have hC₀ : (G.induce (bag 0)).Connected := by
    rw [bag0]
    have hL := rimInterval_connected (G := G) f hstep hr (by omega)
    by_cases hn' : v < n
    · refine connected_induce_union hL.preconnected (rimInterval_connected f hstep hn' le_rfl).preconnected
        (show f z ∈ rimInterval f 0 r from ⟨z, ⟨Nat.zero_le _, hr⟩, rfl⟩)
        (show f last ∈ rimInterval f v n from ⟨last, ⟨by dsimp [last]; omega, last.isLt⟩, rfl⟩)
        (hclose last z (by dsimp [last]; omega) rfl).symm
    · have hEmpty : rimInterval f v n = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro _ ⟨i, hi, _⟩
        change v ≤ i.val ∧ i.val < n at hi
        omega
      rw [hEmpty, union_empty]
      exact hL
  have hC : ∀ i, (G.induce (bag i)).Connected := by
    intro i
    fin_cases i
    · exact hC₀
    · change (G.induce (bag 1)).Connected
      rw [bag1]
      exact rimInterval_connected f hstep ht (by omega)
    · change (G.induce (bag 2)).Connected
      rw [bag2]
      exact rimInterval_connected f hstep hu (by omega)
    · change (G.induce (bag 3)).Connected
      rw [bag3]
      exact rimInterval_connected f hstep hv hn
  have hD : Pairwise (fun i j => Disjoint (bag i) (bag j)) := by
    intro i j hne
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    have he' : b = a := f.injective he
    subst b
    exact hne (ha.symm.trans hb)
  have contact_step {s : ℕ} (hs : 0 < s) (hsn : s < n) {i j : Fin 4}
      (ha : f ⟨s-1, by omega⟩ ∈ bag i) (hb : f ⟨s, hsn⟩ ∈ bag j) :
      ∃ x ∈ bag i, ∃ y ∈ bag j, G.Adj x y :=
    ⟨_, ha, _, hb, hstep _ _ (by change s - 1 + 1 = s; omega)⟩
  have ca : ∃ x ∈ bag 0, ∃ y ∈ bag 1, G.Adj x y :=
    contact_step (s := r) hr (by omega) (hzero (Or.inl (by change r - 1 < r; omega))) (hone le_rfl ht)
  have cb : ∃ x ∈ bag 1, ∃ y ∈ bag 2, G.Adj x y :=
    contact_step (s := t) (by omega) (by omega)
      (hone (by change r ≤ t - 1; omega) (by change t - 1 < t; omega)) (htwo le_rfl hu)
  have cc : ∃ x ∈ bag 2, ∃ y ∈ bag 3, G.Adj x y :=
    contact_step (s := u) (by omega) (by omega)
      (htwo (by change t ≤ u - 1; omega) (by change u - 1 < u; omega)) (hthree le_rfl hv)
  have cd : ∃ x ∈ bag 3, ∃ y ∈ bag 0, G.Adj x y := by
    by_cases ht' : v < n
    · exact contact_step (s := v) (by omega) ht'
        (hthree (by change u ≤ v - 1; omega) (by change v - 1 < v; omega)) (hzero (Or.inr le_rfl))
    · exact ⟨f last, hthree (by dsimp [last]; omega) (by dsimp [last]; omega), f z,
        hzero (Or.inl hr), hclose last z (by dsimp [last]; omega) rfl⟩
  let N : MinorModel rimFourCycle G := {
    bag := bag
    connected := hC
    disjoint := hD
    contact := by
      intro i j h
      fin_cases i <;> fin_cases j
      all_goals first
        | exact ca | exact cb | exact cc | exact cd
        | solve
          | obtain ⟨x, hx, y, hy, he⟩ := ca; exact ⟨y, hy, x, hx, he.symm⟩
          | obtain ⟨x, hx, y, hy, he⟩ := cb; exact ⟨y, hy, x, hx, he.symm⟩
          | obtain ⟨x, hx, y, hy, he⟩ := cc; exact ⟨y, hy, x, hx, he.symm⟩
          | obtain ⟨x, hx, y, hy, he⟩ := cd; exact ⟨y, hy, x, hx, he.symm⟩
        | simp [rimFourCycle, addEdge, SimpleGraph.fromRel] at h }
  have hAvoid {i j : Fin 4} {x y : V} (w : G.Walk x y) (hw : w.IsPath)
      (hne : x ≠ y) (hx : x ∈ bag i)
      (hmeet : ∀ z ∈ w.support, z ∈ range f → z = x ∨ z = y) (hij : j ≠ i) :
      Disjoint {z | z ∈ w.dropLast.support} (bag j) := by
    rw [Set.disjoint_left]
    intro z hz hzb
    obtain ⟨hzW, hzY⟩ := walk_prefix_ends w hw hne hz
    have he := (hmeet z hzW (hBag j hzb)).resolve_right hzY
    exact Set.disjoint_left.mp (hD hij) (he ▸ hzb) hx
  have hpa := hone ha.1 ha.2
  have hpc := hthree hc.1 hc.2
  have hqb := htwo hb.1 hb.2
  have hqd := hzero hd
  have hpn : f a ≠ f c := f.injective.ne (fun h => by rw [h] at ha; omega)
  have hqn : f b ≠ f d := f.injective.ne (fun h => by rw [h] at hb; omega)
  obtain ⟨P, hP⟩ := exists_minorModel_addEdgeAlong N hpa hpc hpn p (fun _ h => hAvoid p hp hpn hpa hpmeet h)
  have hqAvoid i (hi : i ≠ 2) :
      Disjoint {x | x ∈ q.dropLast.support} (P.bag i) := by
    rw [Set.disjoint_left]
    intro x hx hxP
    rcases (hP i).2 hxP with hxN | hxp
    · exact Set.disjoint_left.mp (hAvoid q hq hqn hqb hqmeet hi) hx hxN
    · exact hdj hxp (walk_prefix_ends q hq hqn hx).1
  obtain ⟨Q, hQ⟩ := exists_minorModel_addEdgeAlong P ((hP 2).1 hqb) ((hP 0).1 hqd) hqn q hqAvoid
  have hBounds i : Q.bag i ⊆ range f ∪ {x | x ∈ p.support} ∪ {x | x ∈ q.support} :=
    (hQ i).2.trans (union_subset_union_left _ ((hP i).2.trans (union_subset_union_left _ (hBag i))))
  have hkeep i : bag i ⊆ Q.bag i := (hP i).1.trans (hQ i).1
  rw [← rimFourCycle_with_chords]
  exact ⟨Q, hBounds, fun _ h => hkeep 0 (hzero h), fun _ h h' => hkeep 1 (hone h h'),
    fun _ h h' => hkeep 2 (htwo h h'), fun _ h h' => hkeep 3 (hthree h h')⟩

end Paper2.Surfaces.HegdeThomas
