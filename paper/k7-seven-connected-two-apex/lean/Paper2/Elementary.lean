module

public import Paper2.Basic

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {U V W : Type} {G : SimpleGraph V}

theorem IsPlanar.ofEmbedding {H : SimpleGraph W} (h : IsPlanar G) (e : H ↪g G) :
    IsPlanar H := by
  obtain ⟨d⟩ := h
  refine ⟨{
    pt := d.pt ∘ e
    line := fun u v => d.line (e u) (e v)
    finite := by
      have : Finite V := Finite.of_finite_univ d.finite
      let : Finite W := Finite.of_injective e e.injective
      exact finite_univ
    injOn := fun _ _ _ _ h => e.injective (d.injOn trivial trivial h)
    line_comm := fun u v => d.line_comm (e u) (e v)
    isLine := fun _ _ _ _ h => d.isLine _ trivial _ trivial (e.map_rel_iff.2 h)
    inter := ?_
    avoid := ?_ }⟩
  · intro a _ b _ c _ f _ hab hcf hne z hz
    have hm : s(e a, e b) ≠ s(e c, e f) := by
      intro he
      exact hne (Sym2.map.injective e.injective he)
    obtain ⟨x, ⟨hx, hy⟩, rfl⟩ :=
      d.inter _ trivial _ trivial _ trivial _ trivial (e.map_rel_iff.2 hab)
        (e.map_rel_iff.2 hcf) hm hz
    have pull : ∀ {u v : W}, x ∈ ({e u, e v} : Set V) →
        ∃ t ∈ ({u, v} : Set W), e t = x := by
      intro u v ht
      rcases ht with h | h
      · exact ⟨u, by simp, h.symm⟩
      · exact ⟨v, by simp, h.symm⟩
    obtain ⟨y, hy₁, ey⟩ := pull hx
    obtain ⟨w, hw₁, ew⟩ := pull hy
    have h := e.injective (ey.trans ew.symm)
    exact ⟨y, ⟨hy₁, h.symm ▸ hw₁⟩, congrArg d.pt ey⟩
  · intro u _ v _ huv w _ h
    exact (d.avoid _ trivial _ trivial (e.map_rel_iff.2 huv) _ trivial h).imp
      (fun h => e.injective h) (fun h => e.injective h)

theorem IsPlanar.delete_mono {A B : Set V} (h : IsPlanar (delete G A)) (hAB : A ⊆ B) :
    IsPlanar (delete G B) :=
  h.ofEmbedding ⟨⟨fun v => ⟨v.1, fun hv => v.2 (hAB hv)⟩,
    fun _ _ he => Subtype.ext (congrArg (fun a => a.val) he)⟩, Iff.rfl⟩

theorem IsKApex.exists_delete_eq [Finite V] {k : ℕ} (h : IsKApex k G) (hk : k ≤ order V) :
    ∃ S : Set V, S.ncard = k ∧ IsPlanar (delete G S) := by
  obtain ⟨A, hA, hp⟩ := h
  have hle : k - A.ncard ≤ Aᶜ.ncard := by rw [Set.ncard_compl]; change k ≤ Nat.card V at hk; omega
  obtain ⟨B, hB, hcard⟩ := Set.exists_subset_card_eq hle
  refine ⟨A ∪ B, ?_, hp.delete_mono Set.subset_union_left⟩
  rw [Set.ncard_union_eq (disjoint_compl_right.mono_right hB), hcard]
  omega

theorem order_delete [Finite V] (S : Set V) : order ↥Sᶜ = order V - S.ncard := by
  simpa using Set.ncard_compl S

theorem degree_le [Finite V] (G : SimpleGraph V) (v : V) :
    degree G v ≤ order V - 1 := by
  have hs : G.neighborSet v ⊆ ({v} : Set V)ᶜ := by
    intro w hw h
    have he : w = v := h
    exact G.irrefl (he ▸ hw)
  simpa [degree, Set.ncard_compl] using Set.ncard_le_ncard hs

theorem degree_delete_add [Finite V] (S : Set V) (v : ↥Sᶜ) :
    degree G v ≤ degree (delete G S) v + S.ncard := by
  let f : ↥Sᶜ → V := Subtype.val
  have hm := Set.ncard_image_of_injective ((delete G S).neighborSet v)
    (f := f) Subtype.val_injective
  have hsub : G.neighborSet v ⊆ f '' (delete G S).neighborSet v ∪ S := by
    intro y hy
    by_cases hyS : y ∈ S
    · exact Or.inr hyS
    · exact Or.inl ⟨⟨y, hyS⟩, hy, rfl⟩
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans_eq (by simp [degree, hm]))

theorem sum_degree [Fintype V] (G : SimpleGraph V) :
    ∑ v, degree G v = 2 * edgeCount G := by
  classical
  simpa [degree, edgeCount, SimpleGraph.degree, Set.ncard_eq_toFinset_card,
    SimpleGraph.neighborFinset, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card'] using G.sum_degrees_eq_twice_card_edges

theorem edges_ge_of_minDegree [Finite V] {d : ℕ} (h : MinDegree G d) :
    order V * d ≤ 2 * edgeCount G := by
  classical
  let := Fintype.ofFinite V
  rw [← sum_degree G, order, Nat.card_eq_fintype_card]
  calc
    Fintype.card V * d = ∑ _ : V, d := by simp
    _ ≤ ∑ v, degree G v := Finset.sum_le_sum (fun v _ => h v)

theorem colour_extend [Finite V] {k m : ℕ} {S : Set V}
    (h : (delete G S).Colorable k) (hs : S.ncard ≤ m) : G.Colorable (k + m) := by
  classical
  let := Fintype.ofFinite ↥S
  let e := Fintype.equivFin ↥S
  have he : Fintype.card ↥S ≤ m := by simpa [Set.fintypeCard_eq_ncard] using hs
  obtain ⟨c⟩ := h
  let f : V → Fin (k + m) := fun v =>
    if hv : v ∈ S then Fin.natAdd k (Fin.castLE he (e ⟨v, hv⟩))
    else Fin.castAdd m (c ⟨v, hv⟩)
  refine ⟨⟨f, ?_⟩⟩
  intro u v huv heq
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [f, hu, hv, dite_true, dite_false] at heq
  · exact huv.ne (congrArg Subtype.val (e.injective (Fin.ext (by
      have h := congrArg Fin.val heq
      simpa using h))))
  · have h := congrArg Fin.val heq
    have hb := (c ⟨v, hv⟩).isLt
    simp only [Fin.val_natAdd, Fin.val_castLE, Fin.val_castAdd] at h
    omega
  · have h := congrArg Fin.val heq
    have hb := (c ⟨u, hu⟩).isLt
    simp only [Fin.val_natAdd, Fin.val_castLE, Fin.val_castAdd] at h
    omega
  · exact c.valid (show (delete G S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
      (Fin.ext (congrArg (fun x : Fin (k + m) => x.val) heq))

theorem edgeCount_iso {H : SimpleGraph W} [Finite V] [Finite W] (e : G ≃g H) :
    edgeCount G = edgeCount H := by
  classical
  let := Fintype.ofFinite G.edgeSet
  let := Fintype.ofFinite H.edgeSet
  simpa [edgeCount, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card] using e.card_edgeFinset_eq

theorem edgeCount_strict {H : SimpleGraph V} [Finite V] (h : G < H) :
    edgeCount G < edgeCount H :=
  Set.ncard_lt_ncard (SimpleGraph.edgeSet_strict_mono h)

def MinorModel.ofHom {H : SimpleGraph W} (e : H →g G)
    (he : Function.Injective e) : MinorModel H G where
  bag i := {e i}
  connected i := by
    let : Subsingleton ↥({e i} : Set V) :=
      ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    let : Nonempty ↥({e i} : Set V) := ⟨⟨e i, rfl⟩⟩
    exact ⟨fun a b => (Subsingleton.elim a b) ▸ Reachable.rfl⟩
  disjoint i j hij := Set.disjoint_left.2 (fun _ hi hj => hij (he (hi.symm.trans hj)))
  contact := by
    intro i j hij
    exact ⟨_, rfl, _, rfl, e.map_adj hij⟩

end Paper2
