module

public import Paper2.HighTangle.External

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V I : Type} {G : SimpleGraph V} {D : I → Set V}

/-- A nonempty pocket with at most three contacts in the graph retained on
`S` meets the rim `C` of the deleted disc. Only rim vertices of `S` can
see the discarded vertices, and four prescribed rim vertices survive. -/
theorem pocket_meets_inner_rim [Finite V] (hG : IsKConnected 4 G) {S C : Set V}
    (hC : 4 ≤ C.ncard)
    (hsep : ∀ x ∈ S \ C, ∀ y ∉ S, ¬ G.Adj x y)
    (P : Set S) (hP : P.Nonempty) (hsize : (boundary (G.induce S) P).ncard ≤ 3) :
    ((Subtype.val '' P) ∩ C).Nonempty := by
  let Q : Set V := Subtype.val '' P
  by_contra hn
  have hnQ : Disjoint Q C := Set.disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hn)
  have hQS : Q ⊆ S := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hN : boundary G Q = Subtype.val '' boundary (G.induce S) P := by
    ext v
    constructor
    · rintro ⟨hv, u, hu, hadj⟩
      have hvS : v ∈ S := by
        by_contra hvS
        exact hsep u ⟨hQS hu, fun hc => Set.disjoint_left.1 hnQ hu hc⟩ v hvS hadj.symm
      obtain ⟨x, hx, rfl⟩ := hu
      exact ⟨⟨v, hvS⟩, ⟨fun h => hv ⟨⟨v, hvS⟩, h, rfl⟩, x, hx, hadj⟩, rfl⟩
    · rintro ⟨v, ⟨hv, u, hu, h⟩, rfl⟩
      exact ⟨fun ⟨x, hx, he⟩ => hv (Subtype.ext he ▸ hx), u.val, ⟨u, hu, rfl⟩, h⟩
  have hbound : (boundary G Q).ncard ≤ 3 := by
    rw [hN, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hsize
  let B := (Q ∪ boundary G Q)ᶜ
  have hB : B.Nonempty := by
    obtain ⟨x, hxC, hx⟩ := exists_mem_notMem_of_ncard_lt_ncard
      (show (boundary G Q).ncard < C.ncard by omega)
    exact ⟨x, fun h => h.elim (fun h => Set.disjoint_left.1 hnQ h hxC) hx⟩
  have hcut := hG.2 Q B (hP.image _) hB
    (Set.disjoint_left.2 fun _ hx hy => hy (Or.inl hx))
    (fun x hx y hy hadj => hy (Or.inr ⟨fun hyQ => hy (Or.inl hyQ), x, hx, hadj.symm⟩))
  have he : (Q ∪ B)ᶜ = boundary G Q := by
    ext v
    dsimp [B, boundary]
    by_cases hv : v ∈ Q <;> simp [hv]
  rw [he] at hcut
  omega

/-- Shortcut a walk through clique-completed pockets. Each vertex of the
new walk is a surviving vertex of the allowed set `S`. -/
theorem pocketCompletion_reachable (hd : Pairwise fun i j =>
    Disjoint (D i) (D j) ∧ Disjoint (boundary G (D i)) (D j))
    {S : Set V} {a b : ↥((⋃ i, D i)ᶜ)} (ha : a.val ∈ S) (hb : b.val ∈ S)
    (h : (G.induce S).Reachable ⟨a.val, ha⟩ ⟨b.val, hb⟩) :
    ((pocketCompletion G D).induce (Subtype.val ⁻¹' S)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  classical
  let H := (pocketCompletion G D).induce (Subtype.val ⁻¹' S)
  let a' : ↥(Subtype.val ⁻¹' S : Set ↥((⋃ i, D i)ᶜ)) := ⟨a, ha⟩
  let state (v : S) : Prop :=
    ∃ u, H.Reachable a' u ∧ (u.val.val = v.val ∨
      ∃ i, v.val ∈ D i ∧ u.val.val ∈ boundary G (D i))
  have avoids (u : ↥(Subtype.val ⁻¹' S : Set ↥((⋃ i, D i)ᶜ))) (i : I) :
      u.val.val ∉ D i := fun h => u.val.property (mem_iUnion.2 ⟨i, h⟩)
  have extend {u : ↥(Subtype.val ⁻¹' S : Set ↥((⋃ i, D i)ᶜ))} {v : S}
      (hu : H.Reachable a' u) (hv : v.val ∉ ⋃ i, D i)
      (hedge : G.Adj u.val.val v.val ∨ ∃ i, u.val.val ∈ boundary G (D i) ∧
        v.val ∈ boundary G (D i)) : state v := by
    let v' : ↥(Subtype.val ⁻¹' S : Set ↥((⋃ i, D i)ᶜ)) := ⟨⟨v.val, hv⟩, v.property⟩
    have hreach : H.Reachable a' v' := by
      by_cases he : u.val.val = v.val
      · have huv : u = v' := Subtype.ext (Subtype.ext he)
        exact huv ▸ hu
      · exact hu.trans (show H.Adj u v' from ⟨fun he' => he (congrArg Subtype.val he'), hedge⟩).reachable
    exact ⟨v', hreach, Or.inl rfl⟩
  have step {v w : S} (e : (G.induce S).Adj v w) : state v → state w := by
    rintro ⟨u, hu, he | ⟨i, hvi, hui⟩⟩
    · by_cases hw : w.val ∈ ⋃ i, D i
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hw
        exact ⟨u, hu, Or.inr ⟨j, hj, avoids u j, w.val, hj, he.symm ▸ e⟩⟩
      · exact extend hu hw (Or.inl (he.symm ▸ e))
    · by_cases hwi : w.val ∈ D i
      · exact ⟨u, hu, Or.inr ⟨i, hwi, hui⟩⟩
      have hboundary : w.val ∈ boundary G (D i) :=
        ⟨hwi, v.val, hvi, (show G.Adj v.val w.val from e).symm⟩
      have hw : w.val ∉ ⋃ j, D j := by
        intro hw
        obtain ⟨j, hwind⟩ := mem_iUnion.1 hw
        by_cases he : i = j
        · exact hwi (he ▸ hwind)
        · exact Set.disjoint_left.1 (hd he).2 hboundary hwind
      exact extend hu hw (Or.inr ⟨i, hui, hboundary⟩)
  obtain ⟨p⟩ := h
  have follow {v w : S} (q : (G.induce S).Walk v w) : state v → state w := by
    induction q with
    | nil => exact id
    | cons e _ ih => exact ih ∘ step e
  obtain ⟨u, hu, he | ⟨i, hbi, _⟩⟩ := follow p ⟨a', Reachable.rfl, Or.inl rfl⟩
  · exact (show u = ⟨b, hb⟩ from Subtype.ext (Subtype.ext he)) ▸ hu
  · exact (b.property (mem_iUnion.2 ⟨i, hbi⟩)).elim

/-- The surviving vertices of a connected bridge stay connected after the
pocket completions, provided the bridge has at least one surviving vertex. -/
theorem pocketCompletion_connected (hd : Pairwise fun i j =>
    Disjoint (D i) (D j) ∧ Disjoint (boundary G (D i)) (D j))
    {S : Set V} (hS : (G.induce S).Connected) (hsurvive : (S \ ⋃ i, D i).Nonempty) :
    ((pocketCompletion G D).induce (Subtype.val ⁻¹' S)).Connected := by
  obtain ⟨a, ha, ha'⟩ := hsurvive
  refine (connected_iff_exists_forall_reachable _).2 ⟨⟨⟨a, ha'⟩, ha⟩, ?_⟩
  rintro ⟨b, hb⟩
  exact pocketCompletion_reachable hd ha hb (hS.preconnected ⟨a, ha⟩ ⟨b.val, hb⟩)

/-- A vertex outside the pockets and their boundaries keeps precisely its
old contacts. In particular no clique edge is added at the protected collar. -/
theorem pocketCompletion_adj_protected {u v : ↥((⋃ i, D i)ᶜ)}
    (hu : ∀ i, u.val ∉ boundary G (D i)) :
    (pocketCompletion G D).Adj u v ↔ G.Adj u.val v.val := by
  constructor
  · rintro ⟨_, h | ⟨i, hi, _⟩⟩
    · exact h
    · exact (hu i hi).elim
  · intro h
    exact ⟨fun he => h.ne (congrArg Subtype.val he), Or.inl h⟩

end Paper2.HighTangle
