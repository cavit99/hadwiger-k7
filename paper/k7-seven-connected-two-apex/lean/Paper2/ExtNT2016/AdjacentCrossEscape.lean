module

public import Paper2.ExtNT2016.LadderObstructions

/-! Extending an inner foot of a cross to an exterior attachment. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

private theorem append_path_at_contact {u v w : V} {P : G.Walk u v} {Q : G.Walk v w}
    (hP : P.IsPath) (hQ : Q.IsPath) (hMeet : ∀ x ∈ P.support, x ∈ Q.support → x = v) :
    (P.append Q).IsPath := by
  apply (Walk.isPath_append P Q).mpr
  refine ⟨hP, hQ.tail, ?_⟩
  intro x hx hx'
  have he := hMeet x hx (List.mem_of_mem_tail hx')
  have hn := hQ.support_nodup
  rw [← Q.cons_tail_support, List.nodup_cons] at hn
  exact hn.1 (he ▸ hx')

private theorem extend_cross_path {a b y z : V} {Z D : Set V}
    (P : OffLadderPath S a b) (hPZ : ∀ x ∈ P.walk.support, x ∉ Z)
    (hy : y ∈ S.carrier.verts) (hyZ : y ∉ Z)
    (hD : D ⊆ (S.carrier.verts ∪ Z)ᶜ) (hzD : z ∈ D) (hz : z ∈ P.walk.support)
    (R : G.Walk y z) (hR : R.IsPath)
    (hRD : ∀ x ∈ R.support, x = y ∨ x ∈ D)
    (hMeet : ∀ x ∈ R.support, x ∈ P.walk.support → x = z) :
    ∃ L : OffLadderPath S a y, {x | x ∈ L.walk.support} ⊆
      ({x | x ∈ P.walk.support} ∪ {x | x ∈ R.support}) ∧
      ∀ x ∈ L.walk.support, x ∉ Z := by
  classical
  let p := P.walk.takeUntil z hz
  let q := R.reverse
  have hq (x : V) : x ∈ q.support ↔ x ∈ R.support := by
    change x ∈ R.reverse.support ↔ _
    rw [Walk.support_reverse, List.mem_reverse]
  have hps : p.support ⊆ P.walk.support := P.walk.support_takeUntil_subset_support hz
  have hp : p.IsPath := P.isPath.takeUntil hz
  have hap : a ≠ z := fun h => hD (h.symm ▸ hzD) (Or.inl P.start_mem)
  have hbz : b ≠ z := fun h => hD (h.symm ▸ hzD) (Or.inl P.end_mem)
  have hnp : ¬ p.Nil := fun h => hap h.eq
  have hnq : ¬ q.Nil := fun h => hD hzD (Or.inl (h.eq.symm ▸ hy))
  have hpath : (p.append q).IsPath := append_path_at_contact hp hR.reverse
    (fun x hx hx' => hMeet x ((hq x).mp hx') (hps hx))
  have hlen : 1 < (p.append q).length := by
    have h₁ : 0 < p.length := Nat.pos_of_ne_zero fun h => hnp (Walk.length_eq_zero_iff.mp h)
    have h₂ : 0 < q.length := Nat.pos_of_ne_zero fun h => hnq (Walk.length_eq_zero_iff.mp h)
    rw [Walk.length_append]
    omega
  have hsupport (x : V) (hx : x ∈ (p.append q).support) :
      x ∈ P.walk.support ∨ x ∈ R.support :=
    ((Walk.mem_support_append_iff p q).mp hx).imp (fun hx => hps hx) (hq x).mp
  refine ⟨⟨p.append q, hpath, P.start_mem, hy, fun h => by have := h.length_eq_zero; omega,
    ?_, fun h => by omega⟩, fun _ hx => hsupport _ hx, ?_⟩
  · intro x hx hxa hxy
    rcases (Walk.mem_support_append_iff p q).mp hx with hx | hx
    · have hxb : x ≠ b := by
        intro he
        subst x
        exact (Walk.endpoint_notMem_support_takeUntil P.isPath hz hbz) hx
      exact P.internal_off x (hps hx) hxa hxb
    · exact fun hxS => hD ((hRD x ((hq x).mp hx)).resolve_left hxy) (Or.inl hxS)
  · intro x hx
    rcases hsupport x hx with hx | hx
    · exact hPZ x hx
    · rcases hRD x hx with h | h
      · exact h.symm ▸ hyZ
      · exact fun hxZ => hD h (Or.inr hxZ)

/-- A connected exterior set meeting either cross path and attaching to
a new ladder vertex supplies an extension from one of the designated inner
feet to that vertex while avoiding the other path. -/
theorem exists_adjacent_cross_extension {a b c d y : V} {Z D : Set V}
    (P : OffLadderPath S a b) (Q : OffLadderPath S c d)
    (hPQ : Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support})
    (hPZ : ∀ x ∈ P.walk.support, x ∉ Z) (hQZ : ∀ x ∈ Q.walk.support, x ∉ Z)
    (hy : y ∈ S.carrier.verts) (hyZ : y ∉ Z)
    (hD : D ⊆ (S.carrier.verts ∪ Z)ᶜ) (hconn : (G.induce D).Connected)
    (hattach : ∃ x ∈ D, G.Adj y x)
    (hcontact : ∃ z ∈ D, z ∈ P.walk.support ∨ z ∈ Q.walk.support)
    (hyoff : y ∉ P.walk.support ∧ y ∉ Q.walk.support) :
    (∃ L : OffLadderPath S a y, Disjoint {x | x ∈ L.walk.support} {x | x ∈ Q.walk.support} ∧
      ∀ x ∈ L.walk.support, x ∉ Z) ∨
    (∃ L : OffLadderPath S c y, Disjoint {x | x ∈ L.walk.support} {x | x ∈ P.walk.support} ∧
      ∀ x ∈ L.walk.support, x ∉ Z) := by
  classical
  obtain ⟨u, hu, hyu⟩ := hattach
  obtain ⟨v, hv, hvPQ⟩ := hcontact
  obtain ⟨w⟩ := hconn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  let E : G.induce D →g G := (Embedding.induce D).toHom
  let T : G.Walk u v := w.toPath.val.map E
  have hT (x : V) (hx : x ∈ T.support) : x ∈ D := by
    change x ∈ (w.toPath.val.map E).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact z.property
  let p := T.cons hyu
  have hp : p.IsPath := (w.toPath.property.map Subtype.val_injective).cons
    (fun h => hD (hT y h) (Or.inl hy))
  have hpD (x : V) (hx : x ∈ p.support) : x = y ∨ x ∈ D :=
    (List.mem_cons.mp hx).imp id (hT x)
  let targets := P.walk.support.toFinset ∪ Q.walk.support.toFinset
  have hvt : v ∈ targets := by simpa [targets] using hvPQ
  have ht : (targets.filter fun x => x ∈ p.support).Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨hvt, p.end_mem_support⟩⟩
  obtain ⟨z, hzt, hz, hfirst⟩ := p.exists_mem_support_forall_mem_support_imp_eq targets ht
  let R := p.takeUntil z hz
  have hR := hp.takeUntil hz
  have hRD (x : V) (hx : x ∈ R.support) : x = y ∨ x ∈ D :=
    hpD x (p.support_takeUntil_subset_support hz hx)
  have hzPQ : z ∈ P.walk.support ∨ z ∈ Q.walk.support := by simpa [targets] using hzt
  have hzD : z ∈ D := (hpD z hz).resolve_left fun he =>
    hzPQ.elim (fun h => hyoff.1 (he ▸ h)) (fun h => hyoff.2 (he ▸ h))
  have hPMeet (x : V) (hx : x ∈ R.support) (h : x ∈ P.walk.support) : x = z :=
    hfirst x (by simp [targets, h]) hx
  have hQMeet (x : V) (hx : x ∈ R.support) (h : x ∈ Q.walk.support) : x = z :=
    hfirst x (by simp [targets, h]) hx
  rcases hzPQ with hzP | hzQ
  · obtain ⟨L, hL, hLZ⟩ := extend_cross_path P hPZ hy hyZ hD hzD hzP R hR hRD hPMeet
    refine Or.inl ⟨L, Set.disjoint_left.mpr (fun x hx hx' => ?_), hLZ⟩
    exact (hL hx).elim (fun h => Set.disjoint_left.mp hPQ h hx')
      (fun h => Set.disjoint_left.mp hPQ hzP (hQMeet x h hx' ▸ hx'))
  · obtain ⟨L, hL, hLZ⟩ := extend_cross_path Q hQZ hy hyZ hD hzD hzQ R hR hRD hQMeet
    refine Or.inr ⟨L, Set.disjoint_left.mpr (fun x hx hx' => ?_), hLZ⟩
    exact (hL hx).elim (fun h => Set.disjoint_left.mp hPQ hx' h)
      (fun h => Set.disjoint_left.mp hPQ (hPMeet x h hx' ▸ hx') hzQ)

end Paper2.ExtNT2016
