module

public import Paper2.HighTangle.ReceiverForest

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V I : Type} {G : SimpleGraph V} {H : SimpleGraph I}

private theorem connected_without_pendant {B : Set V} (hB : (G.induce B).Connected)
    {z c : V} (hc : c ∈ B \ {z})
    (leaf : ∀ v ∈ B, G.Adj z v → v = c) : (G.induce (B \ {z})).Connected := by
  classical
  let J := G.induce (B \ {z})
  let f (v : B) : ↥(B \ {z}) := if h : v.val = z then ⟨c, hc⟩ else ⟨v.val, v.2, h⟩
  have hcn : c ≠ z := hc.2
  have step {u v : B} (e : (G.induce B).Adj u v) : J.Reachable (f u) (f v) := by
    change G.Adj u.val v.val at e
    by_cases hu : u.val = z
    · have hvc := leaf v.val v.2 (hu ▸ e)
      have he : f u = f v := Subtype.ext (by simp [f, hu, hvc, hcn])
      exact he ▸ Reachable.refl _
    · by_cases hv : v.val = z
      · have huc := leaf u.val u.2 (hv ▸ e.symm)
        have he : f u = f v := Subtype.ext (by simp [f, hv, huc, hcn])
        exact he ▸ Reachable.refl _
      · apply Adj.reachable
        change G.Adj (f u).val (f v).val
        simpa [f, hu, hv] using e
  have move {u v : B} (P : (G.induce B).Walk u v) : J.Reachable (f u) (f v) := by
    induction P with
    | nil => exact Reachable.refl _
    | cons e _ ih => exact (step e).trans ih
  refine (connected_iff_exists_forall_reachable J).2 ⟨⟨c, hc⟩, ?_⟩
  intro v
  obtain ⟨P⟩ := hB.preconnected ⟨c, hc.1⟩ ⟨v.val, v.2.1⟩
  have H₁ : f ⟨c, hc.1⟩ = ⟨c, hc⟩ := Subtype.ext (by simp [f, show c ≠ z from hc.2])
  have H₂ : f ⟨v.val, v.2.1⟩ = v := Subtype.ext (by simp [f, show v.val ≠ z from v.2.2])
  exact H₁ ▸ H₂ ▸ move P

/-- Transfer a degree-two port mark from its branch set to the adjacent
branch set. Its second neighbour stays in the original bag and witnesses
the adjacency with the transferred mark. Every other vertex keeps its bag. -/
theorem move_receiver_port (M : MinorModel H G) {i j : I} (hij : i ≠ j)
    {x z y : V} (hx : x ∈ M.bag i) (hz : z ∈ M.bag j) (hy : y ∈ M.bag j)
    (ex : G.Adj z x) (ey : G.Adj z y) (port : ∀ v, G.Adj z v → v = x ∨ v = y) :
    ∃ N : MinorModel H G, N.bag i = insert z (M.bag i) ∧ N.bag j = M.bag j \ {z} ∧
      ∀ k ≠ i, k ≠ j → N.bag k = M.bag k := by
  classical
  let B (k : I) := if k = i then insert z (M.bag k) else if k = j then M.bag k \ {z} else M.bag k
  have hi : B i = insert z (M.bag i) := by simp [B]
  have hj : B j = M.bag j \ {z} := by simp [B, hij.symm]
  have elsewhere {k : I} (hki : k ≠ i) (hkj : k ≠ j) : B k = M.bag k := by simp [B, hki, hkj]
  have old (k : I) {v : V} (hv : v ≠ z) : v ∈ B k ↔ v ∈ M.bag k := by
    by_cases hki : k = i
    · subst k
      simp [hi, hv]
    · by_cases hkj : k = j
      · subst k
        simp [hj, hv]
      · rw [elsewhere hki hkj]
  have new (k : I) : z ∈ B k ↔ k = i := by
    by_cases hki : k = i
    · subst k
      simp [hi]
    · by_cases hkj : k = j
      · subst k
        simp [hj, hij.symm]
      · rw [elsewhere hki hkj]
        exact ⟨fun h => (Set.disjoint_left.1 (M.disjoint hkj) h hz).elim, fun h => (hki h).elim⟩
  refine ⟨⟨B, ?_, ?_, ?_⟩, hi, hj, fun _ => elsewhere⟩
  · intro k
    by_cases hki : k = i
    · subst k
      rw [hi, ← singleton_union]
      have hsingle : (G.induce {z}).Connected := by
        rw [connected_iff]
        exact ⟨Preconnected.of_subsingleton, ⟨⟨z, rfl⟩⟩⟩
      exact G.connected_induce_union hsingle.preconnected (M.connected i).preconnected rfl hx ex
    · by_cases hkj : k = j
      · subst k
        rw [hj]
        exact connected_without_pendant (M.connected j) ⟨hy, ey.ne.symm⟩ fun v hv e =>
          (port v e).resolve_left (fun h => Set.disjoint_left.1 (M.disjoint hij) hx (h ▸ hv))
      · rw [elsewhere hki hkj]
        exact M.connected k
  · intro u v huv
    refine Set.disjoint_left.2 fun w hu hv => ?_
    by_cases hw : w = z
    · exact huv (((new u).1 (hw ▸ hu)).trans ((new v).1 (hw ▸ hv)).symm)
    · exact Set.disjoint_left.1 (M.disjoint huv) ((old u hw).1 hu) ((old v hw).1 hv)
  · intro u v e
    obtain ⟨a, ha, b, hb, hab⟩ := M.contact e
    have contact {u v : I} {b : V} (hu : z ∈ M.bag u) (hv : b ∈ M.bag v)
        (eb : G.Adj z b) (huv : u ≠ v) : ∃ a ∈ B u, ∃ b ∈ B v, G.Adj a b := by
      have eu : u = j := by
        by_contra h
        exact Set.disjoint_left.1 (M.disjoint h) hu hz
      subst u
      have ebx : b = x := (port b eb).resolve_right (fun h =>
        Set.disjoint_left.1 (M.disjoint huv) hy (h ▸ hv))
      have ev : v = i := by
        by_contra h
        exact Set.disjoint_left.1 (M.disjoint h) (ebx ▸ hv) hx
      subst v
      exact ⟨y, (old j ey.ne.symm).2 hy, z, (new i).2 rfl, ey.symm⟩
    by_cases az : a = z
    · subst a
      exact contact ha hb hab e.ne
    · by_cases bz : b = z
      · subst b
        obtain ⟨b, hb, a, ha, e'⟩ := contact hb ha hab.symm e.ne.symm
        exact ⟨a, ha, b, hb, e'.symm⟩
      · exact ⟨a, (old u az).2 ha, b, (old v bz).2 hb, hab⟩

end Paper2.HighTangle
