module

public import Paper2.HighTangle.ReceiverObstructionChains
public import Paper2.HighTangle.ReceiverTemplateCylinder
import GraphMinor.GM14.AnnulusRural
import GraphMinor.GM09.Section4b

@[expose] public section

namespace Paper2.HighTangle

open Set GraphMinor GraphMinor.GM09

private theorem receiver_iff_clockwise_seq {V W : Type} {Ω : CyclicPerm V} {Ψ : CyclicPerm W}
    {X : Set V} {f : V → W} (inj : InjOn f X) (bar : ∀ x ∈ X, f x ∈ Ψ.bar ↔ x ∈ Ω.bar)
    (triple : ∀ x y z, x ∈ X → y ∈ X → z ∈ X →
      (Ψ.IsClockwise3 (f x) (f y) (f z) ↔ Ω.IsClockwise3 x y z))
    (L : List V) (on : ∀ x ∈ L, x ∈ X) :
    Ψ.IsClockwiseSeq (L.map f) ↔ Ω.IsClockwiseSeq L := by
  have nodup : (L.map f).Nodup ↔ L.Nodup :=
    ⟨List.Nodup.of_map f, fun h => h.map_on (fun x hx y hy e => inj (on x hx) (on y hy) e)⟩
  have barIff : (∀ z ∈ L.map f, z ∈ Ψ.bar) ↔ ∀ z ∈ L, z ∈ Ω.bar := by
    constructor
    · intro h x hx
      exact (bar x (on x hx)).1 (h _ (List.mem_map_of_mem hx))
    · rintro h _ hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      exact (bar x (on x hx)).2 (h x hx)
  have steps (oldBar : ∀ z ∈ L, z ∈ Ω.bar) (i : ℕ) (hi : i < L.length) :
      Ψ.FirstHitIn {z | z ∈ L.map f} (f L[i])
        (f (L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))) ↔
        Ω.FirstHitIn {z | z ∈ L} L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) := by
    let x := L[i]
    let y := L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
    have hx : x ∈ L := List.getElem_mem _
    have hy : y ∈ L := List.getElem_mem _
    have hxb := oldBar x hx
    have hyb := oldBar y hy
    have newBar := barIff.2 oldBar
    have hfx : f x ∈ L.map f := List.mem_map_of_mem hx
    have hfy : f y ∈ L.map f := List.mem_map_of_mem hy
    by_cases eq : x = y
    · change Ψ.FirstHitIn {z | z ∈ L.map f} (f x) (f y) ↔ Ω.FirstHitIn {z | z ∈ L} x y
      rw [← eq]
      constructor
      · intro h
        obtain ⟨z, hz⟩ := Ω.exists_firstHitIn (X := {v | v ∈ L}) hxb ⟨x, hxb, hx⟩
        by_cases he : z = x
        · exact he ▸ hz
        · exact ((Ψ.not_firstHitIn_self (newBar _ hfx) (newBar _ (List.mem_map_of_mem hz.mem_set))
            (List.mem_map_of_mem hz.mem_set) (inj.ne (on z hz.mem_set) (on x hx) he)) h).elim
      · intro h
        obtain ⟨z, hz⟩ := Ψ.exists_firstHitIn (X := {v | v ∈ L.map f}) (newBar _ hfx)
          ⟨f x, newBar _ hfx, hfx⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz.mem_set
        by_cases he : u = x
        · exact congrArg f he ▸ hz
        · exact ((Ω.not_firstHitIn_self hxb (oldBar u hu) hu he) h).elim
    · change Ψ.FirstHitIn {z | z ∈ L.map f} (f x) (f y) ↔ Ω.FirstHitIn {z | z ∈ L} x y
      refine (Ψ.firstHitIn_iff_disjoint_interval (W := {z | z ∈ L.map f}) (fun z hz => newBar z hz) hfx hfy
        (inj.ne (on x hx) (on y hy) eq)).trans
        (Iff.trans ?_ (Ω.firstHitIn_iff_disjoint_interval (W := {z | z ∈ L})
          (fun z hz => oldBar z hz) hx hy eq).symm)
      have between (z : V) (hz : z ∈ L) : f z ∈ Ψ.interval (f x) (f y) ↔ z ∈ Ω.interval x y := by
        change ((f z ∈ Ψ.bar ∧ ¬ (f z = f x ∨ f z = f y)) ∧ _) ↔
          (z ∈ Ω.bar ∧ ¬ (z = x ∨ z = y)) ∧ _
        exact and_congr (and_congr (bar z (on z hz)) (not_congr
          (or_congr (inj.eq_iff (on z hz) (on x hx)) (inj.eq_iff (on z hz) (on y hy)))))
          (triple x z y (on x hx) (on z hz) (on y hy))
      rw [disjoint_left, disjoint_left]
      constructor
      · exact fun h z hz hzL => h ((between z hzL).2 hz) (List.mem_map_of_mem hzL)
      · rintro h _ hz hzL
        obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hzL
        exact h ((between z hz').1 hz) hz'
  constructor
  · intro h
    have oldBar := barIff.1 h.2.1
    refine ⟨nodup.1 h.1, oldBar, fun i hi => (steps oldBar i hi).1 ?_⟩
    simpa only [List.getElem_map, List.length_map] using h.2.2 i
      (show i < (L.map f).length by simpa only [List.length_map] using hi)
  · intro h
    refine ⟨nodup.2 h.1, barIff.2 h.2.1, ?_⟩
    intro i hi
    rw [List.length_map] at hi
    simp only [List.getElem_map, List.length_map]
    exact (steps h.2.1 i hi).2 (h.2.2 i hi)

/-- An exact correspondence of registered cyclic triples preserves both
orientations of every list used by a witness. -/
theorem receiver_obstruction_order_of_triples {V W : Type} {Ω : CyclicPerm V} {Ψ : CyclicPerm W}
    {X : Set V} {f : V → W} (inj : InjOn f X) (bar : Ψ.bar = f '' (Ω.bar ∩ X))
    (triple : ∀ x y z, x ∈ X → y ∈ X → z ∈ X →
      (Ψ.IsClockwise3 (f x) (f y) (f z) ↔ Ω.IsClockwise3 x y z)) :
    ReceiverObstructionOrder Ω Ψ X f := by
  have onBar : ∀ x ∈ X, f x ∈ Ψ.bar ↔ x ∈ Ω.bar := by
    intro x hx
    rw [bar]
    constructor
    · rintro ⟨y, hy, eq⟩
      exact inj hy.2 hx eq ▸ hy.1
    · exact fun h => ⟨x, ⟨h, hx⟩, rfl⟩
  refine ⟨inj, bar, receiver_iff_clockwise_seq inj onBar triple, ?_⟩
  apply receiver_iff_clockwise_seq (Ω := Ω.reverse) (Ψ := Ψ.reverse) inj
    (show ∀ x ∈ X, f x ∈ Ψ.reverse.bar ↔ x ∈ Ω.reverse.bar from onBar)
  intro x y z hx hy hz
  exact GM14.isClockwise3_reverse_iff.trans ((triple x z y hx hz hy).trans GM14.isClockwise3_reverse_iff.symm)

/-- Give the retained toe labels their original cyclic order in the
matched graph, even though the vertex map is only injective on marks. -/
theorem receiver_obstruction_order_of_enumeration {V W : Type} {Ω : CyclicPerm V} {X : Set V}
    {f : V → W} (inj : InjOn f X) {n : ℕ} (t : Fin (n + 1) ↪ V)
    (toes : range t = Ω.bar ∩ X)
    (ordered : ∀ i j k, i < j → j < k → Ω.IsClockwise3 (t i) (t j) (t k)) :
    ∃ Ψ : CyclicPerm W, ReceiverObstructionOrder Ω Ψ X f ∧
      ∀ i j k, i < j → j < k → Ψ.IsClockwise3 (f (t i)) (f (t j)) (f (t k)) := by
  let b := f ∘ t
  let L := List.ofFn b
  have inX (i : Fin (n + 1)) : t i ∈ X := (toes ▸ mem_range_self i : t i ∈ Ω.bar ∩ X).2
  have bInj : Function.Injective b := fun i j h => t.injective (inj (inX i) (inX j) h)
  have hn : L.Nodup := List.nodup_ofFn_ofInjective bInj
  have nonempty : L ≠ [] := fun h => by simpa [L] using congrArg List.length h
  let Ψ := CyclicPerm.ofNodupList L hn nonempty
  have cycle : Ψ.IsClockwiseSeq L := by
    have h : (L ++ []).Nodup := by simpa only [List.append_nil] using hn
    simpa only [List.append_nil] using CyclicPerm.ofNodupList_isClockwiseSeq_prefix h nonempty
  have aligned (i j k : Fin (n + 1)) (hi : i < j) (hj : j < k) :
      Ψ.IsClockwise3 (b i) (b j) (b k) := by
    have hk : k.val < L.length := by simpa [L] using k.isLt
    have h := (Ψ.mem_interval_of_lt cycle hi hj hk).2
    simpa only [L, List.getElem_ofFn] using h
  have hbar : Ψ.bar = f '' (Ω.bar ∩ X) := by
    change {x | x ∈ List.ofFn b} = _
    rw [← toes, ← range_comp]
    ext x
    change x ∈ List.ofFn b ↔ _
    rw [List.mem_ofFn]
    rfl
  have triples (i j k : Fin (n + 1)) :
      Ψ.IsClockwise3 (b i) (b j) (b k) ↔ Ω.IsClockwise3 (t i) (t j) (t k) :=
    ⟨receiver_clockwise_transport_from_zero b t (fun i j hi hj => aligned 0 i j hi hj)
      (fun i j hi hj => ordered 0 i j hi hj) i j k,
    receiver_clockwise_transport_from_zero t b (fun i j hi hj => ordered 0 i j hi hj)
      (fun i j hi hj => aligned 0 i j hi hj) i j k⟩
  refine ⟨Ψ, receiver_obstruction_order_of_triples inj hbar ?_, aligned⟩
  intro x y z hx hy hz
  have back (u : V) (hu : u ∈ X) (h : f u ∈ Ψ.bar) : u ∈ Ω.bar := by
    obtain ⟨v, hv, eq⟩ := hbar ▸ h
    exact inj hv.2 hu eq ▸ hv.1
  constructor
  · intro h
    obtain ⟨_, _, _, bx, by', bz, _, _, _⟩ := Ψ.isClockwise3_iff.1 h
    obtain ⟨i, rfl⟩ : x ∈ range t := toes.symm ▸ ⟨back x hx bx, hx⟩
    obtain ⟨j, rfl⟩ : y ∈ range t := toes.symm ▸ ⟨back y hy by', hy⟩
    obtain ⟨k, rfl⟩ : z ∈ range t := toes.symm ▸ ⟨back z hz bz, hz⟩
    exact (triples i j k).1 h
  · intro h
    obtain ⟨_, _, _, bx, by', bz, _, _, _⟩ := Ω.isClockwise3_iff.1 h
    obtain ⟨i, rfl⟩ : x ∈ range t := toes.symm ▸ ⟨bx, hx⟩
    obtain ⟨j, rfl⟩ : y ∈ range t := toes.symm ▸ ⟨by', hy⟩
    obtain ⟨k, rfl⟩ : z ∈ range t := toes.symm ▸ ⟨bz, hz⟩
    exact (triples i j k).2 h

end Paper2.HighTangle
