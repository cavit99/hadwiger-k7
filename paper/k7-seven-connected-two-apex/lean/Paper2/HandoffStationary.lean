module

public import Paper2.Elementary
public import Paper2.HandoffLifting

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {s t : ℕ}

/-- An unordered pair of stationary vertices, indexed in increasing order. -/
abbrev StationaryPair (s : ℕ) := {p : Fin s × Fin s // p.1 < p.2}

/-- Disjoint connected sets complete the adjacencies of stationary vertices.
The existing moving branch sets keep their vertex sets throughout. -/
structure StationaryCompletion (G : SimpleGraph V) (s : ℕ)
    (C : MinorModel (clique t) G) where
  root : Fin s ↪ V
  support : StationaryPair s → Set V
  connected : ∀ p, (G.induce (support p)).Connected
  disjoint : Pairwise (fun p q => Disjoint (support p) (support q))
  avoids_roots : ∀ p (i : Fin s), root i ∉ support p
  avoids_core : ∀ p (i : Fin t), Disjoint (support p) (C.bag i)
  root_avoids_core : ∀ (i : Fin s) (j : Fin t), root i ∉ C.bag j
  left_contact : ∀ p : StationaryPair s, ∃ x ∈ support p, G.Adj (root p.1.1) x
  right_contact : ∀ p : StationaryPair s, ∃ x ∈ support p, G.Adj (root p.1.2) x
  sees_core : ∀ (i : Fin s) (j : Fin t), ∃ x ∈ C.bag j, G.Adj (root i) x

variable {C : MinorModel (clique t) G}

/-- Assign each reserved support to its smaller stationary endpoint. -/
def StationaryCompletion.stationaryBag (S : StationaryCompletion G s C) (i : Fin s) : Set V :=
  {S.root i} ∪ {x | ∃ p : StationaryPair s, p.1.1 = i ∧ x ∈ S.support p}

theorem StationaryCompletion.stationaryBag_connected (S : StationaryCompletion G s C)
    (i : Fin s) : (G.induce (S.stationaryBag i)).Connected := by
  apply (connected_iff_exists_forall_reachable (G := G.induce (S.stationaryBag i))).mpr
  refine ⟨⟨S.root i, Or.inl rfl⟩, ?_⟩
  rintro ⟨x, hx | ⟨p, hp, hx⟩⟩
  · have he : (⟨x, Or.inl hx⟩ : ↥(S.stationaryBag i)) = ⟨S.root i, Or.inl rfl⟩ :=
      Subtype.ext (Set.mem_singleton_iff.mp hx)
    exact he ▸ Reachable.rfl
  · obtain ⟨y, hy, hadj⟩ := S.left_contact p
    let map := G.induceHomOfLE
      (show S.support p ⊆ S.stationaryBag i from fun _ hz => Or.inr ⟨p, hp, hz⟩)
    have edge : (G.induce (S.stationaryBag i)).Adj
        ⟨S.root i, Or.inl rfl⟩ (map ⟨y, hy⟩) := hp ▸ hadj
    exact edge.reachable.trans (((S.connected p).preconnected ⟨y, hy⟩ ⟨x, hx⟩).map map.toHom)

theorem StationaryCompletion.stationaryBag_disjoint (S : StationaryCompletion G s C) :
    Pairwise (fun i j => Disjoint (S.stationaryBag i) (S.stationaryBag j)) := by
  intro i j hne
  refine Set.disjoint_left.mpr ?_
  rintro x (hi | ⟨p, hp, hi⟩) (hj | ⟨q, hq, hj⟩)
  · exact hne (S.root.injective (hi.symm.trans hj))
  · exact S.avoids_roots q i (hi ▸ hj)
  · exact S.avoids_roots p j (hj ▸ hi)
  · have hpq : p ≠ q := fun heq => hne (hp.symm.trans (heq ▸ hq))
    exact Set.disjoint_left.mp (S.disjoint hpq) hi hj

theorem StationaryCompletion.stationaryBag_disjoint_core (S : StationaryCompletion G s C)
    (i : Fin s) (j : Fin t) : Disjoint (S.stationaryBag i) (C.bag j) := by
  apply Set.disjoint_left.mpr
  rintro x (hi | ⟨p, _, hp⟩) hj
  · exact S.root_avoids_core i j (hi ▸ hj)
  · exact Set.disjoint_left.mp (S.avoids_core p j) hp hj

/-- Complete the clique on stationary vertices and the original branch sets. -/
def StationaryCompletion.modelSum (S : StationaryCompletion G s C) :
    MinorModel (⊤ : SimpleGraph (Fin s ⊕ Fin t)) G where
  bag := Sum.elim S.stationaryBag C.bag
  connected i := by
    rcases i with i | j
    · exact S.stationaryBag_connected i
    · exact C.connected j
  disjoint i j hne := by
    rcases i with i | i <;> rcases j with j | j
    · exact S.stationaryBag_disjoint (fun h => hne (congrArg Sum.inl h))
    · exact S.stationaryBag_disjoint_core i j
    · exact (S.stationaryBag_disjoint_core j i).symm
    · exact C.disjoint (fun h => hne (congrArg Sum.inr h))
  contact := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · have hne : i ≠ j := fun heq => h.ne (congrArg Sum.inl heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let p : StationaryPair s := ⟨(i, j), hlt⟩
        obtain ⟨x, hx, hAdj⟩ := S.right_contact p
        exact ⟨x, Or.inr ⟨p, rfl, hx⟩, S.root j, Or.inl rfl, hAdj.symm⟩
      · let p : StationaryPair s := ⟨(j, i), hgt⟩
        obtain ⟨x, hx, hAdj⟩ := S.right_contact p
        exact ⟨S.root i, Or.inl rfl, x, Or.inr ⟨p, rfl, hx⟩, hAdj⟩
    · obtain ⟨x, hx, hadj⟩ := S.sees_core i j
      exact ⟨S.root i, Or.inl rfl, x, hx, hadj⟩
    · obtain ⟨x, hx, hadj⟩ := S.sees_core j i
      exact ⟨x, hx, S.root j, Or.inl rfl, hadj.symm⟩
    · exact C.contact (show (clique t).Adj i j from fun heq => h.ne (congrArg Sum.inr heq))

/-- The completion operation is uniform in the numbers of stationary and
moving bags, in particular five plus two and four plus three. -/
def StationaryCompletion.model (S : StationaryCompletion G s C) : MinorModel (clique (s + t)) G := by
  let e : Fin (s + t) ≃ Fin s ⊕ Fin t := finSumFinEquiv.symm
  let map : clique (s + t) →g (⊤ : SimpleGraph (Fin s ⊕ Fin t)) :=
    ⟨e, fun hd => fun hEq => hd (e.injective hEq)⟩
  exact (MinorModel.ofHom map e.injective).comp S.modelSum

/-- Ten reserved supports and two mutually adjacent moving bags exclude five
stationary neighbours in a (K_7)-minor-free host. -/
theorem StationaryCompletion.fiveStationary {C : MinorModel (clique 2) G}
    (S : StationaryCompletion G 5 C) : HasK7Minor G :=
  ⟨S.model⟩

/-- A triangle of moving bags seeing four stationary vertices is forbidden
when the six stationary pair-supports are available. -/
theorem StationaryCompletion.fourStationary {C : MinorModel (clique 3) G}
    (S : StationaryCompletion G 4 C) : HasK7Minor G :=
  ⟨S.model⟩

/-- Five stationary vertices meeting each of twelve disjoint connected rail
slices force (K_7), provided the last two slices are adjacent. The first ten
slices pay for the ten pairs of stationary vertices. -/
theorem hasK7Minor_of_five_stationary_slices
    (root : Fin 5 ↪ V) (slice : Fin 12 → Set V)
    (hConnected : ∀ i, (G.induce (slice i)).Connected)
    (hDisjoint : Pairwise (fun i j => Disjoint (slice i) (slice j)))
    (hAvoid : ∀ i (j : Fin 5), root j ∉ slice i)
    (hSees : ∀ i (j : Fin 5), ∃ x ∈ slice i, G.Adj (root j) x)
    (hFinal : ∃ x ∈ slice 10, ∃ y ∈ slice 11, G.Adj x y) :
    HasK7Minor G := by
  classical
  let coreIndex (i : Fin 2) : Fin 12 := Fin.natAdd 10 i
  let core : MinorModel (clique 2) G := {
    bag := slice ∘ coreIndex
    connected := fun i => hConnected (coreIndex i)
    disjoint := fun i j h => hDisjoint (fun he => h (Fin.ext (by
      have hv := congrArg Fin.val he
      change 10 + i.val = 10 + j.val at hv
      omega)))
    contact := by
      intro i j hij
      have cases : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
      rcases cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hFinal
      · obtain ⟨x, hx, y, hy, h⟩ := hFinal
        exact ⟨y, hy, x, hx, h.symm⟩ }
  let pairs : StationaryPair 5 ≃ Fin 10 :=
    Fintype.equivOfCardEq (by decide)
  let reserve (p : StationaryPair 5) : Fin 12 := (pairs p).castAdd 2
  have reserve_injective : Function.Injective reserve :=
    fun _ _ he => pairs.injective (Fin.ext (congrArg (fun i : Fin 12 => i.val) he))
  have reserve_ne_core (p : StationaryPair 5) (i : Fin 2) :
      reserve p ≠ coreIndex i := by
    intro he
    have hv := congrArg Fin.val he
    change (pairs p).val = 10 + i.val at hv
    have ht := (pairs p).isLt
    omega
  exact StationaryCompletion.fiveStationary (C := core) {
    root := root
    support := slice ∘ reserve
    connected := fun p => hConnected (reserve p)
    disjoint := fun p q hn => hDisjoint (fun he => hn (reserve_injective he))
    avoids_roots := fun p i => hAvoid (reserve p) i
    avoids_core := fun p i => hDisjoint (reserve_ne_core p i)
    root_avoids_core := fun i j => hAvoid (coreIndex j) i
    left_contact := fun p => hSees (reserve p) p.1.1
    right_contact := fun p => hSees (reserve p) p.1.2
    sees_core := fun i j => hSees (coreIndex j) i }

/-- A nonempty pocket separated by at most two rail vertices and its
stationary neighbours has at least five stationary neighbours. -/
theorem five_stationary_neighbours_of_pocket [Finite V] (hG : IsSevenConnected G)
    {A B S E : Set V} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    (hnonadj : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (hsep : (A ∪ B)ᶜ ⊆ E ∪ S) (hE : E.ncard ≤ 2) : 5 ≤ S.ncard := by
  have hlow := hG.2 A B hA hB hAB hnonadj
  have hu := (Set.ncard_le_ncard hsep).trans (Set.ncard_union_le E S)
  omega

end Paper2
