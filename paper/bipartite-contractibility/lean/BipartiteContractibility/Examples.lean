import BipartiteContractibility.Flow

namespace BipartiteContractibility

open SimpleGraph

namespace Examples

variable {T V : Type*}

/-- The two-copy host. Each edge is represented by its three lifts
    other than the edge between the two original vertices. -/
def twoCopyHost (H : SimpleGraph T) : SimpleGraph (T × Bool) where
  Adj u v := H.Adj u.1 v.1 ∧ (u.2 = true ∨ v.2 = true)
  symm := fun {_ _} ⟨h, h'⟩ => ⟨H.symm h, h'.symm⟩
  loopless := fun _ h => H.loopless _ h.1

/-- The original vertices of the two-copy host are the prescribed roots. -/
def original : T ↪ T × Bool where
  toFun v := (v, false)
  inj' _ _ h := congrArg Prod.fst h

def duplicate (v : T) : T × Bool := (v, true)

def twoCopyWalk (H : SimpleGraph T) {i j : T} (h : H.Adj i j) :
    (twoCopyHost H).Walk (original i) (original j) := by
  have h₁ : (twoCopyHost H).Adj (original i) (duplicate j) := ⟨h, Or.inr rfl⟩
  have h₂ : (twoCopyHost H).Adj (duplicate j) (duplicate i) := ⟨H.symm h, Or.inl rfl⟩
  have h₃ : (twoCopyHost H).Adj (duplicate i) (original j) := ⟨h, Or.inl rfl⟩
  exact .cons h₁ (.cons h₂ (.cons h₃ .nil))

@[simp] theorem twoCopyWalk_support (H : SimpleGraph T) {i j : T} (h : H.Adj i j) :
    (twoCopyWalk H h).support = [original i, duplicate j, duplicate i, original j] := rfl

@[simp] theorem twoCopyWalk_length (H : SimpleGraph T) {i j : T} (h : H.Adj i j) :
    (twoCopyWalk H h).length = 3 := rfl

private theorem first_coordinate_of_mem_twoCopyWalk {H : SimpleGraph T} {i j : T}
    (h : H.Adj i j) {v : T × Bool} (hv : v ∈ (twoCopyWalk H h).support) :
    v.1 = i ∨ v.1 = j := by
  simp only [twoCopyWalk_support, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The canonical scheme in the two-copy host uses the three-edge walk for each demand. -/
def twoCopyScheme (H : SimpleGraph T) : Scheme H (twoCopyHost H) original where
  path := fun {_ _} h => twoCopyWalk H h
  isPath := by
    intro i j h
    have hij := H.ne_of_adj h
    rw [Walk.isPath_def, twoCopyWalk_support]
    simp [original, duplicate, hij, Ne.symm hij]
  root_ends := fun {_ _ _} h hx => first_coordinate_of_mem_twoCopyWalk h hx
  common_end v _ := ⟨v.1, fun _ _ h hv => first_coordinate_of_mem_twoCopyWalk h hv⟩

def twoCopyColouring (H : SimpleGraph T) : EndpointColouring H (twoCopyHost H) original where
  colour := Prod.fst
  proper := fun {_ _} h => H.ne_of_adj h.1
  root_colour := fun _ => rfl
  joins := fun {_ _} h => ⟨twoCopyWalk H h, fun _ hx => first_coordinate_of_mem_twoCopyWalk h hx⟩

private theorem singleton_radius (G : SimpleGraph V) (r : V) (n : ℕ) :
    IntrinsicRadiusLE G {r} r n := by
  intro v hv
  have : v = r := hv
  subst v
  exact ⟨.nil, Nat.zero_le n, fun _ hz => by simpa using hz⟩

private theorem eq_or_adj_of_short_walk {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : w.length ≤ 1) : u = v ∨ G.Adj u v := by
  by_cases h : w.length = 0
  · exact Or.inl (Walk.eq_of_length_eq_zero h)
  · have h₁ : w.length = 1 := by omega
    exact Or.inr (w.adj_of_length_eq_one h₁)

/-! The six-vertex radius example. The star centre is 0 and its leaves are 1 and 2. -/

def starTarget : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := fun {_ _} h => h.symm
  loopless := fun _ h => h.elim (fun p => p.2 p.1) (fun p => p.2 p.1)

abbrev starHost : SimpleGraph (Fin 3 × Bool) := twoCopyHost starTarget

def starScheme : Scheme starTarget starHost original := twoCopyScheme starTarget

theorem starHost_order : Fintype.card (Fin 3 × Bool) = 6 := by decide

theorem star_bipartition : Bipartition starTarget (fun i => !(i == 0)) := by
  intro i j h
  change (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) at h
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h]

theorem starScheme_length {u v : Fin 3} (h : starTarget.Adj u v) :
    (starScheme.path h).length = 3 := rfl

private theorem star_leaf_unique_neighbour {i : Fin 3} (hi : i ≠ 0) {z : Fin 3 × Bool}
    (h : starHost.Adj (original i) z) : z = duplicate 0 := by
  obtain ⟨hadj, hcopy⟩ := h
  have hfst : z.1 = 0 := (hadj.resolve_left (fun h' => hi h'.1)).1
  have hsnd : z.2 = true := hcopy.resolve_left Bool.false_ne_true
  exact Prod.ext hfst hsnd

/-- The explicit short scheme in the six-vertex host admits no radius-one model. -/
theorem star_no_radius_one :
    ¬ ∃ M : RootedModel starTarget starHost original,
      ∀ v, IntrinsicRadiusLE starHost (M.bag v) (original v) 1 := by
  rintro ⟨M, hM⟩
  have hcentre : duplicate (0 : Fin 3) ∉ M.bag 0 := by
    intro h
    obtain ⟨p, hp, _⟩ := hM 0 _ h
    rcases eq_or_adj_of_short_walk p hp with heq | hadj
    · exact Bool.false_ne_true (congrArg Prod.snd heq)
    · exact starTarget.loopless 0 hadj.1
  have hleaf : ∀ i : Fin 3, i ≠ 0 → duplicate (0 : Fin 3) ∈ M.bag i := by
    intro i hi
    by_contra h
    have hsingle : ∀ z ∈ M.bag i, z = original i := by
      intro z hz
      obtain ⟨p, hp, _⟩ := hM i z hz
      rcases eq_or_adj_of_short_walk p hp with heq | hadj
      · exact heq.symm
      · exact False.elim (h (star_leaf_unique_neighbour hi hadj ▸ hz))
    obtain ⟨x, hx, y, hy, hxy⟩ := M.adjacent (i := i) (j := 0) (Or.inr ⟨rfl, hi⟩)
    have hx' := hsingle x hx
    subst x
    exact hcentre (star_leaf_unique_neighbour hi hxy ▸ hy)
  exact Set.disjoint_left.mp (M.disjoint (show (1 : Fin 3) ≠ 2 by decide))
    (hleaf 1 (by decide)) (hleaf 2 (by decide))

def starRadiusTwoBags (i : Fin 3) : Set (Fin 3 × Bool) :=
  if i = 0 then {original 0, duplicate 1, duplicate 0} else {original i}

theorem star_bags_radius_two (i : Fin 3) :
    IntrinsicRadiusLE starHost (starRadiusTwoBags i) (original i) 2 := by
  by_cases hi : i = 0
  · subst i
    intro z hz
    simp only [starRadiusTwoBags, if_pos rfl, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨.nil, by decide, by simp [starRadiusTwoBags]⟩
    · have h : starHost.Adj (original 0) (duplicate 1) :=
        ⟨Or.inl ⟨rfl, by decide⟩, Or.inr rfl⟩
      exact ⟨h.toWalk, by simp, by simp [starRadiusTwoBags]⟩
    · have h₁ : starHost.Adj (original 0) (duplicate 1) :=
        ⟨Or.inl ⟨rfl, by decide⟩, Or.inr rfl⟩
      have h₂ : starHost.Adj (duplicate 1) (duplicate 0) :=
        ⟨Or.inr ⟨rfl, by decide⟩, Or.inl rfl⟩
      exact ⟨.cons h₁ (.cons h₂ .nil), by simp, by simp [starRadiusTwoBags]⟩
  · simpa [starRadiusTwoBags, hi] using singleton_radius starHost (original i) 2

def starRadiusTwoModel : RootedModel starTarget starHost original where
  bag := starRadiusTwoBags
  root_mem i := by
    by_cases h : i = 0
    · subst i
      simp [starRadiusTwoBags]
    · simp [starRadiusTwoBags, h]
  nonempty i := ⟨original i, by
    by_cases h : i = 0
    · subst i
      simp [starRadiusTwoBags]
    · simp [starRadiusTwoBags, h]⟩
  connected i := (star_bags_radius_two i).connected
  disjoint := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hij (hi.trans hj.symm)
    · subst i
      have heq : z = original j := by simpa [starRadiusTwoBags, hj] using hz'
      subst z
      simp [starRadiusTwoBags, original, duplicate, hj] at hz
    · subst j
      have heq : z = original i := by simpa [starRadiusTwoBags, hi] using hz
      subst z
      simp [starRadiusTwoBags, original, duplicate, hi] at hz'
    · have heq : z = original i := by simpa [starRadiusTwoBags, hi] using hz
      have heq' : z = original j := by simpa [starRadiusTwoBags, hj] using hz'
      exact hij (original.injective (heq.symm.trans heq'))
  adjacent := by
    intro i j h
    change (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) at h
    rcases h with ⟨rfl, hj⟩ | ⟨rfl, hi⟩
    · exact ⟨duplicate 0, by simp [starRadiusTwoBags], original j,
        by simp [starRadiusTwoBags, hj], ⟨Or.inl ⟨rfl, hj⟩, Or.inl rfl⟩⟩
    · exact ⟨original i, by simp [starRadiusTwoBags, hi], duplicate 0,
        by simp [starRadiusTwoBags], ⟨Or.inr ⟨rfl, hi⟩, Or.inr rfl⟩⟩

theorem star_radius_two_attained :
    ∃ M : RootedModel starTarget starHost original,
      ∀ v, IntrinsicRadiusLE starHost (M.bag v) (original v) 2 :=
  ⟨starRadiusTwoModel, star_bags_radius_two⟩

/-! The eight-vertex prefix counterexample. The first coordinate fixes the shore,
    and the second identifies the vertex within its shore. -/

abbrev SquareVertex := Bool × Bool

def squareTarget : SimpleGraph SquareVertex where
  Adj u v := u.1 ≠ v.1
  symm := fun {_ _} h => Ne.symm h
  loopless := fun _ h => h rfl

def left (i : Bool) : SquareVertex := (false, i)
def right (j : Bool) : SquareVertex := (true, j)

abbrev squareHost : SimpleGraph (SquareVertex × Bool) := twoCopyHost squareTarget

def squareScheme : Scheme squareTarget squareHost original := twoCopyScheme squareTarget

theorem squareHost_order : Fintype.card (SquareVertex × Bool) = 8 := by decide

theorem square_bipartition : Bipartition squareTarget Prod.fst := fun {_ _} h => h

theorem square_two_neighbours : TwoNeighbours squareTarget := by
  intro v
  refine ⟨(!v.1, false), (!v.1, true), fun h => Bool.false_ne_true (congrArg Prod.snd h), ?_, ?_⟩ <;>
    change v.1 ≠ !v.1 <;> cases v.1 <;> decide

def squareEndpointColouring : EndpointColouring squareTarget squareHost original :=
  twoCopyColouring squareTarget

def squareFlow : IndependentFlow squareTarget squareHost original :=
  squareScheme.toIndependentFlow

def squarePath (i j : Bool) : List (SquareVertex × Bool) :=
  [original (left i), duplicate (right j), duplicate (left i), original (right j)]

theorem squarePath_is_scheme_support (i j : Bool) :
    (squareScheme.path (i := left i) (j := right j) Bool.false_ne_true).support =
      squarePath i j := rfl

theorem squarePath_is_flow_support (i j : Bool) :
    (squareFlow.path (i := left i) (j := right j) Bool.false_ne_true).support =
      squarePath i j := rfl

theorem square_paths_independent (i j k l : Bool) (hi : i ≠ k) (hj : j ≠ l) :
    List.Disjoint (squarePath i j) (squarePath k l) := by
  intro z hz hz'
  have hc := first_coordinate_of_mem_twoCopyWalk
    (H := squareTarget) (i := left i) (j := right j) Bool.false_ne_true hz
  have hc' := first_coordinate_of_mem_twoCopyWalk
    (H := squareTarget) (i := left k) (j := right l) Bool.false_ne_true hz'
  rcases hc with hc | hc <;> rcases hc' with hc' | hc'
  · exact hi (congrArg Prod.snd (hc.symm.trans hc'))
  · exact Bool.false_ne_true (congrArg Prod.fst (hc.symm.trans hc'))
  · exact Bool.false_ne_true (congrArg Prod.fst (hc.symm.trans hc')).symm
  · exact hj (congrArg Prod.snd (hc.symm.trans hc'))

/-- In the two-left-vertex example, the foreign left star consists of the two
    paths with the other left endpoint. -/
def foreignLeftStar (i : Bool) (z : SquareVertex × Bool) : Bool :=
  (squarePath (!i) false).contains z || (squarePath (!i) true).contains z

theorem foreignLeftStar_iff (i : Bool) (z : SquareVertex × Bool) :
    foreignLeftStar i z = true ↔ ∃ k : Bool, k ≠ i ∧ ∃ j : Bool, z ∈ squarePath k j := by
  cases i <;> simp [foreignLeftStar, Bool.exists_bool]

/-- The Biswal–Lee–Rao prefix stops strictly before the first vertex of a
    foreign left star. -/
def blrPrefix (i j : Bool) : List (SquareVertex × Bool) :=
  (squarePath i j).takeWhile (fun z => !(foreignLeftStar i z))

def blrLeft (i : Bool) : Set (SquareVertex × Bool) :=
  {z | ∃ j : Bool, z ∈ blrPrefix i j}

def blrRight (j : Bool) : Set (SquareVertex × Bool) :=
  {z | (∃ i : Bool, z ∈ squarePath i j) ∧ ∀ i : Bool, z ∉ blrLeft i}

theorem blr_prefix_singleton (i j : Bool) : blrPrefix i j = [original (left i)] := by
  cases i <;> cases j <;> decide

theorem blr_left_singleton (i : Bool) : blrLeft i = {original (left i)} := by
  ext z
  simp [blrLeft, blr_prefix_singleton]

theorem blr_right_formula (j : Bool) :
    blrRight j =
      {original (right j), duplicate (right j), duplicate (left false), duplicate (left true)} := by
  ext z
  change ((∃ i : Bool, z ∈ squarePath i j) ∧ ∀ i : Bool, z ∉ blrLeft i) ↔ _
  rcases z with ⟨⟨s, i⟩, c⟩
  cases s <;> cases i <;> cases c <;>
    simp [Bool.exists_bool, Bool.forall_bool, blr_left_singleton, squarePath, original, duplicate,
      left, right]

/-- Counterexample to BLR Lemma 3.6 in the intended independent-disjointness setting. -/
theorem blr_lemma_3_6_counterexample :
    ¬ ∀ (i j k : Bool), j ≠ k →
      ∀ z, z ∈ (squareFlow.path (i := left i) (j := right j) Bool.false_ne_true).support →
        z ∈ (squareFlow.path (i := left i) (j := right k) Bool.false_ne_true).support →
        z ∈ blrLeft i := by
  simp only [squarePath_is_flow_support]
  intro h
  have hm := h false false true Bool.false_ne_true (duplicate (left false))
    (by simp [squarePath]) (by simp [squarePath])
  simp [blr_left_singleton, duplicate, original] at hm

theorem blr_right_overlap :
    blrRight false ∩ blrRight true = {duplicate (left false), duplicate (left true)} := by
  ext z
  rcases z with ⟨⟨s, i⟩, c⟩
  cases s <;> cases i <;> cases c <;>
    simp [blr_right_formula, original, duplicate, left, right]

private def replacementCopy (v : SquareVertex) : SquareVertex × Bool :=
  if v.1 then duplicate (left (!v.2)) else duplicate (right v.2)

private theorem replacementCopy_second (v : SquareVertex) :
    (replacementCopy v).2 = true := by
  unfold replacementCopy
  split <;> rfl

private theorem replacementCopy_first (v : SquareVertex) :
    (replacementCopy v).1.1 = !v.1 := by
  rcases v with ⟨s, i⟩
  cases s <;> rfl

private theorem replacementCopy_injective : Function.Injective replacementCopy := by
  rintro ⟨s, i⟩ ⟨t, j⟩ h
  cases s <;> cases t <;> cases i <;> cases j <;>
    first | rfl | simp [replacementCopy, duplicate, left, right] at h

def squareReplacementBags (v : SquareVertex) : Set (SquareVertex × Bool) :=
  {original v, replacementCopy v}

private theorem square_bag_radius_one (v : SquareVertex) :
    IntrinsicRadiusLE squareHost (squareReplacementBags v) (original v) 1 := by
  have h : squareHost.Adj (original v) (replacementCopy v) := by
    refine ⟨?_, Or.inr (replacementCopy_second v)⟩
    change v.1 ≠ (replacementCopy v).1.1
    rw [replacementCopy_first]
    cases v.1 <;> decide
  intro z hz
  simp only [squareReplacementBags, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact ⟨.nil, by simp, by simp [squareReplacementBags]⟩
  · exact ⟨h.toWalk, by simp, by simp [squareReplacementBags]⟩

/-- The four displayed replacement bags from the manuscript form a rooted model. -/
def squareReplacementModel : RootedModel squareTarget squareHost original where
  bag := squareReplacementBags
  root_mem v := by simp [squareReplacementBags]
  nonempty v := ⟨original v, by simp [squareReplacementBags]⟩
  connected v := (square_bag_radius_one v).connected
  disjoint := by
    intro u v huv
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    simp only [squareReplacementBags, Set.mem_insert_iff, Set.mem_singleton_iff] at hz hz'
    rcases hz with h | h <;> rcases hz' with h' | h'
    · exact huv (original.injective (h.symm.trans h'))
    · exact Bool.false_ne_true ((congrArg Prod.snd (h.symm.trans h')).trans
        (replacementCopy_second v))
    · exact Bool.false_ne_true ((congrArg Prod.snd (h'.symm.trans h)).trans
        (replacementCopy_second u))
    · exact huv (replacementCopy_injective (h.symm.trans h'))
  adjacent := by
    intro u v h
    refine ⟨replacementCopy u, by simp [squareReplacementBags],
      replacementCopy v, by simp [squareReplacementBags], ?_, Or.inl (replacementCopy_second u)⟩
    change (replacementCopy u).1.1 ≠ (replacementCopy v).1.1
    change u.1 ≠ v.1 at h
    simpa only [replacementCopy_first, ne_eq, Bool.not_inj_iff] using h

theorem square_replacement_rooted_minor :
    Nonempty (RootedModel squareTarget squareHost original) := ⟨squareReplacementModel⟩

end Examples

end BipartiteContractibility
