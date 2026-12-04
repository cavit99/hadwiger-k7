module

public import Paper2.Surfaces.GraphArguments

/-! The cycle systems and graph operations of Hegde–Thomas, §§1–2. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

abbrev Disks (G : SimpleGraph V) := Set G.Subgraph

def IsCircuit (C : G.Subgraph) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.toSubgraph = C

def IsSegment (C : G.Subgraph) : Prop :=
  let qualifies := fun P : G.Subgraph =>
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ u ≠ v ∧ p.toSubgraph = P ∧
      ∀ w ∈ P.verts, w ≠ u → w ≠ v → degree G w = 2
  qualifies C ∧ ∀ P, C ≤ P → qualifies P → P = C

def IsDiskSystem (D : Disks G) : Prop :=
  (∀ C ∈ D, IsCircuit C) ∧
  (∀ e ∈ G.edgeSet, {C ∈ D | e ∈ C.edgeSet}.ncard = 2) ∧
  (∀ v, ∃ n : ℕ, ∃ q : Fin n ≃ G.neighborSet v,
    ∀ i : Fin n,
      let next : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      ∃! C, C ∈ D ∧ C.Adj v (q i).val ∧ C.Adj v (q next).val) ∧
  D.Pairwise (fun C C' => ((C ⊓ C').verts).Subsingleton ∨ IsSegment (C ⊓ C'))

def Confluent (D : Disks G) (u v : V) : Prop :=
  ∃ C ∈ D, u ∈ C.verts ∧ v ∈ C.verts

def CyclicFour (C : G.Subgraph) (a b c d : V) : Prop :=
  ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph = C ∧
    ∃ i j k : Fin p.length, 0 < i.val ∧ i < j ∧ j < k ∧
      p.getVert i.val = b ∧ p.getVert j.val = c ∧ p.getVert k.val = d

theorem CyclicFour.four_le_ncard [Finite V] {C : G.Subgraph} {a b c d : V}
    (h : CyclicFour C a b c d) : 4 ≤ C.verts.ncard := by
  obtain ⟨p, hp, rfl, i, j, k, hi, hij, hjk, _, _, _⟩ := h
  let indices : Fin 4 → ℕ := ![0, i.val, j.val, k.val]
  have hindices : StrictMono indices := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [indices] <;> omega
  have hbound (x : Fin 4) : indices x ≤ p.length - 1 := by
    have := k.isLt
    fin_cases x <;> simp_all [indices] <;> omega
  let f (x : Fin 4) : p.toSubgraph.verts :=
    ⟨p.getVert (indices x), (Walk.mem_verts_toSubgraph _).mpr
      (p.getVert_mem_support _)⟩
  have hf : Function.Injective f := fun x y he =>
    hindices.injective (hp.getVert_injOn' (hbound x) (hbound y) (congrArg Subtype.val he))
  change 4 ≤ Nat.card p.toSubgraph.verts
  rw [← Nat.card_fin 4]
  exact Nat.card_le_card_of_injective f hf

def addEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromRel (fun x y => x = u ∧ y = v)

/-- The first split vertex is `some v` and the second is `none`. -/
structure Split (G : SimpleGraph V) (v : V) where
  first : Set V
  subset : first ⊆ G.neighborSet v
  first_size : 2 ≤ first.ncard
  second_size : 2 ≤ (G.neighborSet v \ first).ncard

namespace Split

variable {v : V} (S : Split G v)

noncomputable def endpoint (x y : V) : Option V := by
  classical
  exact if x = v ∧ y ∉ S.first then none else some x

theorem endpoint_of_ne {x y : V} (h : x ≠ v) : S.endpoint x y = some x := by
  simp [endpoint,h]

theorem endpoint_of_first {y : V} (h : y ∈ S.first) : S.endpoint v y = some v := by
  simp [endpoint,h]

private theorem endpoint_getD (x y : V) : (S.endpoint x y).getD v = x := by
  classical
  by_cases h : x = v ∧ y ∉ S.first
  · simp [endpoint, h]
  · simp [endpoint, h]

def graph : SimpleGraph (Option V) :=
  addEdge ⊥ (some v) none ⊔ SimpleGraph.fromRel (fun x y =>
    ∃ a b, G.Adj a b ∧ x = S.endpoint a b ∧ y = S.endpoint b a)

theorem adj_endpoint {x y : V} (h : G.Adj x y) :
    S.graph.Adj (S.endpoint x y) (S.endpoint y x) := by
  refine Or.inr ⟨fun he => h.ne ?_, Or.inl ⟨x, y, h, rfl, rfl⟩⟩
  simpa only [endpoint_getD] using congrArg (fun a : Option V => a.getD v) he

theorem first_edge {x : V} (hx : x ∈ S.first) :
    S.graph.Adj (some v) (some x) := by
  have h : G.Adj v x := S.subset hx
  simpa [endpoint, hx, h.ne.symm] using S.adj_endpoint h

theorem second_edge {x : V} (hx : x ∈ G.neighborSet v) (hn : x ∉ S.first) :
    S.graph.Adj none (some x) := by
  have h : G.Adj v x := hx
  simpa [endpoint, hn, h.ne.symm] using S.adj_endpoint h

theorem first_edge_iff {x : V} :
    S.graph.Adj (some v) (some x) ↔ x ∈ S.first := by
  refine ⟨?_, S.first_edge⟩
  have recover (a b : V) (x : V) (h : some x = S.endpoint a b) : x = a := by
    simpa only [endpoint_getD, Option.getD_some] using congrArg (fun y : Option V => y.getD v) h
  rintro (h | ⟨_, (⟨a,b,_,ha,hb⟩ | ⟨a,b,_,ha,hb⟩)⟩)
  · rcases h with h | ⟨_, ⟨_, h⟩ | ⟨_,h⟩⟩ <;> cases h
  · rw [← recover a b v ha, ← recover b a x hb] at ha
    by_contra hx
    simp [endpoint, hx] at ha
  · rw [← recover b a v hb, ← recover a b x ha] at hb
    by_contra hx
    simp [endpoint, hx] at hb

def Crosses (C : G.Subgraph) : Prop :=
  ∃ a ∈ S.first, ∃ b ∉ S.first, C.Adj v a ∧ C.Adj v b

/-- The original edges keep their assigned endpoints. A disk uses the new
edge precisely when its two incident edges have different assignments. -/
noncomputable def lift (C : G.Subgraph) : S.graph.Subgraph := by
  classical
  exact
    { verts := (fun x : V × V => S.endpoint x.1 x.2) ''
        {x | C.Adj x.1 x.2}
      Adj := fun x y => (∃ a b, C.Adj a b ∧ x = S.endpoint a b ∧
        y = S.endpoint b a) ∨ (S.Crosses C ∧ (addEdge ⊥ (some v) none).Adj x y)
      adj_sub := by
        rintro x y (⟨a,b,hab,hx,hy⟩ | ⟨_, h⟩)
        · refine Or.inr ⟨?_, Or.inl ⟨a,b,C.adj_sub hab,hx,hy⟩⟩
          intro h
          apply (C.adj_sub hab).ne
          simpa [hx, hy, endpoint_getD] using congrArg (fun x : Option V => x.getD v) h
        · exact Or.inl h
      edge_vert := by
        rintro x y (⟨a,b,hab,rfl,_⟩ | ⟨⟨a, ha, b, hb, hva, hvb⟩, h⟩)
        · exact ⟨(a,b), hab, rfl⟩
        · rcases h with h | h
          · exact False.elim h
          · rcases h.2 with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact ⟨(v,a), hva, by simp [endpoint, ha]⟩
            · exact ⟨(v,b), hvb, by simp [endpoint, hb]⟩
      symm := ⟨by
        rintro x y (⟨a,b,hab,hx,hy⟩ | ⟨hc,h⟩)
        · exact Or.inl ⟨b,a,C.symm.symm _ _ hab,hy,hx⟩
        · exact Or.inr ⟨hc,h.symm⟩⟩ }

def disks (D : Disks G) : Disks S.graph := S.lift '' D

def Conforming (D : Disks G) : Prop :=
  ∃ C ∈ D, ∃ C' ∈ D, C ≠ C' ∧ S.Crosses C ∧ S.Crosses C' ∧
    (∀ P ∈ D, S.Crosses P → P = C ∨ P = C') ∧
    C.verts ∩ C'.verts = {v}

def Along (D : Disks G) (C : G.Subgraph) : Prop :=
  S.Conforming D ∧ C ∈ D ∧ S.Crosses C

/-- The two disks crossed by a conforming split meet only at the split
vertex. -/
theorem Conforming.crossing_intersection {D : Disks G} {S : Split G v}
    (hS : S.Conforming D) {C P : G.Subgraph} (hC : C ∈ D) (hP : P ∈ D)
    (hx : S.Crosses C) (hy : S.Crosses P) (hne : C ≠ P) :
    C.verts ∩ P.verts = {v} := by
  obtain ⟨A, _, B, _, _, _, _, only, he⟩ := hS
  rcases only C hC hx with rfl | rfl <;> rcases only P hP hy with rfl | rfl
  · exact (hne rfl).elim
  · exact he
  · rw [inter_comm]
    exact he
  · exact (hne rfl).elim

/-- At a cut disk, a neighbouring disk across an incident edge of the
split vertex forces its two incident edges to stay on the same side. -/
theorem Along.same_side_across_edge {D : Disks G} {S : Split G v} {C P : G.Subgraph}
    (hC : S.Along D C) (hP : P ∈ D) (hne : C ≠ P) {x y : V}
    (hCx : C.Adj v x) (hPx : P.Adj v x) (hPy : P.Adj v y) :
    x ∈ S.first ↔ y ∈ S.first := by
  have hnot : ¬ S.Crosses P := by
    intro hp
    have he := hC.1.crossing_intersection hC.2.1 hP hC.2.2 hp hne
    have hx : x ∈ C.verts ∩ P.verts :=
      ⟨C.edge_vert (C.symm.symm _ _ hCx), P.edge_vert (P.symm.symm _ _ hPx)⟩
    rw [he] at hx
    exact (C.adj_sub hCx).ne.symm hx
  exact ⟨fun hx => by
    by_contra hy
    exact hnot ⟨x,hx,y,hy,hPx,hPy⟩,
    fun hy => by
      by_contra hx
      exact hnot ⟨y,hy,x,hx,hPy,hPx⟩⟩

theorem lift_adj_of_adj (C : G.Subgraph) {x y : V} (h : C.Adj x y) :
    (S.lift C).Adj (S.endpoint x y) (S.endpoint y x) :=
  Or.inl ⟨x,y,h,rfl,rfl⟩

theorem lift_contains_original_edge (C : G.Subgraph) {x y : V} (hx : x ≠ v) (hy : y ≠ v) :
    (S.lift C).Adj (some x) (some y) ↔ C.Adj x y := by
  constructor
  · rintro (⟨a,b,h,ha,hb⟩ | ⟨_,h⟩)
    · have ea : x = a := by
        simpa only [endpoint_getD, Option.getD_some] using congrArg (fun x : Option V => x.getD v) ha
      have eb : y = b := by
        simpa only [endpoint_getD, Option.getD_some] using congrArg (fun x : Option V => x.getD v) hb
      exact ea.symm ▸ eb.symm ▸ h
    · rcases h with h | ⟨_, ⟨_, he⟩ | ⟨_,he⟩⟩
      · exact h.elim
      · cases he
      · cases he
  · intro h
    simpa [endpoint,hx,hy] using S.lift_adj_of_adj C h

theorem lift_adj_at_unchanged (C : G.Subgraph) {x : V} (hx : x ≠ v) (z : Option V) :
    (S.lift C).Adj (some x) z ↔ ∃ y, C.Adj x y ∧ z = S.endpoint y x := by
  constructor
  · rintro (⟨a,b,h,ha,hb⟩ | ⟨_,h⟩)
    · have ea : x = a := by
        simpa only [endpoint_getD, Option.getD_some] using congrArg (fun x : Option V => x.getD v) ha
      subst a
      exact ⟨b,h,hb⟩
    · rcases h with h | ⟨_, ⟨h,_⟩ | ⟨_,h⟩⟩
      · exact h.elim
      · exact (hx (Option.some.inj h)).elim
      · cases h
  · rintro ⟨y,h,rfl⟩
    simpa [endpoint, hx] using S.lift_adj_of_adj C h

theorem crosses_iff_of_sector {C : G.Subgraph} {a b : V}
    (h : ∀ x, C.Adj v x ↔ x = a ∨ x = b) :
    S.Crosses C ↔ a ∈ S.first ∧ b ∉ S.first ∨ b ∈ S.first ∧ a ∉ S.first := by
  constructor
  · rintro ⟨x,hx,y,hy,hvx,hvy⟩
    rcases (h x).mp hvx with rfl | rfl <;> rcases (h y).mp hvy with rfl | rfl
    · exact (hy hx).elim
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr ⟨hx,hy⟩
    · exact (hy hx).elim
  · rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
    · exact ⟨a,ha,b,hb,(h a).mpr (Or.inl rfl),(h b).mpr (Or.inr rfl)⟩
    · exact ⟨b,hb,a,ha,(h b).mpr (Or.inr rfl),(h a).mpr (Or.inl rfl)⟩

/-- A minor model supported away from the split vertex has the same bags
at the old vertex labels in the split graph. -/
def liftMinorAway {U : Type} {H : SimpleGraph U} (M : MinorModel H G)
    (havoid : ∀ i, v ∉ M.bag i) : MinorModel H S.graph := by
  have survives {x y : V} (hx : x ≠ v) (hy : y ≠ v) (h : G.Adj x y) :
      S.graph.Adj (some x) (some y) := by
    simpa [endpoint, hx, hy] using S.adj_endpoint h
  exact
    { bag := fun i => some '' M.bag i
      connected := fun i => by
        let f : G.induce (M.bag i) →g S.graph.induce (some '' M.bag i) :=
          ⟨fun x => ⟨some x.val, x.val, x.property, rfl⟩, fun {x y} h =>
            survives (fun he => havoid i (he ▸ x.property))
              (fun he => havoid i (he ▸ y.property)) h⟩
        apply (M.connected i).map f
        rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x,hx⟩,rfl⟩
      disjoint := fun _ _ hij => disjoint_image_of_injective (Option.some_injective V)
        (M.disjoint hij)
      contact := by
        intro i j hij
        obtain ⟨x,hx,y,hy,h⟩ := M.contact hij
        exact ⟨some x, ⟨x,hx,rfl⟩, some y, ⟨y,hy,rfl⟩,
          survives (fun he => havoid i (he ▸ hx)) (fun he => havoid j (he ▸ hy)) h⟩ }

end Split

def Nonseparating (G : SimpleGraph V) (X : Set V) : Prop :=
  (delete G X).Preconnected

def IsPeripheral (C : G.Subgraph) : Prop :=
  IsCircuit C ∧ (∀ ⦃u v⦄, u ∈ C.verts → v ∈ C.verts → G.Adj u v → C.Adj u v) ∧
    Nonseparating G C.verts

def IsPrism (G : SimpleGraph V) : Prop :=
  order V = 6 ∧ IsCircuit (⊤ : Gᶜ.Subgraph)

def subdivideEdge (G : SimpleGraph V) (a b : V) : SimpleGraph (Option V) :=
  SimpleGraph.fromRel (fun x y =>
    (∃ u v, G.Adj u v ∧ s(u,v) ≠ s(a,b) ∧ x = some u ∧ y = some v) ∨
      (x = none ∧ (y = some a ∨ y = some b)))

/-- The ten outcomes of Hegde–Thomas, §§1–2. The labels on the new vertices
record which side of each split is kept incident with the old edge. -/
inductive Enlargement (D : Disks G) : {W : Type} → SimpleGraph W → Prop
  | jump (u v : V) : u ≠ v → ¬ Confluent D u v → Enlargement D (addEdge G u v)
  | cross (C : G.Subgraph) (a b c d : V) :
      C ∈ D → CyclicFour C a b c d → Enlargement D (addEdge (addEdge G a c) b d)
  | split (v : V) (S : Split G v) : ¬ S.Conforming D → Enlargement D S.graph
  | splitJump (u v : V) (S : Split G v) :
      u ≠ v → ¬ G.Adj u v → Confluent D u v → S.Conforming D →
      ¬ Confluent (S.disks D) (some u) none →
      Enlargement D (addEdge S.graph (some u) none)
  | doubleSplitJump (u v : V) (C C' : G.Subgraph) (S : Split G u)
      (T : Split S.graph (some v)) :
      C' ∈ D → C ≠ C' → C.Adj u v → C'.Adj u v →
      S.Along D C → T.Along (S.disks D) (S.lift C') →
      T.graph.Adj (some (some u)) (some (some v)) →
      Enlargement D (addEdge T.graph (some none) none)
  | splitCross (u v w : V) (C : G.Subgraph) (S : Split G u) :
      u ≠ v → u ≠ w → v ≠ w → v ∈ C.verts → w ∈ C.verts →
      ¬ G.Adj u v → ¬ G.Adj u w → S.Along D C →
      CyclicFour (S.lift C) (some u) none (some v) (some w) →
      Enlargement D (addEdge (addEdge S.graph (some u) (some v)) none (some w))
  | doubleSplitCross (u v : V) (C : G.Subgraph) (S : Split G u)
      (T : Split S.graph (some v)) :
      u ≠ v → v ∈ C.verts → ¬ G.Adj u v → S.Along D C →
      T.Along (S.disks D) (S.lift C) →
      CyclicFour (T.lift (S.lift C)) (some (some u)) (some none) (some (some v)) none →
      Enlargement D (addEdge (addEdge T.graph (some (some u)) (some (some v))) (some none) none)
  | triad (x y z : V) :
      x ≠ y → y ≠ z → z ≠ x →
      Confluent D x y → Confluent D y z → Confluent D z x →
      (∀ C ∈ D, ¬ (x ∈ C.verts ∧ y ∈ C.verts ∧ z ∈ C.verts)) →
      ¬ G.Adj x y → ¬ G.Adj y z → ¬ G.Adj z x →
      Nonseparating G {x,y,z} →
      Enlargement D (G.map some ⊔
        SimpleGraph.fromRel (fun a b => a = none ∧ b ∈ ({some x, some y, some z} : Set _)))
  | tEdge (u x y : V) :
      G.Adj x y → u ≠ x → u ≠ y → Confluent D u x → Confluent D u y →
      (∀ C ∈ D, C.Adj x y → u ∉ C.verts) →
      ¬ G.Adj u x → ¬ G.Adj u y → Nonseparating G {u,x,y} →
      Enlargement D (addEdge (subdivideEdge G x y) (some u) none)
  | prism (a b c d : V) :
      IsPrism G → G.Adj a b → G.Adj c d → s(a,b) ≠ s(c,d) →
      (∃ x, G.Adj a x ∧ G.Adj b x) → (∃ x, G.Adj c x ∧ G.Adj d x) →
      (∀ C : G.Subgraph, IsPeripheral C → ¬ (C.Adj a b ∧ C.Adj c d)) →
      Enlargement D (addEdge (subdivideEdge (subdivideEdge G a b) (some c) (some d))
        (some none) none)

/-- For a triangular disk system on more than six vertices, only the jump,
nonconforming split and double conforming split with a jump can occur. -/
theorem Enlargement.triangular_cases [Finite V] {D : Disks G}
    (hsize : 6 < order V) (hcard : ∀ C ∈ D, C.verts.ncard ≤ 3)
    (hclique : ∀ C ∈ D, ∀ ⦃x y⦄, x ∈ C.verts → y ∈ C.verts → x ≠ y → G.Adj x y)
    {W : Type} {F : SimpleGraph W} (h : Enlargement D F)
    (jump : ∀ u v, u ≠ v → ¬ Confluent D u v → HasK7Minor (addEdge G u v))
    (split : ∀ v (S : Split G v), ¬ S.Conforming D → HasK7Minor S.graph)
    (doubleSplitJump : ∀ u v (C C' : G.Subgraph) (S : Split G u)
      (T : Split S.graph (some v)), C' ∈ D → C ≠ C' → C.Adj u v → C'.Adj u v →
      S.Along D C → T.Along (S.disks D) (S.lift C') →
      T.graph.Adj (some (some u)) (some (some v)) →
      HasK7Minor (addEdge T.graph (some none) none)) :
    HasK7Minor F := by
  have adjacent {u v} (hne : u ≠ v) : Confluent D u v → G.Adj u v := by
    rintro ⟨C, hC, hu, hv⟩
    exact hclique C hC hu hv hne
  cases h with
  | jump u v hne hn => exact jump u v hne hn
  | cross C _ _ _ _ hC hfour => exact (by have := hfour.four_le_ncard; have := hcard C hC; omega : False).elim
  | split v S hn => exact split v S hn
  | splitJump _ _ _ hne hn hC _ _ => exact (hn (adjacent hne hC)).elim
  | doubleSplitJump u v C C' S T hd hh huu hvv hC hC' hkeep =>
      exact doubleSplitJump u v C C' S T hd hh huu hvv hC hC' hkeep
  | splitCross _ _ _ _ _ hne _ _ hv _ hn _ halong _ =>
      obtain ⟨_, hC, ⟨_, _, _, _, ha, _⟩⟩ := halong
      exact (hn (hclique _ hC (Subgraph.edge_vert _ ha) hv hne)).elim
  | doubleSplitCross _ _ _ _ _ hne hv hn halong _ _ =>
      obtain ⟨_, hC, ⟨_, _, _, _, ha, _⟩⟩ := halong
      exact (hn (hclique _ hC (Subgraph.edge_vert _ ha) hv hne)).elim
  | triad _ _ _ hne _ _ hC _ _ _ hn _ _ _ => exact (hn (adjacent hne hC)).elim
  | tEdge _ _ _ _ hne _ hC _ _ hn _ _ => exact (hn (adjacent hne hC)).elim
  | prism _ _ _ _ hP _ _ _ _ _ _ => exact (hsize.ne' hP.1).elim

end Paper2.Surfaces.HegdeThomas
