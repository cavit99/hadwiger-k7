module

public import Paper2.ExtNT2016.Rigidity
import Paper2.ExtNT2016.Reduction

/-! The consecutive-feet argument of Norin–Thomas (3.1) for a
four-connected graph after deletion of the hubs. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

private theorem exterior_neighbor {T : Set V} {C : ExteriorComponent G T} {u v : V}
    (hu : u ∈ componentVerts C) (hv : v ∉ T) (h : G.Adj u v) : v ∈ componentVerts C := by
  obtain ⟨u', hu, rfl⟩ := hu
  exact ⟨⟨v, hv⟩, C.mem_supp_of_adj_mem_supp hu h, rfl⟩

private theorem path_via_component {S : LadderSubdivision G} {Z : Set V}
    {C : ExteriorComponent G (S.carrier.verts ∪ Z)} {u v : V}
    (hu : u ∈ componentFeet S (componentVerts C)) (hv : v ∈ componentFeet S (componentVerts C))
    (hne : u ≠ v) :
    ∃ Q : G.Walk u v, Q.IsPath ∧
      ∀ x ∈ Q.support, x ≠ u → x ≠ v → x ∈ componentVerts C := by
  classical
  obtain ⟨huS, a, ha, hua⟩ := hu
  obtain ⟨hvS, b, hb, hvb⟩ := hv
  obtain ⟨q⟩ := (componentVerts_connected C).preconnected ⟨a, ha⟩ ⟨b, hb⟩
  let f : G.induce (componentVerts C) →g G := (Embedding.induce _).toHom
  let t : G.Walk a b := q.toPath.val.map f
  have ht : t.IsPath := q.toPath.property.map Subtype.val_injective
  have inC {x : V} (hx : x ∈ t.support) : x ∈ componentVerts C := by
    change x ∈ (q.toPath.val.map f).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact z.property
  have hu' : u ∉ t.support := fun h => componentVerts_outside C (inC h) (Or.inl huS)
  have hv' : v ∉ (t.cons hua).support := by
    simp only [Walk.support_cons, List.mem_cons, not_or]
    exact ⟨hne.symm, fun h => componentVerts_outside C (inC h) (Or.inl hvS)⟩
  refine ⟨(t.cons hua).concat hvb.symm, (ht.cons hu').concat hv' _, ?_⟩
  intro x hx hxu hxv
  rw [Walk.support_concat, Walk.support_cons, List.mem_append, List.mem_singleton, List.mem_cons] at hx
  exact inC ((hx.resolve_right hxv).resolve_left hxu)

private theorem noClosedPocket [Finite V] {Z P D : Set V}
    (hc : IsKConnected 4 (delete G Z))
    (hP : P.Nonempty) (hPZ : P ⊆ Zᶜ) (hD : D.ncard ≤ 2)
    (hout : ∃ x, x ∉ P ∪ D ∧ x ∉ Z)
    (hclosed : ∀ ⦃u v⦄, u ∈ P → v ∉ Z → G.Adj u v → v ∈ P ∪ D) : False := by
  let f : ↥Zᶜ → V := Subtype.val
  let A : Set ↥Zᶜ := f ⁻¹' P
  let T : Set ↥Zᶜ := f ⁻¹' D
  let B : Set ↥Zᶜ := (A ∪ T)ᶜ
  obtain ⟨x, hx⟩ := hP
  obtain ⟨y, hy, hyZ⟩ := hout
  have hA : A.Nonempty := ⟨⟨x, hPZ hx⟩, hx⟩
  have hB : B.Nonempty := ⟨⟨y, hyZ⟩, hy⟩
  have hd : Disjoint A B := Set.disjoint_left.mpr (fun _ ha hb => hb (Or.inl ha))
  have hsep := hc.2 A B hA hB hd (fun u hu v hv h => hv (hclosed hu v.property h))
  have hAT : (A ∪ B)ᶜ ⊆ T := by
    intro u hu
    by_contra ht
    exact hu (Or.inr (fun h => h.elim (fun a => hu (Or.inl a)) ht))
  have hcard := ncard_le_ncard (show f '' T ⊆ D from by
    rintro _ ⟨u, hu, rfl⟩
    exact hu)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hcard
  exact (by decide : ¬ 4 ≤ 2) ((hsep.trans (ncard_le_ncard hAT)).trans (hcard.trans hD))

private theorem branch_off_segment (S : LadderSubdivision G) (e : LadderEdge) :
    ∃ b : LadderVertex, S.vertex b ∉ segmentVerts S e := by
  have outside (b : LadderVertex) (hs : b ≠ e.start) (ht : b ≠ e.finish) :
      S.vertex b ∉ segmentVerts S e :=
    fun hb => S.avoidsBranches e _ hb (S.vertex.injective.ne hs)
      (S.vertex.injective.ne ht) (mem_range_self b)
  cases e with
  | rim s i =>
    have h : s + 1 ≠ s := by fin_cases s <;> decide
    exact ⟨(s + 1, i), outside _ (fun eq => h (congrArg Prod.fst eq))
      (fun eq => h (congrArg Prod.fst eq))⟩
  | rung i =>
    have h : i + 1 ≠ i := fun eq => by
      have he := congrArg Fin.val eq
      simp only [Fin.val_add, Fin.val_one] at he
      have := i.isLt
      omega
    exact ⟨(0, i + 1), outside _ (fun eq => h (congrArg Prod.snd eq))
      (fun eq => h (congrArg Prod.snd eq))⟩

private def rigidPoint (S : LadderSubdivision G) (Z : Set V) (x : V) : Prop :=
  ∃ y, (rigidGraph S Z).Adj x y

private def noSpan (S : LadderSubdivision G) (Z : Set V) (e : LadderEdge) (A : Set V) : Prop :=
  ∀ ⦃l k r : ℕ⦄, l < k → k < r → r ≤ (S.path e).length →
    (S.path e).getVert l ∈ A → (S.path e).getVert r ∈ A →
    ¬ rigidPoint S Z ((S.path e).getVert k)

private theorem noSpan_component [Finite V] {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}
    (M : FeasibleMould S hubs)
    (hmax : ∀ S' : LadderSubdivision G, S'.vertex = S.vertex → Nonempty (FeasibleMould S' hubs) →
      (rigidGraph S' (range hubs)).edgeSet.ncard ≤ (rigidGraph S (range hubs)).edgeSet.ncard)
    (e : LadderEdge) (C : ExteriorComponent G (S.carrier.verts ∪ range hubs))
    (hC : componentFeet S (componentVerts C) ⊆ segmentVerts S e) :
    noSpan S (range hubs) e (componentFeet S (componentVerts C)) := by
  intro l k r h₁ h₂ hr hu hv
  rintro ⟨w, hw⟩
  have hne : (S.path e).getVert l ≠ (S.path e).getVert r :=
    fun h => (h₁.trans h₂).ne ((S.isPath e).getVert_injOn
      (show l ≤ (S.path e).length from (h₁.trans h₂).le.trans hr) hr h)
  obtain ⟨Q, hp, hOff⟩ := path_via_component hu hv hne
  exact no_spanned_rigid_attachment M hmax e h₁ h₂ hr Q hp (componentVerts_outside C)
    hOff (by intro x y hx hy hxy; exact exterior_neighbor hx hy hxy) hC hw

private theorem noSpan_chord [Finite V] {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}
    (M : FeasibleMould S hubs)
    (hmax : ∀ S' : LadderSubdivision G, S'.vertex = S.vertex → Nonempty (FeasibleMould S' hubs) →
      (rigidGraph S' (range hubs)).edgeSet.ncard ≤ (rigidGraph S (range hubs)).edgeSet.ncard)
    (e : LadderEdge) {u v : V} (h : G.Adj u v) :
    noSpan S (range hubs) e ({u, v} : Set V) := by
  intro l k r h₁ h₂ hr hu hv
  rintro ⟨w, hw⟩
  have hne : (S.path e).getVert l ≠ (S.path e).getVert r :=
    fun h => (h₁.trans h₂).ne ((S.isPath e).getVert_injOn
      (show l ≤ (S.path e).length from (h₁.trans h₂).le.trans hr) hr h)
  have hxy : G.Adj ((S.path e).getVert l) ((S.path e).getVert r) := by
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (hne (hu.trans hv.symm)).elim
    · exact hu.symm ▸ hv.symm ▸ h
    · exact hu.symm ▸ hv.symm ▸ h.symm
    · exact (hne (hu.trans hv.symm)).elim
  apply no_spanned_rigid_attachment M hmax e h₁ h₂ hr hxy.toWalk (Walk.IsPath.of_adj _)
    (C := ∅) (empty_subset _) ?_ (by intro x y hx; exact hx.elim) ?_ hw
  · intro z hz hzl hzr
    change z ∈ [(S.path e).getVert l, (S.path e).getVert r] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    exact (hz.elim hzl hzr).elim
  · rintro z ⟨_, a, ha, _⟩
    exact ha.elim

private def pathInterval {u v : V} (p : G.Walk u v) (l r : ℕ) : Set V :=
  {x | ∃ k, l ≤ k ∧ k ≤ r ∧ p.getVert k = x}

private def openInterval {u v : V} (p : G.Walk u v) (l r : ℕ) : Set V :=
  {x | ∃ k, l < k ∧ k < r ∧ p.getVert k = x}

private def rigidStop (S : LadderSubdivision G) (Z : Set V) (e : LadderEdge) (j : ℕ) : Prop :=
  j = 0 ∨ j = (S.path e).length ∨ rigidPoint S Z ((S.path e).getVert j)

private structure RigidInterval (S : LadderSubdivision G) (Z : Set V) (e : LadderEdge)
    (A : Set V) where
  lo : ℕ
  hi : ℕ
  hi_le : hi ≤ (S.path e).length
  lo_stop : rigidStop S Z e lo
  hi_stop : rigidStop S Z e hi
  covers : A ⊆ pathInterval (S.path e) lo hi
  no_rigid : ∀ k, lo < k → k < hi → ¬ rigidPoint S Z ((S.path e).getVert k)

private theorem rigidInterval_exists (S : LadderSubdivision G) (Z A : Set V) (e : LadderEdge)
    (hn : A.Nonempty) (ha : A ⊆ segmentVerts S e) (hSpan : noSpan S Z e A) :
    Nonempty (RigidInterval S Z e A) := by
  classical
  let p := S.path e
  let foot (n : ℕ) := n ≤ p.length ∧ p.getVert n ∈ A
  let stop := rigidStop S Z e
  have hFoot : ∃ n, foot n := by
    obtain ⟨x, hx⟩ := hn
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp (ha hx)
    exact ⟨j, hj, hx⟩
  let loFoot := Nat.find hFoot
  let hiFoot := Nat.findGreatest foot p.length
  have hlo : foot loFoot := Nat.find_spec hFoot
  have hhi : foot hiFoot := Nat.findGreatest_spec (P := foot) hlo.1 hlo
  let lo := Nat.findGreatest stop loFoot
  have hloStop : stop lo := Nat.findGreatest_spec (P := stop) (Nat.zero_le _) (Or.inl rfl)
  have hleLo : lo ≤ loFoot := Nat.findGreatest_le _
  have hHi : ∃ n, hiFoot ≤ n ∧ n ≤ p.length ∧ stop n :=
    ⟨p.length, hhi.1, le_rfl, Or.inr (Or.inl rfl)⟩
  let hi := Nat.find hHi
  have hhi' : hiFoot ≤ hi ∧ hi ≤ p.length ∧ stop hi := Nat.find_spec hHi
  refine ⟨⟨lo, hi, hhi'.2.1, hloStop, hhi'.2.2, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp (ha hx)
    have hf : foot j := ⟨hj, hx⟩
    exact ⟨j, hleLo.trans (Nat.find_min' hFoot hf),
      (Nat.le_findGreatest (P := foot) hj hf).trans hhi'.1, rfl⟩
  · intro j hlj hjh hRig
    have hStop : stop j := Or.inr (Or.inr hRig)
    by_cases hLo : j ≤ loFoot
    · exact hlj.not_ge (Nat.le_findGreatest (P := stop) hLo hStop)
    · by_cases hHi' : hiFoot ≤ j
      · exact hjh.not_ge (Nat.find_min' hHi ⟨hHi', hjh.le.trans hhi'.2.1, hStop⟩)
      · exact hSpan (Nat.lt_of_not_ge hLo) (Nat.lt_of_not_ge hHi') hhi.1 hlo.2 hhi.2 hRig

private theorem internal_forces_own_segment (S : LadderSubdivision G) (e : LadderEdge)
    {j : ℕ} (hj₀ : 0 < j) (hjL : j < (S.path e).length)
    {f : LadderEdge} (hf : (S.path e).getVert j ∈ segmentVerts S f) : f = e := by
  let p := S.path e
  have hS := p.getVert_mem_support j
  have hn₀ : p.getVert j ≠ S.vertex e.start :=
    fun h => hj₀.ne' (((S.isPath e).getVert_eq_start_iff hjL.le).mp h)
  have hnL : p.getVert j ≠ S.vertex e.finish :=
    fun h => hjL.ne (((S.isPath e).getVert_eq_end_iff hjL.le).mp h)
  have hbranch := S.avoidsBranches e _ hS hn₀ hnL
  by_contra h
  exact S.privateInteriors (fun he => h he.symm) _ hS hn₀ hnL hf
    (fun he => hbranch ⟨f.start, he.symm⟩) (fun he => hbranch ⟨f.finish, he.symm⟩)

private theorem feet_on_segment_of_not_rigid {S : LadderSubdivision G} {A : Set V}
    (h : ¬ RigidFeet S A) : ∃ e, A ⊆ segmentVerts S e := by
  unfold RigidFeet at h
  push Not at h
  exact h

namespace RigidInterval

variable {S : LadderSubdivision G} {Z A : Set V} {e : LadderEdge}

private def pocket (I : RigidInterval S Z e A) : Set V :=
  openInterval (S.path e) I.lo I.hi ∪
    {x | ∃ C : ExteriorComponent G (S.carrier.verts ∪ Z), x ∈ componentVerts C ∧
      componentFeet S (componentVerts C) ⊆ pathInterval (S.path e) I.lo I.hi}

private def cut (I : RigidInterval S Z e A) : Set V := {(S.path e).getVert I.lo, (S.path e).getVert I.hi}

private theorem closed_interval_in_pocket_or_cut (I : RigidInterval S Z e A) :
    pathInterval (S.path e) I.lo I.hi ⊆ I.pocket ∪ I.cut := by
  rintro x ⟨j, hjlo, hjhi, rfl⟩
  by_cases hlo : j = I.lo
  · exact Or.inr (Or.inl (congrArg (S.path e).getVert hlo))
  · by_cases hhi : j = I.hi
    · exact Or.inr (Or.inr (congrArg (S.path e).getVert hhi))
    · exact Or.inl (Or.inl ⟨j, lt_of_le_of_ne hjlo (Ne.symm hlo), lt_of_le_of_ne hjhi hhi, rfl⟩)

private theorem catches_feet (I : RigidInterval S Z e A) {B : Set V} (hB : B ⊆ segmentVerts S e)
    (hSpan : noSpan S Z e B) {j : ℕ} (hlo : I.lo < j) (hhi : j < I.hi)
    (hj : (S.path e).getVert j ∈ B) :
    B ⊆ pathInterval (S.path e) I.lo I.hi := by
  intro y hy
  obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hB hy)
  refine ⟨k, ?_, ?_, rfl⟩
  · by_contra! hkl
    have hNo := hSpan hkl hlo (hhi.le.trans I.hi_le) hy hj
    rcases I.lo_stop with h0 | hLast | hRigid
    · omega
    · have := I.hi_le
      omega
    · exact hNo hRigid
  · by_contra! hhk
    have hNo := hSpan hhi hhk hk hj hy
    rcases I.hi_stop with h0 | hLast | hRigid
    · omega
    · omega
    · exact hNo hRigid

private theorem next_on_interval (I : RigidInterval S Z e A) {j : ℕ} (hlo : I.lo < j) (hhi : j < I.hi)
    {v : V} (hadj : S.carrier.Adj ((S.path e).getVert j) v) :
    v ∈ pathInterval (S.path e) I.lo I.hi := by
  let p := S.path e
  rw [LadderSubdivision.carrier, Subgraph.iSup_adj] at hadj
  obtain ⟨f, hf⟩ := hadj
  have hJ := hhi.trans_le I.hi_le
  have hfe := internal_forces_own_segment S e (Nat.zero_lt_of_lt hlo) hJ
    (Walk.mem_support_of_adj_toSubgraph hf)
  subst f
  obtain ⟨a, he, ha⟩ := p.toSubgraph_adj_iff.mp hf
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h := (S.isPath e).getVert_injOn (show a ≤ p.length from ha.le) hJ.le h1
    exact ⟨a + 1, by omega, by omega, h2⟩
  · have h := (S.isPath e).getVert_injOn (show a + 1 ≤ p.length from ha) hJ.le h2
    exact ⟨a, by omega, by omega, h1⟩

private theorem pocket_outside_hubs (I : RigidInterval S Z e A) (hS : Disjoint S.carrier.verts Z) : I.pocket ⊆ Zᶜ := by
  rintro u (⟨j, _, _, rfl⟩ | ⟨C, hu, _⟩) huZ
  · exact Set.disjoint_left.mp hS (segment_subset S e ((S.path e).getVert_mem_support j)) huZ
  · exact componentVerts_outside C hu (Or.inr huZ)

private theorem branch_outside_pocket_or_cut (I : RigidInterval S Z e A)
    (hS : Disjoint S.carrier.verts Z) :
    ∃ x, x ∉ I.pocket ∪ I.cut ∧ x ∉ Z := by
  obtain ⟨b, hb⟩ := branch_off_segment S e
  refine ⟨S.vertex b, ?_, Set.disjoint_left.mp hS (branch_mem_carrier S b)⟩
  rintro ((⟨j, _, _, rflEq⟩ | ⟨C, hu, _⟩) | (h | h))
  · exact hb (rflEq ▸ (S.path e).getVert_mem_support j)
  · exact componentVerts_outside C hu (Or.inl (branch_mem_carrier S b))
  · exact hb (h.symm ▸ (S.path e).getVert_mem_support I.lo)
  · exact hb (h.symm ▸ (S.path e).getVert_mem_support I.hi)

private theorem closed_pocket [Finite V] (I : RigidInterval S Z e A)
    {hubs : Fin 2 ↪ V} (hZ : Z = range hubs)
    (M : FeasibleMould S hubs)
    (hmax : ∀ S' : LadderSubdivision G, S'.vertex = S.vertex → Nonempty (FeasibleMould S' hubs) →
      (rigidGraph S' (range hubs)).edgeSet.ncard ≤ (rigidGraph S (range hubs)).edgeSet.ncard)
    {u v : V} (hu : u ∈ I.pocket) (hv : v ∉ Z) (huv : G.Adj u v) :
    v ∈ I.pocket ∪ I.cut := by
  subst Z
  rcases hu with ⟨j, hjlo, hjhi, rfl⟩ | ⟨C, huC, hC⟩
  · let p := S.path e
    have hJ : j < p.length := hjhi.trans_le I.hi_le
    have huS : p.getVert j ∈ S.carrier.verts := segment_subset S e (p.getVert_mem_support j)
    have huZ : p.getVert j ∉ range hubs := Set.disjoint_left.mp M.outside.symm huS
    have hNot := I.no_rigid j hjlo hjhi
    have on_e {f : LadderEdge} (hf : p.getVert j ∈ segmentVerts S f) : f = e :=
      internal_forces_own_segment S e (Nat.zero_lt_of_lt hjlo) hJ hf
    by_cases hvS : v ∈ S.carrier.verts
    · by_cases he : S.carrier.Adj (p.getVert j) v
      · exact I.closed_interval_in_pocket_or_cut (I.next_on_interval hjlo hjhi he)
      · let B : Set V := {p.getVert j, v}
        have hRig : ¬ RigidFeet S B := fun h =>
          hNot ⟨v, Or.inr ⟨huZ, hv, huv, huS, hvS, he, h⟩⟩
        obtain ⟨f, hf⟩ := feet_on_segment_of_not_rigid hRig
        have hJmem : p.getVert j ∈ B := Or.inl rfl
        have he : f = e := on_e (hf hJmem)
        subst f
        have hSpan : noSpan S (range hubs) e B := noSpan_chord M hmax e huv
        exact I.closed_interval_in_pocket_or_cut (I.catches_feet hf hSpan hjlo hjhi hJmem (Or.inr rfl))
    · let C : ExteriorComponent G (S.carrier.verts ∪ range hubs) :=
        (delete G (S.carrier.verts ∪ range hubs)).connectedComponentMk ⟨v, fun h => h.elim hvS hv⟩
      have hvC : v ∈ componentVerts C := ⟨⟨v, fun h => h.elim hvS hv⟩, rfl, rfl⟩
      let B := componentFeet S (componentVerts C)
      have hJmem : p.getVert j ∈ B := ⟨huS, v, hvC, huv⟩
      have hRig : ¬ RigidFeet S B := fun h => hNot
        ⟨v, Or.inl ⟨huZ, hv, C, h, huv, Or.inr ⟨hvC, Or.inr (Or.inl huS)⟩⟩⟩
      obtain ⟨f, hf⟩ := feet_on_segment_of_not_rigid hRig
      have he : f = e := on_e (hf hJmem)
      subst f
      exact Or.inl (Or.inr ⟨C, hvC,
        I.catches_feet hf (noSpan_component M hmax e C hf) hjlo hjhi hJmem⟩)
  · by_cases hvS : v ∈ S.carrier.verts
    · exact I.closed_interval_in_pocket_or_cut (hC ⟨hvS, u, huC, huv.symm⟩)
    · exact Or.inl (Or.inr ⟨C, exterior_neighbor huC (fun h => h.elim hvS hv) huv, hC⟩)

private theorem pocket_empty [Finite V] (I : RigidInterval S Z e A)
    {hubs : Fin 2 ↪ V} (hZ : Z = range hubs)
    (M : FeasibleMould S hubs) (hc : IsKConnected 4 (delete G (range hubs)))
    (hmax : ∀ S' : LadderSubdivision G, S'.vertex = S.vertex → Nonempty (FeasibleMould S' hubs) →
      (rigidGraph S' (range hubs)).edgeSet.ncard ≤ (rigidGraph S (range hubs)).edgeSet.ncard) :
    ¬ I.pocket.Nonempty := by
  subst Z
  intro hP
  have hCard : I.cut.ncard ≤ 2 := by
    have h := ncard_insert_le ((S.path e).getVert I.lo) {((S.path e).getVert I.hi)}
    simpa only [cut, ncard_singleton] using h
  exact noClosedPocket hc hP (I.pocket_outside_hubs M.outside.symm) hCard
    (I.branch_outside_pocket_or_cut M.outside.symm) (by intro u v hu hv huv; exact I.closed_pocket rfl M hmax hu hv huv)

end RigidInterval

/-- All component bridges and chords in the graph after deleting the
two hubs have feet distributed across distinct segments. -/
def RigidLadder (S : LadderSubdivision G) (hubs : Fin 2 ↪ V) : Prop :=
  (∀ C : ExteriorComponent G (S.carrier.verts ∪ range hubs),
    RigidFeet S (componentFeet S (componentVerts C))) ∧
  ∀ ⦃u v : V⦄, u ∈ S.carrier.verts → v ∈ S.carrier.verts → G.Adj u v →
    ¬ S.carrier.Adj u v → RigidFeet S ({u, v} : Set V)

private theorem component_feet_nonempty [Finite V] {S : LadderSubdivision G}
    {hubs : Fin 2 ↪ V} (M : FeasibleMould S hubs) (hc : IsKConnected 4 (delete G (range hubs)))
    (C : ExteriorComponent G (S.carrier.verts ∪ range hubs)) :
    (componentFeet S (componentVerts C)).Nonempty := by
  by_contra h
  have hC : (componentVerts C).Nonempty := by
    obtain ⟨x⟩ := (componentVerts_connected C).nonempty
    exact ⟨x.val, x.property⟩
  have hx := branch_mem_carrier S (0, 0)
  exact noClosedPocket hc (P := componentVerts C) (D := ∅) hC
    (fun u hu huZ => componentVerts_outside C hu (Or.inr huZ)) (by simp)
    ⟨S.vertex (0, 0), fun h => h.elim
      (fun hC => componentVerts_outside C hC (Or.inl hx)) (fun h => h.elim),
      Set.disjoint_left.mp M.outside.symm hx⟩
    (fun u v hu hv huv => Or.inl (exterior_neighbor hu (by
      rintro (h' | h')
      · exact h ⟨v, h', u, hu, huv.symm⟩
      · exact hv h') huv))

private theorem rigid_at_maximum [Finite V] {S : LadderSubdivision G}
    {hubs : Fin 2 ↪ V} (M : FeasibleMould S hubs) (hc : IsKConnected 4 (delete G (range hubs)))
    (hmax : ∀ S' : LadderSubdivision G, S'.vertex = S.vertex → Nonempty (FeasibleMould S' hubs) →
      (rigidGraph S' (range hubs)).edgeSet.ncard ≤ (rigidGraph S (range hubs)).edgeSet.ncard) :
    RigidLadder S hubs := by
  constructor
  · intro C
    by_contra h
    obtain ⟨e, he⟩ := feet_on_segment_of_not_rigid h
    obtain ⟨I⟩ := rigidInterval_exists S _ _ e (component_feet_nonempty M hc C)
      he (noSpan_component M hmax e C he)
    obtain ⟨x⟩ := (componentVerts_connected C).nonempty
    exact I.pocket_empty rfl M hc hmax ⟨x.val, Or.inr ⟨C, x.property, I.covers⟩⟩
  · intro u v hu hv hadj hNot
    by_contra h
    obtain ⟨e, he⟩ := feet_on_segment_of_not_rigid h
    obtain ⟨I⟩ := rigidInterval_exists S _ _ e ⟨u, Or.inl rfl⟩ he (noSpan_chord M hmax e hadj)
    obtain ⟨j, hjlo, hjhi, hj⟩ := I.covers (show u ∈ ({u, v} : Set V) from Or.inl rfl)
    obtain ⟨k, hklo, hkhi, hk⟩ := I.covers (show v ∈ ({u, v} : Set V) from Or.inr rfl)
    have hne : j ≠ k := fun h => hadj.ne (hj.symm.trans (h ▸ hk))
    have hgap : I.lo + 1 < I.hi := by
      by_contra! h
      have hstep : j + 1 = k ∨ k + 1 = j := by omega
      rcases hstep with hjk | hkj
      · have he := (S.path e).toSubgraph_adj_getVert
          (show j < (S.path e).length from by have := I.hi_le; omega)
        rw [hj, hjk, hk] at he
        exact hNot ((le_iSup (fun i => (S.path i).toSubgraph) e).2 he)
      · have he := (S.path e).toSubgraph_adj_getVert
          (show k < (S.path e).length from by have := I.hi_le; omega)
        rw [hk, hkj, hj] at he
        exact hNot ((le_iSup (fun i => (S.path i).toSubgraph) e).2 he.symm)
    exact I.pocket_empty rfl M hc hmax ⟨(S.path e).getVert (I.lo + 1),
      Or.inl ⟨I.lo + 1, by omega, hgap, rfl⟩⟩

/-- The 104-rung ladder can be rerouted to a feasible subdivision
whose bridges are all rigid in the graph obtained by deleting the hubs. -/
theorem exists_feasible_rigid_ladder [Finite V] {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}
    (M : FeasibleMould S hubs) (hc : IsKConnected 4 (delete G (range hubs))) :
    ∃ S' : LadderSubdivision G, S'.vertex = S.vertex ∧ Nonempty (FeasibleMould S' hubs) ∧
      RigidLadder S' hubs := by
  obtain ⟨S', hv, ⟨M'⟩, hmax⟩ := exists_maximal_rigid_edge_count M
  exact ⟨S', hv, ⟨M'⟩, rigid_at_maximum M' hc
    (fun S'' hv' hM => hmax S'' (hv'.trans hv) hM)⟩

/-- In the absence of a seven-clique minor the rerouted rigid ladder
can again be supplied with a full cast. -/
theorem exists_fullCast_rigid_ladder [Finite V] {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}
    (M : FeasibleMould S hubs) (hc : IsKConnected 6 G) (hfree : ¬ HasK7Minor G) :
    ∃ S' : LadderSubdivision G, S'.vertex = S.vertex ∧
      (∃ N : FeasibleMould S' hubs, ∀ i a, FullLink S'.carrier (range hubs) (N.link i a)) ∧
      RigidLadder S' hubs := by
  obtain ⟨S', hv, ⟨M'⟩, hr⟩ := exists_feasible_rigid_ladder M (fourConnected_delete_hubs hc hubs)
  obtain ⟨N, hN, _⟩ := exists_fullCast_of_not_united M' (fun hu => hfree (hasK7Minor_of_united M' hu))
  exact ⟨S', hv, ⟨N, hN⟩, hr⟩

end Paper2.ExtNT2016
