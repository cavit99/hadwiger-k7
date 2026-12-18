import Section6Pilot.TradeIndex
namespace Section6Pilot.TradeIndex
open C21 C21.Graph Finset Family Trade IndexBasic Section6Pilot.Membership
open scoped Classical

def paint (r : Frame) (S : Finset V) (i : C) :=
  blocks (pattern r.p r.q r.z r.t (fun u => if u ∈ S then 5 else 0) 1 1 2 i)

def commonTest (r : Frame) (p : Partition) : Bool :=
  decide ({r.p,r.q} ∈ p ∧ ∀ i ∈ univ \ W r, ({i} : Finset V) ∈ p)

def armTest (r : Frame) (d : V) (p : Partition) : Bool :=
  decide (univ \ W r ∈ p ∧ ∃ s ∈ p, d ∈ s ∧ r.t ∈ s)

def armFace (r : Frame) (d : V) :=
  face r (if d = r.p then 3 else 1) (if d = r.q then 3 else 1) 2 1

def Arm (a b : Set Partition) (r : Frame) (d : V) :=
  armFace r d ∈ a ∧ ∃ p ∈ b, armTest r d p = true

def Chosen (a b : Set Partition) (r : Frame) :=
  (∀ S i, i = 2 ∨ i = 3 → paint r S i ∈ a) ∧
  (∃ p ∈ b, commonTest r p = true) ∧
  (face r 1 1 2 1 ∈ b ∨ Arm a b r r.p ∨ Arm a b r r.q)

structure Spec where
  reverse : Bool
  r : Frame
  d : Option V

def aux (a b : Set Partition) (key : Nat → Option Spec) (rest : Nat → Prop) (id : Nat) :=
  match key id with
  | none => rest id
  | some s =>
    let x := if s.reverse then b else a
    let y := if s.reverse then a else b
    match s.d with
    | none => Chosen x y s.r
    | some d => Arm x y s.r d

def one (m : Nat) (r : Frame) : Bool :=
  decide (∀ i ∈ W r, ∀ j ∈ W r, Census.bit m i j = true →
    ({i,j} : Finset V) = {r.p,r.z}) && Census.bit m r.p r.z

variable {G : Graph} {T A B : Finset (Fin G.n)} {m : Nat} {e : V ≃ ↥T} {r : Frame}

private theorem inU (e : V ≃ ↥T) (r : Frame) (x : V) :
    v (G := G) e x ∈ U e r ↔ x ∈ univ \ W r := by
  constructor
  · intro hx
    obtain ⟨j,hj,eq⟩ := mem_image.mp hx
    exact (inj e eq) ▸ hj
  exact mem_image_of_mem _

private theorem common {b : Fin G.n → C}
    (hp : b (v e r.p) = 1) (hq : b (v e r.q) = 1) (hz : b (v e r.z) = 2)
    (ht : b (v e r.t) = 2 ∨ b (v e r.t) = 3)
    (bi : Set.InjOn b (↑(U e r) : Set (Fin G.n)))
    (bd : Disjoint ((U e r).image b) (({v e r.p,v e r.q,v e r.z,v e r.t} : Finset _).image b)) :
    commonTest r (blocks fun i => b (v e i)) = true := by
  have off (i) (hi : i ∈ univ \ W r) (j) (hj : j ∈ W r) : b (v e i) ≠ b (v e j) := by
    have w : v e j ∈ ({v e r.p,v e r.q,v e r.z,v e r.t} : Finset _) := by
      simpa [W] using mem_image_of_mem (v (G := G) e) hj
    exact fun eq => disjoint_left.mp bd (mem_image_of_mem b ((inU e r i).mpr hi))
      (eq.symm ▸ mem_image_of_mem b w)
  apply decide_eq_true
  constructor
  · refine mem_image.mpr ⟨1,mem_image.mpr ⟨r.p,mem_univ _,hp⟩,?_⟩
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    by_cases h : j ∈ W r
    · simp only [W,mem_insert,mem_singleton] at h
      grind
    · have no := off j (mem_sdiff.mpr ⟨mem_univ _,h⟩) r.p (by simp [W])
      grind
  · intro i hi
    refine mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ i),?_⟩
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    refine ⟨fun eq => ?_,fun eq => congrArg (fun i => b (v e i)) eq⟩
    by_cases h : j ∈ W r
    · exact (off i hi j h eq.symm).elim
    exact inj e (bi ((inU e r j).mpr (mem_sdiff.mpr ⟨mem_univ _,h⟩)) ((inU e r i).mpr hi) eq)

private theorem arm (ok : good r) (d : V)
    (ha : Own G e A (pattern (v e r.p) (v e r.q) (v e r.z) (v e r.t) (fun _ => 0)
      (if v e d = v e r.p then 3 else 1) (if v e d = v e r.q then 3 else 1) 2 1))
    (hb : ∃ b, Own G e B b ∧ (∀ u ∈ U e r, ∀ w ∈ T, b u = b w ↔ w ∈ U e r) ∧
      b (v e d) = b (v e r.t)) : Arm (family G e A) (family G e B) r d := by
  simp only [(inj e).eq_iff] at ha
  obtain ⟨b,hb,hu,eq⟩ := hb
  refine ⟨(owns e r _ _ _ _).mpr ha,_,hb,decide_eq_true ?_⟩
  refine ⟨?_,(same_block (fun i => b (v e i)) d r.t).mpr eq⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ \ W r).card by rw [ok.2]; decide)
  refine mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ i),?_⟩
  ext j
  simp only [mem_filter,mem_univ,true_and]
  exact eq_comm.trans ((hu _ ((inU e r i).mpr hi) _ (e j).property).trans (inU e r j))

theorem trigger (h : Context G e A B m) (ok : good r) (edge : one m r = true)
    (start : face r 1 1 2 2 ∈ family G e A) :
    face r 1 3 2 2 ∈ family G e A ∨ face r 1 1 2 1 ∈ family G e A ∨
    Chosen (family G e A) (family G e B) r := by
  have l := layout (G := G) e r ok
  simp only [one,Bool.and_eq_true,decide_eq_true_eq] at edge
  have w : (W r).image (v (G := G) e) = {v e r.p,v e r.q,v e r.z,v e r.t} := by simp [W]
  have uniq : ∀ a ∈ ({v e r.p,v e r.q,v e r.z,v e r.t} : Finset _),
      ∀ b ∈ ({v e r.p,v e r.q,v e r.z,v e r.t} : Finset _),
        G.graph.Adj a b → ({a,b} : Finset _) = {v e r.p,v e r.z} := by
    rw [← w]
    intro a ha b hb adj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    simpa using congrArg (image (v (G := G) e)) (edge.1 i hi j hj ((h.agree _ _).mpr adj))
  rcases familyTrade e h.crit h.sep h.cut h.ha l.nd l.part l.dis l.card h.alpha uniq
    ((h.agree _ _).mp edge.2) ((owns e r _ _ _ _).mp start) with a|a|⟨pa,⟨b,hb,hp,hq,hz,ht,bi,bd⟩,out⟩
  · exact .inl ((owns e r _ _ _ _).mpr a)
  · exact .inr (.inl ((owns e r _ _ _ _).mpr a))
  refine .inr (.inr ⟨?_,⟨_,hb,common hp hq hz ht bi bd⟩,?_⟩)
  · intro S i hi
    have eq (j : V) : v (G := G) e j ∈ S.image (v e) ↔ j ∈ S := by
      simp [mem_image,(inj e).eq_iff]
    have a := pa (S.image (v e)) i hi
    change blocks (fun j => pattern _ _ _ _ _ _ _ _ _ (v e j)) ∈ family G e A at a
    simp only [pattern,(inj e).eq_iff,eq] at a
    exact a
  · rcases out with a | ⟨d,hd,ha,hb'⟩
    · exact .inl ((owns e r _ _ _ _).mpr a)
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact .inr (.inl (arm ok _ ha hb'))
    · exact .inr (.inr (arm ok _ ha hb'))

theorem alternatives {ws : List Word} {a b : Set Partition} {rest : Nat → Prop}
    (h : Realizes G e m) (ok : valid m ws = true)
    (rev : Bool) (side : family G e B = if rev then b else a)
    (test : Partition → Bool) (ids : List Nat)
    (cover : (row (decode ws) test (if rev then (decode ws).length else 0)).all
      (fun i => ids.contains i) = true)
    (witness : ∃ p ∈ family G e B, test p = true) :
    positive (assign (decode ws) a b rest) ids := by
  obtain ⟨p,hp,pass⟩ := witness
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (certified ok h hp)
  have mem : (if rev then (decode ws).length else 0) + i + 1 ∈
      row (decode ws) test (if rev then (decode ws).length else 0) :=
    List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,
      by simp [List.getElem?_eq_getElem hi,pass]⟩,rfl⟩
  exact positive_of_mem (List.contains_iff_mem.mp (List.all_eq_true.mp cover _ mem))
    ((literal rev i _ hi rfl).mpr (side ▸ hp))

#print axioms alternatives
#print axioms trigger
end Section6Pilot.TradeIndex
