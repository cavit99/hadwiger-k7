import Section6Pilot.BasicExact
import Section6Pilot.Membership
import Section6Pilot.CensusBase

/-! Restricted-growth words in supplement/rules.py order. A branch violating
a graph edge is pruned as soon as its second endpoint is introduced. -/
namespace Section6Pilot.IndexBasic
open C21 C21.Graph Finset Family Section6Pilot.Membership

abbrev V := Fin 7
abbrev C := Fin 6
abbrev Word := List Nat

def pos (i : Nat) : V := ⟨i % 7, Nat.mod_lt _ (by decide)⟩

def admits (m n : Nat) (w : Word) (j : Nat) : Bool :=
  (List.range n).all fun i => !(Census.bit m (pos i) (pos n) && w[i]? == some j)

def grow (m : Nat) : Nat → List (Word × Nat)
  | 0 => [([],0)]
  | n+1 => (grow m n).flatMap fun (w,k) =>
    ((List.range (min 6 (k+1))).filter (admits m n w)).map fun j =>
      (w ++ [j], max k (j+1))

def words (m : Nat) : List Word := (grow m 7).map Prod.fst

def read (w : Word) (i : V) : C :=
  ⟨(w[i.val]?.getD 0) % 6, Nat.mod_lt _ (by decide)⟩

def table (m : Nat) : List Partition := (words m).map fun w => blocks (read w)

/-- A palette lists the real colour names in first-occurrence order.
Only its extension property is needed; names need not be canonical. -/
private theorem extend (p : List C) (hp : p.Nodup) (c : C) :
    ∃ (q : List C) (j : Nat), q.Nodup ∧ j < min 6 (p.length+1) ∧
      q.length = max p.length (j+1) ∧ q[j]? = some c ∧
      ∀ i, i < p.length → q[i]? = p[i]? := by
  by_cases h : c ∈ p
  · obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
    have : p.length ≤ 6 := by simpa using hp.length_le_card
    exact ⟨p,j,hp,by omega,by omega,List.getElem?_eq_getElem hj,fun _ _ => rfl⟩
  · have hq : (p ++ [c]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hp, by simp, fun a ha b hb hab => h (by simpa [hab, List.mem_singleton.mp hb] using ha)⟩
    have : p.length + 1 ≤ 6 := by simpa using hq.length_le_card
    refine ⟨p ++ [c],p.length,hq,by omega,by simp,?_,fun _ hi => List.getElem?_append_left hi⟩
    rw [List.getElem?_append_right (le_refl _)]
    simp

private theorem build {m : Nat} (f : V → C)
    (proper : ∀ i j, Census.bit m i j = true → f i ≠ f j) (n : Nat) :
    ∃ (w : Word) (p : List C), (w,p.length) ∈ grow m n ∧ w.length = n ∧ p.Nodup ∧
      ∀ i, i < n → ∃ j, w[i]? = some j ∧ p[j]? = some (f (pos i)) := by
  induction n with
  | zero => exact ⟨[],[],by simp [grow],rfl,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨w,p,hw,hl,hp,rel⟩ := ih
    obtain ⟨q,j,hq,bound,len,name,ext⟩ := extend p hp (f (pos n))
    have ok : admits m n w j = true := by
      apply List.all_eq_true.mpr
      intro i hi
      obtain ⟨k,hk,ck⟩ := rel i (List.mem_range.mp hi)
      by_cases e : Census.bit m (pos i) (pos n) = true
      · have ne : k ≠ j := by
          rintro rfl
          have good := (List.getElem?_eq_some_iff.mp ck).choose
          exact proper _ _ e (Option.some.inj (ck.symm.trans ((ext _ good).symm.trans name)))
        simp [hk, ne]
      · simp [e]
    refine ⟨w ++ [j],q,?_,by simp [hl],hq,?_⟩
    · rw [grow, len]
      exact List.mem_flatMap.mpr ⟨_,hw,List.mem_map.mpr ⟨j,
        List.mem_filter.mpr ⟨List.mem_range.mpr bound,ok⟩,rfl⟩⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · obtain ⟨k,hk,ck⟩ := rel i lt
      exact ⟨k,(List.getElem?_append_left (by omega)).trans hk,
        (ext k (List.getElem?_eq_some_iff.mp ck).choose).trans ck⟩
    · refine ⟨j,?_,name⟩
      rw [List.getElem?_append_right (by omega), hl]
      simp

private theorem eq_blocks {f g : V → C}
    (eq : ∀ i j, f i = f j ↔ g i = g j) : blocks f = blocks g := by
  have sub : ∀ a b : V → C, (∀ i j, a i = a j ↔ b i = b j) →
      blocks a ⊆ blocks b := by
    intro a b h s hs
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    refine mem_image.mpr ⟨_,mem_image_of_mem b (mem_univ j),?_⟩
    ext i
    simp [h]
  exact Subset.antisymm (sub _ _ eq) (sub _ _ fun i j => (eq i j).symm)

theorem enumerated {m : Nat} (f : V → C)
    (proper : ∀ i j, Census.bit m i j = true → f i ≠ f j) :
    blocks f ∈ table m := by
  obtain ⟨w,p,hw,_,hp,rel⟩ := build f proper 7
  refine List.mem_map.mpr ⟨w,List.mem_map.mpr ⟨_,hw,rfl⟩,eq_blocks ?_⟩
  have hx (i : V) : (read w i).val < p.length ∧ p[(read w i).val]? = some (f i) := by
    obtain ⟨j,hj,cj⟩ := rel i.val i.isLt
    have lt := (List.getElem?_eq_some_iff.mp cj).choose
    have bound : p.length ≤ 6 := by simpa using hp.length_le_card
    have he : pos i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [he] at cj
    simp only [read, hj, Option.getD_some, Nat.mod_eq_of_lt (lt.trans_le bound)]
    exact ⟨lt,cj⟩
  intro i j
  rw [Fin.ext_iff, ← List.Nodup.getElem?_inj (hx i).1 hp, (hx i).2, (hx j).2]
  simp

/-- A certificate can supply literal word data so downstream computations
need not normalize the enumerator again for every input clause. -/
def valid (m : Nat) (ws : List Word) : Bool := ws == words m

def decode (ws : List Word) : List Partition := ws.map fun w => blocks (read w)

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : V ≃ ↥T} {m : Nat}

/-- Needed direction of agreement for coverage and inverse direction for
transferring stable sets. -/
def Realizes (G : Graph) {T : Finset (Fin G.n)} (t : V ≃ ↥T) (m : Nat) : Prop :=
  ∀ i j, Census.bit m i j = true ↔ G.graph.Adj (t i) (t j)

theorem covers (agree : Realizes G t m) {p : Partition} (hp : p ∈ family G t A) :
    p ∈ table m := by
  obtain ⟨f,hf,rfl⟩ := hp
  apply enumerated
  intro i j h
  exact hf _ (mem_union_right _ (t i).property) _ (mem_union_right _ (t j).property)
    ((agree i j).mp h)

theorem certified {ws : List Word} (ok : valid m ws = true)
    (agree : Realizes G t m) {p : Partition} (hp : p ∈ family G t A) :
    p ∈ decode ws := by
  have h : ws = words m := eq_of_beq ok
  subst ws
  exact covers agree hp

#print axioms enumerated
#print axioms certified
end Section6Pilot.IndexBasic
