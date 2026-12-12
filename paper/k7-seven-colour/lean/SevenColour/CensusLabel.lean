import SevenColour.ExtensionSound
namespace SevenColour.Census
open C21 C21.Graph Finset

variable {n g m : ℕ} {G : Graph} {S : Finset (Fin G.n)}

/-- A labelled induced graph. -/
structure Names (G : Graph) (S : Finset (Fin G.n)) (n : ℕ) (e : ℕ → ℕ → Bool) where
  f : Fin n ↪ Fin G.n
  onto : ∀ x, x ∈ S ↔ ∃ i, f i = x
  adj : ∀ i j, G.graph.Adj (f i) (f j) ↔ e i j = true

variable {e : ℕ → ℕ → Bool}

theorem Names.mem (L : Names G S n e) (i) : L.f i ∈ S := (L.onto _).mpr ⟨i,rfl⟩

theorem Names.total (L : Names G S n e) (p : ℕ → Bool) (T : Finset (Fin G.n))
    (eq : ∀ i : Fin n, p i = true ↔ L.f i ∈ T) : count n p = (S ∩ T).card := by
  let A := ((List.range n).filter p).toFinset
  have ma (a : ℕ) : a ∈ A ↔ a < n ∧ p a = true := by simp [A]
  unfold count
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup (List.nodup_range.filter p)]
  apply card_bij (fun a h => L.f ⟨a,((ma a).mp h).1⟩)
  · intro a h
    exact mem_inter.mpr ⟨L.mem _,(eq _).mp ((ma a).mp h).2⟩
  · intro a ha b hb same
    exact congrArg Fin.val (L.f.injective same)
  intro x hx
  obtain ⟨s,t⟩ := mem_inter.mp hx
  obtain ⟨i,rfl⟩ := (L.onto _).mp s
  exact ⟨i.val,(ma _).mpr ⟨i.isLt,(eq i).mpr t⟩,rfl⟩

theorem Names.degree (L : Names G S n e) (i : Fin n) :
    count n (e i) = (S ∩ G.neighbours (L.f i)).card :=
  L.total _ _ fun j => (L.adj i j).symm.trans (mem_neighbours _ _ _).symm

theorem Names.pair (L : Names G S n e) (i j : Fin n) :
    count n (fun k => e i k || e j k) =
      (S ∩ (G.neighbours (L.f i) ∪ G.neighbours (L.f j))).card := by
  apply L.total
  intro k
  rw [Bool.or_eq_true,mem_union,mem_neighbours,mem_neighbours,L.adj,L.adj]

theorem Names.relabelled (L : Names G S (n+1) (extension n g m))
    {child w : ℕ} (check : relabel n g m child w = true) :
    Nonempty (Names G S (n+1) (bit child)) := by
  obtain ⟨p,eq⟩ := permutation check
  refine ⟨⟨p.symm.toEmbedding.trans L.f,?_,?_⟩⟩
  · intro x
    rw [L.onto]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨p i,congrArg L.f (p.symm_apply_apply i)⟩
    rintro ⟨j,h⟩
    exact ⟨p.symm j,h⟩
  intro i j
  change G.graph.Adj (L.f (p.symm i)) (L.f (p.symm j)) ↔ _
  rw [L.adj,eq,p.apply_symm_apply,p.apply_symm_apply]

theorem exists_mask (p : Fin n → Prop) :
    ∃ m < 2^n, ∀ i : Fin n, m.testBit i.val = true ↔ p i := by
  classical
  induction n with
  | zero => exact ⟨0,by decide,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,h,ha⟩ := ih (fun i => p i.castSucc)
    let b := if p (Fin.last n) then 2^n else 0
    refine ⟨(a ||| b) % (2^(n+1)),Nat.mod_lt _ (by positivity),?_⟩
    intro i
    rw [Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and,Nat.testBit_or]
    cases i using Fin.lastCases with
    | last =>
      have z := Nat.testBit_mod_two_pow a n n
      rw [Nat.mod_eq_of_lt h] at z
      simp only [lt_self_iff_false,decide_false,Bool.false_and] at z
      by_cases v : p (Fin.last n) <;> simp [b,v,Fin.val_last,z,Nat.testBit_two_pow]
    | cast j =>
      have ne : n ≠ j.val := j.isLt.ne.symm
      by_cases v : p (Fin.last n) <;> simp [b,v,Nat.testBit_two_pow,ne,ha j]

#print axioms exists_mask

theorem Names.append {v : Fin G.n} (hv : v ∈ S)
    (L : Names G (S.erase v) n (bit g)) :
    ∃ m < 2^n, ∃ J : Names G S (n+1) (extension n g m), J.f (Fin.last n) = v := by
  obtain ⟨m,bound,code⟩ := exists_mask (fun i => G.graph.Adj (L.f i) v)
  let f : Fin (n+1) → Fin G.n := Fin.snoc (α := fun _ => Fin G.n) L.f v
  have old (i : Fin n) : f i.castSucc = L.f i := by simp [f]
  have last : f (Fin.last n) = v := by simp [f]
  have ne (i : Fin n) := (mem_erase.mp (L.mem i)).1
  have inj : Function.Injective f := by
    intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact fun _ => rfl
    · rw [last,old]; exact fun eq => (ne _ eq.symm).elim
    · rw [last,old]; exact fun eq => (ne _ eq).elim
    rw [old,old]
    exact fun eq => congrArg Fin.castSucc (L.f.injective eq)
  have onto (x) : x ∈ S ↔ ∃ i, f i = x := by
    constructor
    · intro m
      by_cases xv : x = v
      · exact ⟨Fin.last n,last.trans xv.symm⟩
      obtain ⟨i,rfl⟩ := (L.onto _).mp (mem_erase.mpr ⟨xv,m⟩)
      exact ⟨i.castSucc,old i⟩
    rintro ⟨i,rfl⟩
    cases i using Fin.lastCases with
    | last => rwa [last]
    | cast i => rw [old]; exact (mem_erase.mp (L.mem i)).2
  refine ⟨m,bound,⟨⟨f,inj⟩,onto,?_⟩,last⟩
  intro i j
  change G.graph.Adj (f i) (f j) ↔ _
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp [extension,last]
  · rename_i j
    rw [last,old,G.graph.adj_comm]
    simp [extension,j.isLt.ne,code]
  · rename_i i
    rw [old,last]
    simp [extension,i.isLt.ne,code]
  rename_i i j
  rw [old,old,L.adj]
  simp [extension,i.isLt.ne,j.isLt.ne]

#print axioms Names.append
end SevenColour.Census
