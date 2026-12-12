import SevenColour.CensusLabel
namespace SevenColour.Census
open C21 C21.Graph Finset

structure Restrictions (G : Graph) (U : Finset (Fin G.n)) : Prop where
  degree : ∀ S ⊆ U, ∀ a ∈ S, (S ∩ G.neighbours a).card ≤ 4
  pair : ∀ S ⊆ U, ∀ a ∈ S, ∀ b ∈ S, G.graph.Adj a b →
    (S ∩ (G.neighbours a ∪ G.neighbours b)).card ≤ 6
  mixed : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ P : Prop, (G.graph.Adj a b ↔ P) → (G.graph.Adj a c ↔ P) →
      (G.graph.Adj a d ↔ P) → (G.graph.Adj b c ↔ P) → (G.graph.Adj b d ↔ P) →
      (G.graph.Adj c d ↔ P) → False

variable {G : Graph} {n g m : ℕ} {S U : Finset (Fin G.n)}

theorem last_degree (L : Names G S (n+1) (extension n g m)) :
    count n m.testBit = (S ∩ G.neighbours (L.f (Fin.last n))).card := by
  rw [← L.degree]
  unfold count
  rw [List.range_succ,List.countP_append]
  have eq : ∀ a ∈ List.range n, extension n g m (Fin.last n) a = m.testBit a := by
    intro a ha
    simp [extension,(List.mem_range.mp ha).ne]
  have same : (List.range n).countP (extension n g m (Fin.last n)) =
      (List.range n).countP m.testBit := by
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter,List.filter_congr eq]
  rw [same]
  simp [extension]

theorem allowed (ok : Restrictions G U) (sub : S ⊆ U)
    (L : Names G S (n+1) (extension n g m))
    (high : ∀ a ∈ S, (S ∩ G.neighbours a).card ≤
      (S ∩ G.neighbours (L.f (Fin.last n))).card) : Admissible n g m := by
  refine ⟨(last_degree L).trans_le (ok.degree S sub _ (L.mem _)),?_,?_,?_⟩
  · intro p hp
    rw [last_degree L]
    exact (L.degree ⟨p,by omega⟩).trans_le (high _ (L.mem _))
  · intro i j ij jn e
    let a : Fin (n+1) := ⟨i,by omega⟩
    let b : Fin (n+1) := ⟨j,by omega⟩
    exact (L.pair a b).trans_le (ok.pair S sub _ (L.mem a) _ (L.mem b) ((L.adj a b).mpr e))
  intro a b c
  by_contra fail
  have t : monochrome n g m a b c = true := Bool.eq_true_of_not_eq_false fail
  simp only [monochrome,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨ab,bc⟩,cn⟩,bm⟩,cm⟩,gab⟩,gac⟩,gbc⟩ := t
  let i : Fin (n+1) := ⟨a,by omega⟩
  let j : Fin (n+1) := ⟨b,by omega⟩
  let k : Fin (n+1) := ⟨c,by omega⟩
  let l := Fin.last n
  have ne (p q : Fin (n+1)) (h : p.val < q.val) : L.f p ≠ L.f q :=
    L.f.injective.ne (fun eq => h.ne (congrArg Fin.val eq))
  apply ok.mixed _ (sub (L.mem i)) _ (sub (L.mem j)) _ (sub (L.mem k)) _ (sub (L.mem l))
    (ne i j ab) (ne i k (ab.trans bc)) (ne i l (ab.trans (bc.trans cn)))
    (ne j k bc) (ne j l (bc.trans cn)) (ne k l cn) (m.testBit a = true)
  all_goals
    rw [L.adj]
    simp [extension,i,j,k,l,cn.ne,(bc.trans cn).ne,(ab.trans (bc.trans cn)).ne,
      gab,gac,gbc,bm,cm]

#print axioms allowed

def Reached (G : Graph) (U : Finset (Fin G.n)) (n : ℕ) (level : List ℕ) : Prop :=
  ∀ S ⊆ U, S.card = n → ∃ g ∈ level, Nonempty (Names G S n (bit g))

theorem start : Reached G U 0 [0] := by
  intro S _ zero
  rw [card_eq_zero.mp zero]
  refine ⟨0,by simp,⟨⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩,?_,?_⟩⟩⟩
  · intro x
    exact ⟨fun h => (not_mem_empty x h).elim,fun ⟨i,_⟩ => Fin.elim0 i⟩
  exact fun i => Fin.elim0 i

theorem advance {prev next : List ℕ} (ok : Restrictions G U)
    (ih : Reached G U n prev) (checked : ∀ g ∈ prev, CoveredStep n g next.toArray) :
    Reached G U (n+1) next := by
  intro S sub size
  have pos : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv,largest⟩ := S.exists_max_image (fun a => (S ∩ G.neighbours a).card) pos
  obtain ⟨g,mem,⟨L⟩⟩ := ih (S.erase v) ((erase_subset _ _).trans sub)
    (by rw [card_erase_of_mem hv,size]; omega)
  obtain ⟨m,bound,J,eq⟩ := L.append hv
  have good := allowed ok sub J (by rw [eq]; exact largest)
  obtain ⟨child,member,w,rel⟩ := step (checked g mem) bound good
  exact ⟨child,member,J.relabelled rel⟩

#print axioms advance
end SevenColour.Census
