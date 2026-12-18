import Section6Pilot.Selector
namespace Section6Pilot.SlotCheck
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic
abbrev Raw := List Nat
def parts (w : Raw) := w.map Joint.decode
def ok (w : Raw) (p : Partition) : Prop := (parts w).Nodup ∧ (parts w).toFinset = p

def key (x : Nat) : Nat := x &&& 127
theorem intersect {x a p : Nat} (h : Joint.decode x ∩ Joint.decode a = Joint.decode p) :
    key (x &&& a) = key p := by
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 7
  · have e : (⟨n,hn⟩ : Fin 7) ∈ Joint.decode x ∩ Joint.decode a ↔
        (⟨n,hn⟩ : Fin 7) ∈ Joint.decode p := by rw [h]
    simp only [mem_inter, mem_decode] at e
    have eq : (x.testBit n && a.testBit n) = p.testBit n := by
      rw [Bool.eq_iff_iff,Bool.and_eq_true]
      exact e
    simp only [key, Nat.testBit_and, eq]
  · have nh : (127 : Nat).testBit n = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 127 < 2^7) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [key,nh]

def slot (w : Raw) (i : Fin 6) := w[i.val]?.getD 0
theorem readSlot (w : Raw) (i : Fin 6) : padded (parts w) i = Joint.decode (slot w i) := by
  have z : Joint.decode 0 = ∅ := by decide
  simp only [padded,parts,slot,List.getElem?_map]
  cases w[i.val]? <;> simp [z]

def hit (a b x y : Nat) (w : Raw) : Bool :=
  (List.finRange 6).any fun i =>
    key (slot w i &&& a) == key x &&
    (List.finRange 6).any fun j => i != j && key (slot w j &&& b) == key y

theorem hit_of_supports {w : Raw} {p : Partition} {a b x y : Nat}
    (good : ok w p) (sup : Supports (Joint.decode a) (Joint.decode b)
      (Joint.decode x) (Joint.decode y) p) : hit a b x y w = true := by
  obtain ⟨i,j,ne,l,r⟩ := padded_pair (parts w) good.1 (good.2.symm ▸ sup)
  rw [readSlot] at l r
  simp only [hit,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  exact ⟨i,intersect l,j,ne,intersect r⟩

def rows (raw : List Raw) (off a b x y : Nat) : List Nat :=
  ((List.range raw.length).filter fun i => raw[i]?.any (hit a b x y)).map fun i => off+i+1

def Matched (raw : List Raw) (ps : List Partition) : Prop :=
  raw.length = ps.length ∧ ∀ i (h : i < raw.length) (k : i < ps.length), ok raw[i] ps[i]

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
theorem force {m d i off a b x y : Nat} {ws : List Word} {raw : List Raw}
    (agree : Realizes G t m) (cert : IndexBasic.valid m ws = true)
    (good : Matched raw (IndexBasic.decode ws)) (v : Nat → Prop)
    (out : ∀ k (h : k < (IndexBasic.decode ws).length), (IndexBasic.decode ws)[k] ∈ family G t B → v (off+k+1))
    (ea : Joint.decode d ∪ Joint.decode i = Joint.decode a) (eb : univ \ Joint.decode i = Joint.decode b)
    (hp : Joint.decode x ⊆ Joint.decode a) (hq : Joint.decode y ⊆ Joint.decode b)
    (dis : Disjoint (Joint.decode x) (Joint.decode y))
    (sp : stable m (Joint.decode x) = true) (sq : stable m (Joint.decode y) = true)
    (r : Selector.realizes t A B d i) :
    positive v (rows raw off a b x y) := by
  obtain ⟨s,h⟩ := r
  have req := s.requests
  rw [h,ea,eb] at req
  have transfer (Z : Labels) (hz : stable m Z = true) : Stable G t Z :=
    fun u hu v hv e => of_decide_eq_true hz u hu v hv ((agree _ _).mpr e)
  obtain ⟨p,hm,sup⟩ := req _ _ hp hq dis (transfer _ sp) (transfer _ sq)
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp (certified cert agree hm)
  have hk' : k < raw.length := good.1.symm ▸ hk
  refine positive_of_mem (List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr hk',?_⟩,rfl⟩) (out k hk hm)
  rw [List.getElem?_eq_getElem hk']
  exact hit_of_supports (good.2 k hk' hk) sup
#print axioms force
end Section6Pilot.SlotCheck
