import SevenColour.TripleJoin

namespace SevenColour.Triple
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset

def omitTwo (a b c d : Fin 5) : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ ¬ ((i = a ∧ j = b) ∨ (j = a ∧ i = b) ∨
    (i = c ∧ j = d) ∨ (j = c ∧ i = d))
  symm := by
    rintro i j ⟨n,h⟩
    refine ⟨n.symm,?_⟩
    rintro (t | t | t | t)
    · exact h (.inr (.inl t))
    · exact h (.inl t)
    · exact h (.inr (.inr (.inr t)))
    exact h (.inr (.inr (.inl t)))
  loopless := fun _ h => h.1 rfl

theorem omit_size (a b c d : Fin 5) (ab : a < b) (cd : c < d) (ne : a ≠ c) :
    edgeCount (omitTwo a b c d) ≤ 8 := by
  classical
  let T := omitTwo a b c d
  have one : s(a,b) ∈ (Tᶜ).edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr ⟨ab.ne,fun h => h.2 (.inl ⟨rfl,rfl⟩)⟩
  have two : s(c,d) ∈ (Tᶜ).edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr ⟨cd.ne,fun h => h.2 (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩
  have low : 2 ≤ edgeCount Tᶜ := by
    rw [edgeCount,Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card]
    apply Nat.le_of_not_lt
    intro small
    have eq := card_le_one.mp (show (Tᶜ).edgeFinset.card ≤ 1 by omega) _ one _ two
    rw [Sym2.eq_iff] at eq
    omega
  have sum := five_pairs T
  change edgeCount T ≤ 8
  omega

def leftSlot : Fin 5 ↪ Fin 7 := Fin.castLEEmb (by decide)
def rightSlot : Fin 5 ↪ Fin 7 where
  toFun i := ⟨i.val + 2,by omega⟩
  inj' := by intro i j e; have := congrArg Fin.val e; simp at this; omega

def cross (u v : Fin 7) : Prop := u.val < 2 ∧ 5 ≤ v.val
def bonus (k : Fin 5) (u v : Fin 7) : Prop := u = 0 ∧ v = leftSlot k

theorem allocate (k : Fin 5) (pos : 0 < k) (u v : Fin 7) (uv : u ≠ v) :
    cross u v ∨ cross v u ∨ bonus k u v ∨ bonus k v u ∨
    supplied leftSlot (omitTwo 0 k 2 3) u v ∨ supplied rightSlot (omitTwo 0 2 1 2) u v := by
  unfold cross bonus
  by_cases c : u.val < 2 ∧ 5 ≤ v.val
  · exact .inl c
  by_cases d : v.val < 2 ∧ 5 ≤ u.val
  · exact .inr (.inl d)
  by_cases a : u = 0 ∧ v = leftSlot k
  · exact .inr (.inr (.inl a))
  by_cases b : v = 0 ∧ u = leftSlot k
  · exact .inr (.inr (.inr (.inl b)))
  right; right; right; right
  have val : (leftSlot k).val = k.val := rfl
  by_cases m : u.val < 5 ∧ v.val < 5 ∧ ¬ ((u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2))
  · left
    have ok (i j : Fin 5) (hi : i.val = u.val) (hj : j.val = v.val) :
        (omitTwo 0 k 2 3).Adj i j := by
      simp only [omitTwo]; omega
    exact ⟨⟨u.val,m.1⟩,⟨v.val,m.2.1⟩,rfl,rfl,ok _ _ rfl rfl⟩
  right
  have ok (i j : Fin 5) (hi : i.val = u.val - 2) (hj : j.val = v.val - 2) :
      (omitTwo 0 2 1 2).Adj i j := by
    simp only [omitTwo]; omega
  refine ⟨⟨u.val-2,by omega⟩,⟨v.val-2,by omega⟩,?_,?_,?_⟩
  · apply Fin.ext; change u.val - 2 + 2 = u.val; omega
  · apply Fin.ext; change v.val - 2 + 2 = v.val; omega
  exact ok _ _ rfl rfl

variable {G : Graph} {A : Finset (Fin G.n)}

structure Frame (G : Graph) where
  bag : Fin 7 → Fin G.n → Prop
  nonempty : ∀ i, ∃ x, bag i x
  apart : ∀ {i j x}, bag i x → bag j x → i = j
  conn : ∀ {i x y}, bag i x → bag i y → Within G.graph (bag i) x y

def Frame.touch (F : Frame G) (i j : Fin 7) :=
  ∃ x y, F.bag i x ∧ F.bag j y ∧ G.graph.Adj x y

theorem attach (F : Frame G) (facts : SevenCutFacts G) (side : SevenSide G A)
    (out : ∀ i x, F.bag i x → x ∉ A) (slot : Fin 5 ↪ Fin 7)
    (base : ∀ k, ∃ x ∈ G.boundary A, F.bag (slot k) x)
    (T : SimpleGraph (Fin 5)) (size : edgeCount T ≤ 8) :
    ∃ N : Frame G, (∀ i x, F.bag i x → N.bag i x) ∧
      (∀ i x, N.bag i x → F.bag i x ∨ x ∈ A) ∧
      ∀ i j, F.touch i j ∨ supplied slot T i j → N.touch i j := by
  choose r br fr using base
  have inj : Function.Injective r := by
    intro i j e
    exact slot.injective (F.apart (fr i) (e.symm ▸ fr j))
  let f : Fin 5 ↪ Fin G.n := ⟨r,inj⟩
  have rs : rootSet (G := G) f ⊆ G.boundary A := by
    intro x h
    obtain ⟨i,rfl⟩ := (mem_roots f x).mp h
    exact br i
  obtain ⟨M⟩ := facts.contacts A side f rs T size
  let B (i) (x) := F.bag i x ∨ ∃ k, slot k = i ∧ M.bag k x
  have loc (k x) (m : M.bag k x) : F.bag (slot k) x ∨ x ∈ A := by
    rcases M.support k x m with a | a
    · exact Or.inr a
    obtain ⟨j,rfl⟩ := (mem_roots _ _).mp a
    have e : k = j := M.exclusive m (M.rooted j)
    subst k
    exact Or.inl (fr j)
  have reach (i x) (h : B i x) : ∃ y, F.bag i y ∧ Within G.graph (B i) x y := by
    rcases h with a | ⟨k,rfl,m⟩
    · exact ⟨x,a,.refl (.inl a)⟩
    exact ⟨_,fr k,(M.connected m (M.rooted k)).mono fun _ a => .inr ⟨k,rfl,a⟩⟩
  have mixed (i k x) (a : F.bag i x) (m : M.bag k x) : i = slot k :=
    F.apart a ((loc k x m).resolve_right (out i x a))
  refine ⟨⟨B,?_,?_,?_⟩,fun _ _ h => Or.inl h,?_,?_⟩
  · intro i; obtain ⟨x,a⟩ := F.nonempty i; exact ⟨x,.inl a⟩
  · rintro i j x (a | ⟨k,rfl,a⟩) (b | ⟨l,rfl,b⟩)
    · exact F.apart a b
    · exact mixed _ _ _ a b
    · exact (mixed _ _ _ b a).symm
    exact congrArg slot (M.exclusive a b)
  · intro i x y a b
    obtain ⟨u,m,p⟩ := reach i x a
    obtain ⟨v,n,q⟩ := reach i y b
    exact (p.trans ((F.conn m n).mono fun _ h => Or.inl h)).trans q.reverse
  · rintro i x (a | ⟨k,rfl,m⟩)
    · exact Or.inl a
    exact loc k x m
  · rintro i j (⟨x,y,a,b,e⟩ | ⟨k,l,rfl,rfl,e⟩)
    · exact ⟨x,y,Or.inl a,Or.inl b,e⟩
    obtain ⟨x,y,a,b,adj⟩ := M.contact e
    exact ⟨x,y,Or.inr ⟨k,rfl,a⟩,Or.inr ⟨l,rfl,b⟩,adj⟩

theorem combine {B : Finset (Fin G.n)} (facts : SevenCutFacts G) (sa : SevenSide G A)
    (sb : SevenSide G B) (ab : Disjoint A B) (F : Frame G)
    (safe : ∀ i x, F.bag i x → x ∉ A ∪ B)
    (left : ∀ k, ∃ x ∈ G.boundary A, F.bag (leftSlot k) x)
    (right : ∀ k, ∃ x ∈ G.boundary B, F.bag (rightSlot k) x)
    (edges : ∀ i j, cross i j → F.touch i j)
    (k : Fin 5) (pos : 0 < k) (extra : F.touch 0 (leftSlot k)) : IsMinor K7 G.graph := by
  obtain ⟨M,sub,loc,m⟩ := attach F facts sa
    (fun i x a b => safe i x a (mem_union_left _ b)) leftSlot left _
    (omit_size 0 k 2 3 pos (by decide) (by decide))
  obtain ⟨N,_,_,n⟩ := attach M facts sb (fun i x a b =>
    (loc i x a).elim (fun h => safe i x h (mem_union_right _ b))
      (fun h => disjoint_left.mp ab h b)) rightSlot
    (fun t => by obtain ⟨x,h,a⟩ := right t; exact ⟨x,h,sub _ _ a⟩) _
    (omit_size 0 2 1 2 (by decide) (by decide) (by decide))
  have flip {i j} (h : F.touch i j) : F.touch j i := by
    obtain ⟨x,y,a,b,e⟩ := h
    exact ⟨y,x,b,a,e.symm⟩
  refine ⟨⟨N.bag,N.nonempty,@N.apart,@N.conn,?_⟩⟩
  intro i j ne
  apply n
  rcases allocate k pos i j ne with h|h|⟨rfl,rfl⟩|⟨rfl,rfl⟩|h|h
  · exact .inl (m _ _ (.inl (edges _ _ h)))
  · exact .inl (m _ _ (.inl (flip (edges _ _ h))))
  · exact .inl (m _ _ (.inl extra))
  · exact .inl (m _ _ (.inl (flip extra)))
  · exact .inl (m _ _ (.inr h))
  exact .inr h

private def idx (i : Fin 4) : Fin 7 := ⟨i.val+1,by omega⟩

private theorem cases7 (i : Fin 7) : i = 0 ∨ i = 5 ∨ i = 6 ∨ ∃ k, i = idx k := by
  by_cases h : 1 ≤ i.val ∧ i.val ≤ 4
  · exact .inr (.inr (.inr ⟨⟨i.val-1,by omega⟩,Fin.ext (by
      change i.val = i.val-1+1; omega)⟩))
  omega

private def groups (x y z : Fin G.n) (C : Fin 4 → Finset (Fin G.n))
    (i : Fin 7) (a : Fin G.n) : Prop :=
  if h : 1 ≤ i.val ∧ i.val ≤ 4 then a ∈ C ⟨i.val-1,by omega⟩
  else a = if i = 0 then x else if i = 5 then y else z

private theorem frame_of_join {B : Finset (Fin G.n)} {x y z : Fin G.n} {C}
    (j : Joined G {x,y,z} A B C) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (e : Fin 4 ≃ Fin 4) :
    ∃ F : Frame G, (∀ a, F.bag 0 a ↔ a = x) ∧ (∀ a, F.bag 5 a ↔ a = y) ∧
      (∀ a, F.bag 6 a ↔ a = z) ∧ ∀ k a, F.bag (idx k) a ↔ a ∈ C (e k) := by
  let P := groups (G := G) x y z (fun i => C (e i))
  have m (k a) : P (idx k) a ↔ a ∈ C (e k) := by
    have h : 1 ≤ (idx k).val ∧ (idx k).val ≤ 4 := by simp [idx]; omega
    unfold P groups
    rw [dif_pos h]
    rfl
  have x0 (a) : P 0 a ↔ a = x := by simp [P,groups]
  have y5 (a) : P 5 a ↔ a = y := by simp [P,groups]; intro h; omega
  have z6 (a) : P 6 a ↔ a = z := by simp [P,groups]; intro h; omega
  have outside (k a) (h : P (idx k) a) : a ≠ x ∧ a ≠ y ∧ a ≠ z := by
    have out := mem_compl.mp (mem_sdiff.mp (j.inside _ ((m k a).mp h))).1
    simpa using out
  refine ⟨⟨P,?_,?_,?_⟩,x0,y5,z6,m⟩
  · intro i
    rcases cases7 i with rfl | rfl | rfl | ⟨k,rfl⟩
    · exact ⟨_,(x0 _).mpr rfl⟩
    · exact ⟨_,(y5 _).mpr rfl⟩
    · exact ⟨_,(z6 _).mpr rfl⟩
    obtain ⟨a,_,h⟩ := j.starts (e k)
    exact ⟨a,(m _ _).mpr h⟩
  · intro i l a p q
    rcases cases7 i with rfl | rfl | rfl | ⟨k,rfl⟩ <;>
      rcases cases7 l with rfl | rfl | rfl | ⟨t,rfl⟩ <;> try rfl
    all_goals try have hp := outside _ _ p
    all_goals try have hq := outside _ _ q
    all_goals simp only [x0,y5,z6,m] at p q
    all_goals try solve | subst a; simp_all
    exact congrArg idx (e.injective (j.apart _ _ _ p q))
  · intro i a b p q
    rcases cases7 i with rfl | rfl | rfl | ⟨k,rfl⟩
    · rw [((x0 _).mp p).trans ((x0 _).mp q).symm]; exact .refl q
    · rw [((y5 _).mp p).trans ((y5 _).mp q).symm]; exact .refl q
    · rw [((z6 _).mp p).trans ((z6 _).mp q).symm]; exact .refl q
    exact (j.connected _ a ((m _ _).mp p) b ((m _ _).mp q)).mono fun _ => (m _ _).mpr

theorem at_most_one (maderConn : MaderConnectivity) (maderEdges : MaderEdgeBound)
    (rst : RSTDegrees) (dvorak : RootedTargets) (free : ¬ IsMinor K7 G.graph)
    (critical : CriticalAt 7 G) (x y z : Fin G.n) {W B : Finset (Fin G.n)}
    (h : Witness G x y z W) (p : MaximalPiece G {x,y,z} W A) :
    ¬ Piece (completeAt G {x,y,z} A) ({x,y,z} ∪ A) W B := by
  intro q
  have facts := section_two maderConn maderEdges rst dvorak G free critical
  obtain ⟨ab,sa,sb,C,j,_,⟨i,a,ai,ax,_,_⟩,⟨l,w,wl,wy,wz,_⟩⟩ :=
    mixed_join maderConn maderEdges rst dvorak free critical x y z h p q
  let e := Equiv.swap (0 : Fin 4) l
  obtain ⟨F,x0,y5,z6,m⟩ := frame_of_join j h.xy.ne h.xz.ne h.yz e
  have wx : F.bag 1 w := (m 0 w).mpr (by simpa [e] using wl)
  obtain ⟨t,ti⟩ := e.surjective i
  let k : Fin 5 := ⟨t.val+1,by omega⟩
  have bonusEdge : F.touch 0 (leftSlot k) :=
    ⟨x,a,(x0 _).mpr rfl,(m t a).mpr (by rw [ti]; exact ai),ax.symm⟩
  have pb := (pull_piece p q).1
  have da := (p.toPiece.seven facts.conn h.three h.order h.away).2.1
  have db := (pb.seven facts.conn h.three h.order h.away).2.1
  have safe (v) (d : v ∈ ({x,y,z} : Finset (Fin G.n))) : v ∉ A ∪ B := fun n =>
    (mem_union.mp n).elim ((mem_vertexBoundary _ _ _).mp (da d)).1
      ((mem_vertexBoundary _ _ _).mp (db d)).1
  apply free
  refine combine facts sa sb ab.1 F ?_ ?_ ?_ ?_ k (by change 0 < t.val+1; omega) bonusEdge
  · intro u v b
    rcases cases7 u with rfl | rfl | rfl | ⟨s,rfl⟩
    · rw [(x0 _).mp b]; exact safe x (by simp)
    · rw [(y5 _).mp b]; exact safe y (by simp)
    · rw [(z6 _).mp b]; exact safe z (by simp)
    exact (mem_sdiff.mp (j.inside _ ((m s _).mp b))).2
  · intro u
    have n : (leftSlot u).val < 5 := u.isLt
    rcases cases7 (leftSlot u) with eq | eq | eq | ⟨s,eq⟩
    · rw [eq]; exact ⟨x,da (by simp),(x0 _).mpr rfl⟩
    · omega
    · omega
    obtain ⟨v,r,b⟩ := j.starts (e s)
    rw [eq]
    exact ⟨v,(mem_sdiff.mp r).1,(m _ _).mpr b⟩
  · intro u
    have n : 2 ≤ (rightSlot u).val := Nat.le_add_left 2 u.val
    rcases cases7 (rightSlot u) with eq | eq | eq | ⟨s,eq⟩
    · omega
    · rw [eq]; exact ⟨y,db (by simp),(y5 _).mpr rfl⟩
    · rw [eq]; exact ⟨z,db (by simp),(z6 _).mpr rfl⟩
    obtain ⟨v,r,b⟩ := j.ends (e s)
    rw [eq]
    exact ⟨v,(mem_sdiff.mp r).1,(m _ _).mpr b⟩
  · intro u v c
    unfold cross at c
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;>
      rcases (show v = 5 ∨ v = 6 by omega) with rfl | rfl
    · exact ⟨x,y,(x0 _).mpr rfl,(y5 _).mpr rfl,h.xy⟩
    · exact ⟨x,z,(x0 _).mpr rfl,(z6 _).mpr rfl,h.xz⟩
    · exact ⟨w,y,wx,(y5 _).mpr rfl,wy⟩
    exact ⟨w,z,wx,(z6 _).mpr rfl,wz⟩

#check at_most_one
#print axioms at_most_one

end SevenColour.Triple
