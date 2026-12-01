import C21.Model

/-! Finite vertex Menger on a prescribed set of allowed vertices. -/

namespace C21.Linkage

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
variable {W A B L R : Finset V} {k : ℕ}

/-- A separation of the induced host, with all first terminals on the left
and all second terminals on the right. Terminals may lie in the separator. -/
structure Cut (G : SimpleGraph V) (W A B L R : Finset V) : Prop where
  cover : L ∪ R = W
  source : A ⊆ L
  target : B ⊆ R
  noCross : ∀ x ∈ L, x ∉ R → ∀ y ∈ R, y ∉ L → ¬G.Adj x y

def CutBound (G : SimpleGraph V) (W A B : Finset V) (k : ℕ) : Prop :=
  ∀ L R, Cut G W A B L R → k ≤ (L ∩ R).card

structure Route (G : SimpleGraph V) where
  start : V
  finish : V
  walk : G.Walk start finish

def Route.visits (p : Route G) (x : V) : Prop := x ∈ p.walk.support

structure Packing (G : SimpleGraph V) (W A B : Finset V) (k : ℕ) where
  route : Fin k → Route G
  source : ∀ i, (route i).start ∈ A
  target : ∀ i, (route i).finish ∈ B
  support : ∀ i x, (route i).visits x → x ∈ W
  exclusive : ∀ i j x, (route i).visits x → (route j).visits x → i = j

private theorem Cut.subsets (h : Cut G W A B L R) : L ⊆ W ∧ R ⊆ W := by
  rw [← h.cover]
  exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩

private theorem Cut.swap (h : Cut G W A B L R) : Cut G W B A R L :=
  ⟨Finset.union_comm _ _ |>.trans h.cover, h.target, h.source,
   fun x hx nx y hy ny e => h.noCross y hy ny x hx nx e.symm⟩

private theorem CutBound.swap (h : CutBound G W A B k) : CutBound G W B A k := by
  intro L R c
  simpa [Finset.inter_comm] using h R L c.swap

private theorem CutBound.cardSource (h : CutBound G W A B k) (a : A ⊆ W) (b : B ⊆ W) :
    k ≤ A.card := by
  simpa [Finset.inter_eq_left.mpr a] using h A W
    ⟨Finset.union_eq_right.mpr a, fun _ h => h,b, fun x hx nx => (nx (a hx)).elim⟩

private theorem CutBound.leftPart (h : CutBound G W A B k) (c : Cut G W A B L R) :
    CutBound G L A (L ∩ R) k := by
  intro X Y d
  have hl := d.subsets.1
  have both : X ∩ (Y ∪ R) = X ∩ Y := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨vx,vr⟩ => ⟨vx,vr.elim id (fun t => d.target (Finset.mem_inter.mpr ⟨hl vx,t⟩))⟩,
      fun ⟨vx,vy⟩ => ⟨vx,Or.inl vy⟩⟩
  rw [← both]
  apply h
  refine ⟨by rw [← Finset.union_assoc,d.cover,c.cover],d.source,
    fun y hy => Finset.mem_union_right _ (c.target hy),?_⟩
  intro x hx nx y hy ny edge
  have xY : x ∉ Y := fun z => nx (Finset.mem_union_left _ z)
  have xR : x ∉ R := fun z => nx (Finset.mem_union_right _ z)
  by_cases yY : y ∈ Y
  · exact d.noCross x hx xY y yY ny edge
  · have yR := (Finset.mem_union.mp hy).resolve_left yY
    exact c.noCross x (hl hx) xR y yR
      (fun yL => (Finset.mem_union.mp (d.cover.symm ▸ yL)).elim ny yY) edge

private theorem CutBound.rightPart (h : CutBound G W A B k) (c : Cut G W A B L R) :
    CutBound G R (L ∩ R) B k := by
  simpa [Finset.inter_comm] using (h.swap.leftPart c.swap).swap

private theorem Cut.restore {E X Y : Finset V} (e : E ⊆ W)
    (d : Cut G (W \ E) (A \ E) (B \ E) X Y) :
    Cut G W A B (X ∪ E) (Y ∪ E) := by
  have cov := d.cover
  refine ⟨?_,?_,?_,?_⟩
  · ext v
    have m := Finset.ext_iff.mp cov v
    simp only [Finset.mem_union,Finset.mem_sdiff] at *
    by_cases hv : v ∈ E
    · exact iff_of_true (Or.inl (Or.inr hv)) (e hv)
    · tauto
  · intro x hx
    by_cases t : x ∈ E
    · exact Finset.mem_union_right _ t
    · exact Finset.mem_union_left _ (d.source (Finset.mem_sdiff.mpr ⟨hx,t⟩))
  · intro x hx
    by_cases t : x ∈ E
    · exact Finset.mem_union_right _ t
    · exact Finset.mem_union_left _ (d.target (Finset.mem_sdiff.mpr ⟨hx,t⟩))
  · intro x hx nx y hy ny
    simp only [Finset.mem_union,not_or] at hx nx hy ny
    exact d.noCross x (hx.resolve_right nx.2) nx.1 y (hy.resolve_right ny.2) ny.1

private theorem inter_restore (X Y E : Finset V) : (X ∪ E) ∩ (Y ∪ E) = (X ∩ Y) ∪ E := by
  ext v
  simp only [Finset.mem_union,Finset.mem_inter]
  tauto

private theorem CutBound.delete (h : CutBound G W A B k) (a : A ⊆ W) (b : B ⊆ W)
    {E : Finset V} (e : E ⊆ W) {t : ℕ} (size : k ≤ t + E.card)
    (safe : k = t + E.card ∨
      ((∃ x ∈ E, x ∉ A) ∧ (∃ y ∈ E, y ∉ B) ∧
        ∀ X Y, Cut G W A B X Y → (X ∩ Y).card = k → X = W ∨ Y = W))
    (loss : t + E.card ≤ k+1) : CutBound G (W \ E) (A \ E) (B \ E) t := by
  intro X Y d
  by_contra small
  let U := X ∪ E
  let T := Y ∪ E
  have c : Cut G W A B U T := d.restore e
  have lower := h U T c
  have upper : (U ∩ T).card ≤ (X ∩ Y).card + E.card := by
    rw [show U ∩ T = (X ∩ Y) ∪ E from inter_restore _ _ _]
    exact Finset.card_union_le _ _
  rcases safe with eq | ⟨⟨x,hx,na⟩,⟨y,hy,nb⟩,trivial⟩
  · omega
  have exactK : (U ∩ T).card = k := by omega
  have includeE : E ⊆ U ∩ T := fun v hv => Finset.mem_inter.mpr
    ⟨Finset.mem_union_right _ hv,Finset.mem_union_right _ hv⟩
  rcases trivial _ _ c exactK with same | same
  · have sub : B ⊆ U ∩ T := fun v hv => Finset.mem_inter.mpr ⟨same ▸ b hv,c.target hv⟩
    have eq := Finset.eq_of_subset_of_card_le sub (exactK ▸ h.swap.cardSource b a)
    exact nb (eq ▸ includeE hy)
  · have sub : A ⊆ U ∩ T := fun v hv => Finset.mem_inter.mpr ⟨c.source hv,same ▸ a hv⟩
    have eq := Finset.eq_of_subset_of_card_le sub (exactK ▸ h.cardSource a b)
    exact na (eq ▸ includeE hx)


omit [DecidableEq V] in
private theorem Packing.mono (P : Packing G W A B k) {W' A' B' : Finset V}
    (w : W ⊆ W') (a : A ⊆ A') (b : B ⊆ B') : Nonempty (Packing G W' A' B' k) :=
  ⟨{ P with source := fun i => a (P.source i), target := fun i => b (P.target i),
            support := fun i x h => w (P.support i x h) }⟩

private theorem Packing.prepend {E : Finset V} (P : Packing G (W \ E) (A \ E) (B \ E) k)
    (p : Route G) (s : p.start ∈ A) (t : p.finish ∈ B)
    (small : ∀ x, p.visits x → x ∈ E) (allowed : E ⊆ W) :
    Nonempty (Packing G W A B (k+1)) := by
  refine ⟨⟨Fin.cons p P.route, ?_, ?_, ?_, ?_⟩⟩
  · exact Fin.cases s (fun i => (Finset.mem_sdiff.mp (P.source i)).1)
  · exact Fin.cases t (fun i => (Finset.mem_sdiff.mp (P.target i)).1)
  · exact Fin.cases (fun x h => allowed (small x h))
      (fun i x h => (Finset.mem_sdiff.mp (P.support i x h)).1)
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun _ _ _ => rfl
    · exact fun x h l => ((Finset.mem_sdiff.mp (P.support j x l)).2 (small x h)).elim
    · exact fun x h l => ((Finset.mem_sdiff.mp (P.support i x h)).2 (small x l)).elim
    · exact fun x h l => congrArg Fin.succ (P.exclusive i j x h l)

private theorem endpointCoverage {S : Finset V} {f : Fin k → V}
    (inj : Function.Injective f) (mem : ∀ i, f i ∈ S) (card : S.card = k) :
    ∀ x ∈ S, ∃ i, f i = x := by
  classical
  let used := Finset.univ.image f
  have sub : used ⊆ S := by
    intro x h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact mem i
  have count : used.card = k := by simp [used,Finset.card_image_of_injective _ inj]
  have same := Finset.eq_of_subset_of_card_le sub (by omega)
  intro x hx
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp (show x ∈ used from same ▸ hx)
  exact ⟨i,e⟩

private def Route.join (p q : Route G) (e : p.finish = q.start) : Route G :=
  ⟨p.start,q.finish,p.walk.append (e.symm ▸ q.walk)⟩

omit [DecidableEq V] in
private theorem Route.visits_join (p q : Route G) (e : p.finish = q.start) (x : V) :
    (p.join q e).visits x ↔ p.visits x ∨ q.visits x := by
  obtain ⟨a,b,w⟩ := p
  obtain ⟨c,d,v⟩ := q
  change b = c at e
  subst c
  exact SimpleGraph.Walk.mem_support_append_iff _ _

theorem Packing.start_covers (P : Packing G W A B k) (card : A.card = k) :
    ∀ x ∈ A, ∃ i, (P.route i).start = x := by
  apply endpointCoverage _ P.source card
  intro i j same
  change (P.route i).start = (P.route j).start at same
  exact P.exclusive i j _ (P.route i).walk.start_mem_support
    (same ▸ (P.route j).walk.start_mem_support)

theorem Packing.finish_covers (P : Packing G W A B k) (card : B.card = k) :
    ∀ x ∈ B, ∃ i, (P.route i).finish = x := by
  apply endpointCoverage _ P.target card
  intro i j same
  change (P.route i).finish = (P.route j).finish at same
  exact P.exclusive i j _ (P.route i).walk.end_mem_support
    (same ▸ (P.route j).walk.end_mem_support)

private theorem joinPackings (c : Cut G W A B L R) (order : (L ∩ R).card = k)
    (P : Packing G L A (L ∩ R) k) (Q : Packing G R (L ∩ R) B k) :
    Nonempty (Packing G W A B k) := by
  classical
  choose f hf using fun i => Q.start_covers order _ (P.target i)
  let p := P.route
  let q := Q.route
  have aligned (i) : (p i).finish = (q (f i)).start := (hf i).symm
  have inj : Function.Injective f := by
    intro i j eq
    have same := (aligned i).trans ((congrArg (fun l => (q l).start) eq).trans (aligned j).symm)
    exact P.exclusive i j _ (p i).walk.end_mem_support (same ▸ (p j).walk.end_mem_support)
  have mixed (i j x) (hi : (p i).visits x) (hj : (q (f j)).visits x) : i = j := by
    have mem := Finset.mem_inter.mpr ⟨P.support i x hi,Q.support _ x hj⟩
    obtain ⟨l,e⟩ := P.finish_covers order x mem
    have il := P.exclusive i l x hi (e ▸ (p l).walk.end_mem_support)
    subst l
    have eq : (q (f i)).start = x := (aligned i).symm.trans e
    exact inj (Q.exclusive _ _ x (eq ▸ (q (f i)).walk.start_mem_support) hj)
  refine ⟨⟨fun i => (p i).join (q (f i)) (aligned i), P.source, fun i => Q.target (f i),?_,?_⟩⟩
  · intro i x h
    rcases (Route.visits_join _ _ _ _).mp h with h | h
    · exact c.subsets.1 (P.support i x h)
    · exact c.subsets.2 (Q.support _ x h)
  · intro i j x hx hy
    rcases (Route.visits_join _ _ _ _).mp hx with l | r <;>
      rcases (Route.visits_join _ _ _ _).mp hy with l' | r'
    · exact P.exclusive i j x l l'
    · exact mixed i j x l r'
    · exact (mixed j i x l' r).symm
    · exact inj (Q.exclusive _ _ x r r')

/-- Finite vertex Menger in an induced host. Every separation carrying
the two prescribed terminal sets on its respective closed sides has order
at least k. Then k mutually vertex-disjoint walks join the terminal sets
using only vertices of W. -/
theorem menger (G : SimpleGraph V) (W A B : Finset V) (k : ℕ)
    (a : A ⊆ W) (b : B ⊆ W) (h : CutBound G W A B k) : Nonempty (Packing G W A B k) := by
  classical
  by_cases tight : ∃ L R, Cut G W A B L R ∧ (L ∩ R).card = k ∧ L ≠ W ∧ R ≠ W
  · obtain ⟨L,R,c,card,left,right⟩ := tight
    have smallerL := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨c.subsets.1,left⟩)
    have smallerR := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨c.subsets.2,right⟩)
    obtain ⟨P⟩ := menger G L A (L ∩ R) k c.source Finset.inter_subset_left (h.leftPart c)
    obtain ⟨Q⟩ := menger G R (L ∩ R) B k Finset.inter_subset_right c.target (h.rightPart c)
    exact joinPackings c card P Q
  have trivial : ∀ L R, Cut G W A B L R → (L ∩ R).card = k → L = W ∨ R = W := by
    intro L R c card
    by_contra! neg
    exact tight ⟨L,R,c,card,neg⟩
  cases k with
  | zero => exact ⟨⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩⟩
  | succ j =>
    have decrease {E : Finset V} (e : E.Nonempty) (allowed : E ⊆ W) :
        (W \ E).card < W.card := by
      obtain ⟨v,hv⟩ := e
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun eq =>
        (Finset.mem_sdiff.mp (show v ∈ W \ E from by rw [eq]; exact allowed hv)).2 hv⟩)
    have restrict {X E : Finset V} (sub : X ⊆ W) : X \ E ⊆ W \ E := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩
    by_cases overlap : ∃ v, v ∈ A ∧ v ∈ B
    · obtain ⟨v,va,vb⟩ := overlap
      have allowed : {v} ⊆ W := Finset.singleton_subset_iff.mpr (a va)
      have smaller := decrease (Finset.singleton_nonempty v) allowed
      have bound := h.delete a b allowed (t := j) (by simp)
        (.inl (by simp)) (by simp)
      obtain ⟨P⟩ := menger G _ _ _ j (restrict a) (restrict b) bound
      exact P.prepend ⟨v,v,.nil⟩ va vb (fun x hx => Finset.mem_singleton.mpr
        (SimpleGraph.Walk.mem_support_nil_iff.mp hx)) allowed
    by_cases unused : ∃ v ∈ W, v ∉ A ∧ v ∉ B
    · obtain ⟨v,vW,na,nb⟩ := unused
      have allowed : {v} ⊆ W := Finset.singleton_subset_iff.mpr vW
      have smaller := decrease (Finset.singleton_nonempty v) allowed
      have bound := h.delete a b allowed (t := j+1) (by simp)
        (.inr ⟨⟨v,Finset.mem_singleton_self _,na⟩,⟨v,Finset.mem_singleton_self _,nb⟩,trivial⟩)
        (by simp)
      obtain ⟨P⟩ := menger G _ _ _ (j+1) (restrict a) (restrict b) bound
      exact P.mono Finset.sdiff_subset Finset.sdiff_subset Finset.sdiff_subset
    have edge : ∃ x ∈ A, ∃ y ∈ B, G.Adj x y := by
      apply Classical.byContradiction
      intro hnone
      have cover : A ∪ B = W := by
        ext v
        constructor
        · intro hv
          exact (Finset.mem_union.mp hv).elim (fun ha => a ha) (fun hb => b hb)
        · intro vw
          apply Classical.byContradiction
          intro nope
          simp only [Finset.mem_union,not_or] at nope
          exact unused ⟨v,vw,nope⟩
      have lower := h A B ⟨cover,fun _ t => t,fun _ t => t,
        fun x hx _ y hy _ e => hnone ⟨x,hx,y,hy,e⟩⟩
      have empty : A ∩ B = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr
        (fun v hv => overlap ⟨v,Finset.mem_inter.mp hv⟩)
      simp [empty] at lower
    obtain ⟨v,va,w,wb,vw⟩ := edge
    let E : Finset V := {v,w}
    have ve : v ∈ E := Finset.mem_insert_self _ _
    have we : w ∈ E := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have allowed : E ⊆ W := Finset.insert_subset_iff.mpr ⟨a va,Finset.singleton_subset_iff.mpr (b wb)⟩
    have smaller := decrease ⟨v,ve⟩ allowed
    have card : E.card = 2 := by simp [E,vw.ne]
    have bound := h.delete a b allowed (t := j) (by omega)
      (.inr ⟨⟨w,we,fun t => overlap ⟨w,t,wb⟩⟩,⟨v,ve,fun t => overlap ⟨v,va,t⟩⟩,trivial⟩)
      (by omega)
    obtain ⟨P⟩ := menger G _ _ _ j (restrict a) (restrict b) bound
    exact P.prepend ⟨v,w,.cons vw .nil⟩ va wb (by
      intro x hx
      simpa [Route.visits,E] using hx) allowed
termination_by W.card

/-- A path meets each terminal set only at its corresponding endpoint. -/
structure Trimmed (p : Route G) (A B : Finset V) : Prop where
  simple : p.walk.IsPath
  first : ∀ x, p.visits x → x ∈ A → x = p.start
  last : ∀ x, p.visits x → x ∈ B → x = p.finish

private theorem trim (p : Route G) (a : p.start ∈ A) (b : p.finish ∈ B) :
    ∃ q : Route G, q.start ∈ A ∧ q.finish ∈ B ∧
      (∀ x, q.visits x → p.visits x) ∧ Trimmed q A B := by
  classical
  let candidate (n : ℕ) := ∃ q : Route G, q.walk.length = n ∧ q.start ∈ A ∧ q.finish ∈ B ∧
    ∀ x, q.visits x → p.visits x
  have existsRoute : ∃ n, candidate n := ⟨_,p,rfl,a,b,fun _ hx => hx⟩
  obtain ⟨q,size,qa,qb,sub⟩ := Nat.find_spec existsRoute
  have least (r : Route G) (ra : r.start ∈ A) (rb : r.finish ∈ B)
      (contained : ∀ x, r.visits x → q.visits x) : q.walk.length ≤ r.walk.length := by
    rw [size]
    exact Nat.find_min' existsRoute (show candidate r.walk.length from
      ⟨r,rfl,ra,rb,fun x hx => sub x (contained x hx)⟩)
  refine ⟨q,qa,qb,sub,?_,?_,?_⟩
  · have le := least ⟨_,_,q.walk.bypass⟩ qa qb (fun _ h => q.walk.support_bypass_subset h)
    exact (q.walk.bypass_eq_self_of_length_le le) ▸ q.walk.bypass_isPath
  · intro x hx xa
    by_contra ne
    have hx' : x ∈ q.walk.reverse.support := by simpa [SimpleGraph.Walk.support_reverse] using hx
    let w := q.walk.reverse.takeUntil x hx'
    have le := least ⟨_,_,w.reverse⟩ xa qb (by
      intro y hy
      have before : y ∈ w.support := by
        simpa [Route.visits,SimpleGraph.Walk.support_reverse] using hy
      have mem := q.walk.reverse.support_takeUntil_subset hx' before
      simpa [SimpleGraph.Walk.support_reverse] using mem)
    have short := q.walk.reverse.length_takeUntil_lt hx' ne
    change q.walk.length ≤ w.reverse.length at le
    change w.length < q.walk.reverse.length at short
    simp only [SimpleGraph.Walk.length_reverse] at le short
    omega
  · intro x hx xb
    by_contra ne
    have le := least ⟨_,_,q.walk.takeUntil x hx⟩ qa xb
      (fun _ h => q.walk.support_takeUntil_subset hx h)
    exact (Nat.not_lt_of_le le) (q.walk.length_takeUntil_lt hx ne)

/-- Vertex-disjoint simple paths, with no internal vertex in either terminal set. -/
theorem menger_paths (G : SimpleGraph V) (W A B : Finset V) (k : ℕ)
    (a : A ⊆ W) (b : B ⊆ W) (h : CutBound G W A B k) :
    ∃ P : Packing G W A B k, ∀ i, Trimmed (P.route i) A B := by
  classical
  obtain ⟨P⟩ := menger G W A B k a b h
  choose q qa qb sub tr using fun i => trim (P.route i) (P.source i) (P.target i)
  exact ⟨⟨q,qa,qb,fun i x hx => P.support i x (sub i x hx),
    fun i j x hx hy => P.exclusive i j x (sub i x hx) (sub j x hy)⟩,tr⟩


omit [DecidableEq V] in
theorem walkWithin {x y : V} (p : G.Walk x y) :
    ∀ z ∈ p.support, Within G (fun v => v ∈ p.support) x z := by
  induction p with
  | nil =>
    intro z hz
    obtain rfl := SimpleGraph.Walk.mem_support_nil_iff.mp hz
    exact .refl (SimpleGraph.Walk.start_mem_support _)
  | cons e p ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons] at *
    rcases List.mem_cons.mp hz with rfl | h
    · exact .refl (List.mem_cons_self)
    · exact ((Within.refl List.mem_cons_self).step e (List.mem_cons_of_mem _ p.start_mem_support)).trans
        ((ih z h).mono (fun _ t => List.mem_cons_of_mem _ t))

omit [DecidableEq V] in
theorem halfPath {x y : V} (p : G.Walk x y) (xy : x ≠ y) (simple : p.IsPath) :
    G.Adj p.penultimate y ∧ ∀ z ∈ p.dropLast.support, z ∈ p.support ∧ z ≠ y := by
  have adj := p.adj_penultimate (fun he => xy he.eq)
  have supp := congrArg SimpleGraph.Walk.support (p.concat_dropLast adj)
  rw [SimpleGraph.Walk.support_concat] at supp
  rw [List.concat_eq_append] at supp
  have nd := simple.support_nodup
  rw [← supp] at nd
  have dis := List.nodup_append.mp nd
  refine ⟨adj,?_⟩
  intro z hz
  exact ⟨supp ▸ List.mem_append_left _ hz,fun eq => dis.2.2 hz (List.mem_singleton.mpr eq)⟩

end C21.Linkage
