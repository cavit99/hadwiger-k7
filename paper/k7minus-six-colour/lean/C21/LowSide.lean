import C21.Linkage
import C21.LocalRooted
import C21.SixConnectivity
import C21.Quotient

/-! The low-density shore of a five-separation. -/

namespace C21.Graph.LowSide

open Finset RootedSeparation FragmentEnd

variable {G : Graph}

/-- Summing degree and exterior degree over a vertex set counts each
incident edge twice. -/
theorem double_incident (G : Graph) (A : Finset (Fin G.n)) :
    (∑ v ∈ A, (G.deg v + (G.neighbours v \ A).card)) = 2 * G.incident A := by
  classical
  let J : SimpleGraph (Fin G.n) :=
    { Adj := fun u v => G.graph.Adj u v ∧ (u ∈ A ∨ v ∈ A)
      symm := by rintro u v ⟨h,q⟩; exact ⟨h.symm,q.symm⟩
      loopless := by intro v h; exact h.1.ne rfl }
  have edges : J.edgeFinset = incidentEdges G.graph A := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset,mem_incidentEdges]
      change (_ ∧ (x ∈ A ∨ y ∈ A)) ↔ (_ ∧ _)
      simp only [Sym2.mem_iff]
      constructor
      · rintro ⟨h,hx|hy⟩
        · exact ⟨h,x,hx,.inl rfl⟩
        · exact ⟨h,y,hy,.inr rfl⟩
      · rintro ⟨h,v,hv,rfl|rfl⟩
        · exact ⟨h,.inl hv⟩
        · exact ⟨h,.inr hv⟩
  have inside (v) (hv : v ∈ A) : J.degree v = G.deg v := by
    change J.degree v = G.graph.degree v
    simp only [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset,J,hv]
  have outside (w) (hw : w ∈ Aᶜ) : J.degree w = (A.filter (G.graph.Adj w)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset,J,Finset.mem_compl.mp hw,and_comm]
  have flip (v) (w) : (if G.graph.Adj w v then 1 else 0 : ℕ) =
      (if G.graph.Adj v w then 1 else 0) := by rw [G.graph.adj_comm]
  have cross : (∑ w ∈ Aᶜ, (A.filter (G.graph.Adj w)).card) =
      ∑ v ∈ A, (G.neighbours v \ A).card := by
    calc
      _ = ∑ w ∈ Aᶜ, ∑ v ∈ A, if G.graph.Adj w v then 1 else 0 := by simp
      _ = ∑ v ∈ A, ∑ w ∈ Aᶜ, if G.graph.Adj v w then 1 else 0 := by
        rw [Finset.sum_comm]; simp_rw [flip]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        simp only [Finset.sum_boole]
        apply congrArg Finset.card
        ext w
        simp [mem_neighbours,and_comm]
  have count := J.sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_add_sum_compl A,Finset.sum_congr rfl inside,Finset.sum_congr rfl outside,cross,edges] at count
  simpa only [Finset.sum_add_distrib] using count

/-- Any nonempty low shore with interior minimum degree six contains a
vertex with degree plus exterior degree at most eight. -/
theorem low_vertex (G : Graph) (A : Finset (Fin G.n)) (nonempty : A.Nonempty)
    (low : density G A ≤ 1) (degree : ∀ v ∈ A, 6 ≤ G.deg v) :
    ∃ v ∈ A, G.deg v + (G.neighbours v \ A).card ≤ 8 := by
  classical
  have sum := double_incident G A
  unfold density at low
  by_contra! high
  have nine : A.card * 9 ≤ 2 * G.incident A := by
    rw [← sum]
    simpa using Finset.sum_le_sum (s := A) (f := fun _ => 9) (g := fun v =>
      G.deg v + (G.neighbours v \ A).card) (fun i hi => Nat.succ_le_of_lt (high i hi))
  have small : A.card ≤ 2 := by omega
  have enough (v) (hv : v ∈ A) : 11 ≤ G.deg v + (G.neighbours v \ A).card := by
    have sub : G.neighbours v ∩ A ⊆ A.erase v := by
      intro w hw
      obtain ⟨hn,ha⟩ := Finset.mem_inter.mp hw
      exact Finset.mem_erase.mpr ⟨((mem_neighbours _ _ _).mp hn).ne.symm,ha⟩
    have bound := Finset.card_le_card sub
    have erase := Finset.card_erase_add_one hv
    have split := Finset.card_sdiff_add_card_inter (G.neighbours v) A
    rw [card_neighbours] at split
    have := degree v hv
    omega
  have eleven : A.card * 11 ≤ 2 * G.incident A := by
    rw [← sum]
    simpa using Finset.sum_le_sum (s := A) (f := fun _ => 11) (g := fun v =>
      G.deg v + (G.neighbours v \ A).card) enough
  have pos := Finset.card_pos.mpr nonempty
  omega

/-- A two- or three-vertex shore with all degrees at least six has density
at least three. -/
theorem small_heavy (A : Finset (Fin G.n)) (degree : ∀ v ∈ A, 6 ≤ G.deg v)
    (size : A.card = 2 ∨ A.card = 3) : 3 ≤ density G A := by
  classical
  have sum := double_incident G A
  have estimate (v) (hv : v ∈ A) : 13 - A.card ≤ G.deg v + (G.neighbours v \ A).card := by
    have sub : G.neighbours v ∩ A ⊆ A.erase v := by
      intro w hw
      obtain ⟨hn,ha⟩ := Finset.mem_inter.mp hw
      exact Finset.mem_erase.mpr ⟨((mem_neighbours _ _ _).mp hn).ne.symm,ha⟩
    have bound := Finset.card_le_card sub
    have erase := Finset.card_erase_add_one hv
    have split := Finset.card_sdiff_add_card_inter (G.neighbours v) A
    rw [card_neighbours] at split
    have := degree v hv
    omega
  have lower : A.card * (13 - A.card) ≤ 2 * G.incident A := by
    rw [← sum]
    simpa using Finset.sum_le_sum (s := A) (f := fun _ => 13 - A.card) (g := fun v =>
      G.deg v + (G.neighbours v \ A).card) estimate
  unfold density
  rcases size with h|h <;> rw [h] at lower ⊢ <;> omega

/-- All neighbours of an interior vertex lie in the closed side. -/
private theorem closed_side {A : Finset (Fin G.n)} {v w : Fin G.n}
    (hv : v ∈ A) (vw : G.graph.Adj v w) : w ∈ A ∪ G.boundary A := by
  by_cases ha : w ∈ A
  · exact Finset.mem_union_left _ ha
  · exact Finset.mem_union_right _ ((mem_vertexBoundary _ _ _).mpr ⟨ha,v,hv,vw⟩)

/-- Every separator in the punctured closed side separating the five roots
from the neighbourhood of an interior vertex has size at least five. -/
theorem fanCut {A : Finset (Fin G.n)} (five : KConnected 5 G)
    (proper : ProperFiveFragment G A) {v : Fin G.n} (hv : v ∈ A)
    (L R : Finset (Fin G.n)) (cover : L ∪ R = (A ∪ G.boundary A).erase v)
    (left : G.boundary A ⊆ L) (right : G.neighbours v ⊆ R)
    (nocross : ∀ x ∈ L \ R, ∀ y ∈ R \ L, ¬G.graph.Adj x y) :
    5 ≤ (L ∩ R).card := by
  classical
  let U := insert v (R \ L)
  have sub : U ⊆ A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact hv
    obtain ⟨xr,xl⟩ := Finset.mem_sdiff.mp h
    have inside := Finset.mem_erase.mp (cover ▸ Finset.mem_union_right L xr)
    exact (Finset.mem_union.mp inside.2).resolve_right (fun hx => xl (left hx))
  obtain ⟨B,nonempty,sep⟩ := proper.2.2
  have sepU : G.Separated U B := ⟨sep.1.mono_left sub,fun x hx => sep.2 x (sub hx)⟩
  have conn := five.2 U B ⟨v,Finset.mem_insert_self _ _⟩ nonempty sepU
  apply conn.trans (Finset.card_le_card ?_)
  intro w hw
  obtain ⟨wu,x,hx,e⟩ := (mem_vertexBoundary _ _ _).mp hw
  have wv : w ≠ v := fun eq => wu (eq ▸ Finset.mem_insert_self _ _)
  have wc : w ∈ L ∪ R := cover.symm ▸ Finset.mem_erase.mpr ⟨wv,closed_side (sub hx) e⟩
  have wr : w ∈ R := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact right ((mem_neighbours _ _ _).mpr e)
    · by_contra outside
      exact nocross w (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp wc).resolve_right outside,outside⟩)
        x hx e.symm
  exact Finset.mem_inter.mpr ⟨by by_contra h; exact wu (Finset.mem_insert_of_mem
    (Finset.mem_sdiff.mpr ⟨wr,h⟩)),wr⟩

/-- Assemble two helpers at a vertex and a connected set in its neighbourhood.
The sole permitted omission is the vertex's contact with root bag `c`. -/
private theorem twoHelpers (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)) (v : Fin G.n)
    (C : Finset (Fin G.n)) (c : Fin 5) (B : Fin 5 → Fin G.n → Prop)
    (rooted : ∀ i, B i (r i)) (exclusive : ∀ {i j x}, B i x → B j x → i = j)
    (connected : ∀ {i x y}, B i x → B i y → Within G.graph (B i) x y)
    (bs : ∀ i x, B i x → x ∈ A ∨ x ∈ rootSet r)
    (vs : v ∈ A) (cs : C ⊆ A)
    (bv : ∀ i, ¬B i v) (bc : ∀ i x, B i x → x ∉ C) (vc : v ∉ C)
    (cc : ∀ x ∈ C, ∀ y ∈ C, Within G.graph (· ∈ C) x y)
    (vr : ∀ i, i ≠ c → ∃ x, B i x ∧ G.graph.Adj x v)
    (cr : ∀ i, ∃ x y, B i x ∧ y ∈ C ∧ G.graph.Adj x y)
    (edge : ∃ x ∈ C, G.graph.Adj v x) :
    Nonempty (RootedModel (helperGraph (rootSlot c) 5) G r A rootSlot) := by
  classical
  let bag (i : Fin 7) (x : Fin G.n) := if h : i.val < 5 then B ⟨i.val,h⟩ x
    else if i = 5 then x = v else x ∈ C
  have rb (j : Fin 5) (x) : bag (rootSlot j) x ↔ B j x := by simp [bag,rootSlot,j.isLt]
  have vb (x) : bag 5 x ↔ x = v := by simp [bag,show ¬(5 : Fin 7).val < 5 by decide]
  have cb (x) : bag 6 x ↔ x ∈ C := by simp [bag,show ¬(6 : Fin 7).val < 5 by decide]
  have cases7 (i : Fin 7) : (∃ j, i = rootSlot j) ∨ i = 5 ∨ i = 6 := by
    by_cases h : i.val < 5
    · exact .inl ⟨⟨_,h⟩,rfl⟩
    · right
      have hi := i.isLt
      rcases (show i.val = 5 ∨ i.val = 6 by omega) with e|e
      · exact .inl (Fin.ext e)
      · exact .inr (Fin.ext e)
  obtain ⟨w,wC,vw⟩ := edge
  let contact (i j : Fin 7) := ∃ x y, bag i x ∧ bag j y ∧ G.graph.Adj x y
  have flip {i j} (h : contact i j) : contact j i := by
    obtain ⟨x,y,hx,hy,e⟩ := h
    exact ⟨y,x,hy,hx,e.symm⟩
  have rootV (j : Fin 5) (h : (helperGraph (rootSlot c) 5).Adj (rootSlot j) 5) :
      contact (rootSlot j) 5 := by
    have ne : j ≠ c := fun eq => h.1.2 (.inl ⟨congrArg rootSlot eq,rfl⟩)
    obtain ⟨x,hx,e⟩ := vr j ne
    exact ⟨x,v,(rb _ _).mpr hx,(vb _).mpr rfl,e⟩
  have rootC (j : Fin 5) : contact (rootSlot j) 6 := by
    obtain ⟨x,y,hx,hy,e⟩ := cr j
    exact ⟨x,y,(rb _ _).mpr hx,(cb _).mpr hy,e⟩
  have aux : contact 5 6 := ⟨v,w,(vb _).mpr rfl,(cb _).mpr wC,vw⟩
  refine ⟨{ toModel := { bag := bag, inhabited := ?_, exclusive := ?_, connected := ?_, contact := ?_ }
            rooted := fun i => (rb _ _).mpr (rooted i)
            support := ?_ }⟩
  · intro i
    rcases cases7 i with ⟨j,rfl⟩|rfl|rfl
    · exact ⟨r j,(rb _ _).mpr (rooted j)⟩
    · exact ⟨v,(vb _).mpr rfl⟩
    · exact ⟨w,(cb _).mpr wC⟩
  · intro i j x hx hy
    rcases cases7 i with ⟨i,rfl⟩|rfl|rfl <;> rcases cases7 j with ⟨j,rfl⟩|rfl|rfl
    · exact congrArg rootSlot (exclusive ((rb _ _).mp hx) ((rb _ _).mp hy))
    · exact (bv i ((vb _).mp hy ▸ (rb _ _).mp hx)).elim
    · exact (bc i _ ((rb _ _).mp hx) ((cb _).mp hy)).elim
    · exact (bv j ((vb _).mp hx ▸ (rb _ _).mp hy)).elim
    · rfl
    · exact (vc ((vb _).mp hx ▸ (cb _).mp hy)).elim
    · exact (bc j _ ((rb _ _).mp hy) ((cb _).mp hx)).elim
    · exact (vc ((vb _).mp hy ▸ (cb _).mp hx)).elim
    · rfl
  · intro i x y hx hy
    rcases cases7 i with ⟨j,rfl⟩|rfl|rfl
    · exact (connected ((rb _ _).mp hx) ((rb _ _).mp hy)).mono (fun _ => (rb _ _).mpr)
    · exact (((vb _).mp hx).trans ((vb _).mp hy).symm) ▸ Within.refl hx
    · exact (cc _ ((cb _).mp hx) _ ((cb _).mp hy)).mono (fun _ => (cb _).mpr)
  · intro i j e
    rcases cases7 i with ⟨i,rfl⟩|rfl|rfl <;> rcases cases7 j with ⟨j,rfl⟩|rfl|rfl
    · have h := e.2
      change 5 ≤ i.val ∨ 5 ≤ j.val at h
      omega
    · exact rootV i e
    · exact rootC i
    · exact flip (rootV j e.symm)
    · exact (e.ne rfl).elim
    · exact aux
    · exact flip (rootC j)
    · exact flip aux
    · exact (e.ne rfl).elim
  · intro i x hx
    rcases cases7 i with ⟨j,rfl⟩|rfl|rfl
    · exact bs _ _ ((rb _ _).mp hx)
    · exact .inl ((vb _).mp hx ▸ vs)
    · exact .inl (cs ((cb _).mp hx))

/-- Five internally trimmed paths from the boundary to the neighbourhood,
together with the local rooted star, give the two helpers. -/
theorem helpersAt (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n))
    (labels : G.boundary A = rootSet r) (proper : ProperFiveFragment G A)
    (five : KConnected 5 G) (v : Fin G.n) (hv : v ∈ A)
    (slack : G.deg v + (G.neighbours v \ A).card ≤ 8)
    (tri : ∀ u, G.graph.Adj v u → 4 ≤ G.trianglesOn v u) :
    ∃ c : Fin 5, Nonempty (RootedModel (helperGraph (rootSlot c) 5) G r A rootSlot) := by
  classical
  let S := rootSet r
  let N := G.neighbours v
  let X := N \ A
  let W := (A ∪ S).erase v
  have smem (i : Fin 5) : r i ∈ S := (mem_roots _ _).mpr ⟨i,rfl⟩
  have sEq : G.boundary A = S := labels
  have sa {x} (h : x ∈ S) : x ∉ A := by
    have h' : x ∈ G.boundary A := by rwa [sEq]
    exact ((mem_vertexBoundary G.graph A x).mp h').1
  have ns : ∀ {x}, x ∈ X → x ∈ S := by
    intro x hx
    obtain ⟨hn,ha⟩ := Finset.mem_sdiff.mp hx
    exact sEq ▸ (mem_vertexBoundary G.graph A x).mpr ⟨ha,v,hv,(mem_neighbours _ _ _).mp hn⟩
  have nw : N ⊆ W := by
    intro x hx
    have adj := (mem_neighbours _ _ _).mp hx
    exact Finset.mem_erase.mpr ⟨adj.ne.symm,by simpa [labels,S] using closed_side hv adj⟩
  obtain ⟨P,tr⟩ := Linkage.menger_paths G.graph W S N 5
    (fun x hx => Finset.mem_erase.mpr ⟨fun h => sa hx (h ▸ hv),Finset.mem_union_right _ hx⟩) nw (by
      intro L R cut
      apply fanCut five proper hv L R (by simpa [W,S,← labels] using cut.cover)
        (by simpa [labels,S] using cut.source) cut.target
      intro x hx y hy
      exact cut.noCross _ (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
        _ (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2)
  choose index start using fun i => P.start_covers (roots_card r) (r i) (smem i)
  let p (i : Fin 5) := P.route (index i)
  have idx : Function.Injective index := by
    intro i j h
    exact r.injective ((start i).symm.trans ((congrArg (fun a => (P.route a).start) h).trans (start j)))
  let t : Fin 5 ↪ Fin G.n :=
    ⟨fun i => (p i).finish,by
      intro i j e
      change (p i).finish = (p j).finish at e
      apply idx (P.exclusive _ _ _ (p i).walk.end_mem_support ?_)
      change (p i).finish ∈ (p j).walk.support
      rw [e]; exact (p j).walk.end_mem_support⟩
  let Z := rootSet t
  have tz (i) : t i ∈ Z := (mem_roots _ _).mpr ⟨i,rfl⟩
  have tN (i) : t i ∈ N := P.target _
  have zN : Z ⊆ N := fun x hx => (mem_roots _ _).mp hx |>.elim fun i eq => eq ▸ tN i
  have xZ : X ⊆ Z := by
    intro x hx
    obtain ⟨i,eq⟩ := (mem_roots _ _).mp (ns hx)
    have sx : (p i).start = x := (start i).trans eq
    have visit : (p i).visits x := sx ▸ (p i).walk.start_mem_support
    exact (mem_roots _ _).mpr ⟨i,((tr _).last x visit (Finset.mem_sdiff.mp hx).1).symm⟩
  have many (u) (hu : u ∈ N) : 4 ≤ (N.filter (G.graph.Adj u)).card := by
    have eq : N.filter (G.graph.Adj u) =
        Finset.univ.filter (fun x => G.graph.Adj v x ∧ G.graph.Adj u x) := by
      ext x; simp [N,mem_neighbours]
    rw [eq]
    exact tri u ((mem_neighbours _ _ _).mp hu)
  have cardZ : Z.card = 5 := roots_card _
  obtain ⟨z,hz,cc,cr⟩ := LocalRooted.rootedStarOfOutsideDegrees G.graph N Z X zN xZ (by
    rw [cardZ]; change (G.neighbours v).card + _ < _
    rw [card_neighbours]; change G.deg v + (G.neighbours v \ A).card < 10; omega)
    (fun u hu _ => by rw [cardZ]; have := many u hu; omega) (by
      intro x hx
      have adj := many x (Finset.mem_sdiff.mp hx).1
      let F := N.filter (G.graph.Adj x)
      have eq : (N \ X).filter (G.graph.Adj x) = F \ X := by
        ext y; simp [F,and_assoc,and_comm,and_left_comm]
      have sub : F ∩ X ⊆ X.erase x := by
        intro y hy
        obtain ⟨yf,yx⟩ := Finset.mem_inter.mp hy
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp yf).2.ne.symm,yx⟩
      have count := Finset.card_sdiff_add_card_inter F X
      have cut := Finset.card_le_card sub
      have erase := Finset.card_erase_add_one hx
      change 4 ≤ F.card at adj
      rw [eq,cardZ]; omega)
  obtain ⟨zz,zx⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨c,tc⟩ := (mem_roots _ _).mp zz
  let C := insert z (N \ Z)
  have inN : C ⊆ N := Finset.insert_subset_iff.mpr ⟨zN zz,Finset.sdiff_subset⟩
  have inA : C ⊆ A := by
    intro x hx
    apply Classical.byContradiction
    intro ha
    have xx : x ∈ X := Finset.mem_sdiff.mpr ⟨inN hx,ha⟩
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact zx xx
    · exact (Finset.mem_sdiff.mp h).2 (xZ xx)
  have zc : z ∈ C := Finset.mem_insert_self _ _
  have st : (p c).start ≠ (p c).finish := by
    intro h
    exact sa (smem c) ((start c) ▸ (h.trans tc).symm ▸ inA zc)
  obtain ⟨pen,pre⟩ := Linkage.halfPath (p c).walk st (tr _).simple
  let B (i : Fin 5) (x : Fin G.n) :=
    if i = c then x ∈ (p c).walk.dropLast.support else (p i).visits x
  have bs (i x) (h : B i x) : (p i).visits x := by
    by_cases hi : i = c
    · subst i; exact (pre x (by simpa [B] using h)).1
    · simpa [B,hi] using h
  have bc (i x) (h : B i x) : x ∉ C := by
    intro hx
    have endpt : x = t i := (tr _).last _ (bs i x h) (inN hx)
    rcases Finset.mem_insert.mp hx with eq|outside
    · have htc := (endpt.symm.trans eq).trans tc.symm
      obtain rfl : i = c := t.injective htc
      exact (pre x (by simpa [B] using h)).2 endpt
    · exact (Finset.mem_sdiff.mp outside).2 (endpt ▸ tz i)
  have endB (i) (ne : i ≠ c) : B i (t i) := by
    simp [B,ne,t,Linkage.Route.visits]
  refine ⟨c,twoHelpers r A v C c B ?_ ?_ ?_ ?_ hv inA ?_ bc ?_ cc ?_ ?_ ?_⟩
  · intro i
    by_cases hi : i = c
    · subst i
      simp [B,← start c,p]
    · simp [B,hi,← start i,p,Linkage.Route.visits]
  · intro i j x h k
    exact idx (P.exclusive _ _ x (bs _ _ h) (bs _ _ k))
  · intro i x y hx hy
    by_cases hi : i = c
    · subst i
      have walk := Linkage.walkWithin (p c).walk.dropLast
      exact ((walk _ (by simpa [B] using hx)).reverse.trans (walk _ (by simpa [B] using hy))).mono
        fun _ h => by simpa [B] using h
    · have walk := Linkage.walkWithin (p i).walk
      exact ((walk _ (bs _ _ hx)).reverse.trans (walk _ (bs _ _ hy))).mono
        fun _ h => by simpa [B,hi,Linkage.Route.visits] using h
  · intro i x hx
    exact Finset.mem_union.mp (Finset.mem_erase.mp (P.support _ x (bs i x hx))).2
  · intro i h
    exact (Finset.mem_erase.mp (P.support _ _ (bs i _ h))).1 rfl
  · exact fun h => G.graph.loopless _ ((mem_neighbours _ _ _).mp (inN h))
  · intro i ne
    exact ⟨t i,endB i ne,((mem_neighbours _ _ _).mp (tN i)).symm⟩
  · intro i
    by_cases hi : i = c
    · subst i
      exact ⟨(p c).walk.penultimate,z,by simp [B],zc,tc ▸ pen⟩
    · obtain ⟨w,hw,e⟩ := cr (t i) (tz i) (fun h => hi (t.injective (h.trans tc.symm)))
      exact ⟨t i,w,endB i hi,hw,e.symm⟩
  · exact ⟨z,zc,(mem_neighbours _ _ _).mp (inN zc)⟩

/-- Lemma 5.1 on a proper low shore with the stated density bound on the
opposite shore. -/
theorem lowSideEdge_of_opposite {A : Finset (Fin G.n)} (targets : RootedTargets)
    (proper : ProperFiveFragment G A) (five : KConnected 5 G)
    (free : ¬IsMinor k7minus G.graph) (low : density G A ≤ 1)
    (degree : ∀ v ∈ A, 6 ≤ G.deg v)
    (opposite : ∀ (P : FiveCut G), P.openSide false = A →
      (missing G P.roots : ℤ) + 3 ≤ 2 * density G (P.openSide true)) :
    ∃ x ∈ A, ∃ y, G.graph.Adj x y ∧ G.trianglesOn x y ≤ 3 := by
  classical
  obtain ⟨P,left,sep,nonempty⟩ := SixConnectivity.realize A proper
  obtain ⟨v,hv,slack⟩ := low_vertex G A proper.1 low degree
  refine ⟨v,hv,?_⟩
  by_contra! high
  obtain ⟨c,⟨model⟩⟩ := helpersAt P.roots A (sep.symm.trans P.labels) proper five v hv slack
    (fun y e => by have := high y e; omega)
  obtain ⟨K⟩ := rootedClique targets P.roots (P.openSide true) (cutSide P true)
    (cut_light_of_five_connected P five true (nonempty _)) (opposite P left)
  have dis : Disjoint (P.openSide true) A := left ▸ (opposite_separated P true).1
  exact free (glue dis (show rootSlot c ≠ 5 by intro h; have := congrArg Fin.val h; change c.val = 5 at this; omega) K model)

/-- The low-shore obligation of the minimum counterexample follows from
five-connectivity and minimum degree six. -/
theorem lowSideEdge (G : Graph) (minimal : MinBad 7 G) (targets : RootedTargets)
    (five : KConnected 5 G) (degree : ∀ v, 6 ≤ G.deg v) : SixConnectivity.LowSideEdge G := by
  intro A proper low
  apply lowSideEdge_of_opposite targets proper five minimal.1.2.2.2 low (fun v _ => degree v)
  intro P left
  have sum := density_sum P false
  change density G (P.openSide false) + density G (P.openSide true) = _ at sum
  rw [left] at sum
  have dense := minimal.1.2.2.1
  unfold globalDensity at sum
  omega

end C21.Graph.LowSide
