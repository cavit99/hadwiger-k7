import SevenColour.Hall
import SevenColour.OpponentCut

namespace SevenColour.Packing
open C21 C21.Graph Finset Opponents
open scoped Classical

variable {G : Graph} {X S : Finset (Fin G.n)}

def real {G : Graph} (s : Slot G) : Prop :=
  match s with
  | .inr (.inr _) => False
  | _ => True

def target {G : Graph} (x : Fin G.n) : Slot G → Fin G.n
  | .inl v => v
  | .inr (.inl v) => v
  | .inr (.inr _) => x

structure Arrows (G : Graph) (X S : Finset (Fin G.n)) (t : Fin G.n → Fin G.n) : Prop where
  sub : S ⊆ X
  edge : ∀ u ∈ S, Low G u (t u)
  incoming : ∀ v, (S.filter fun u => t u = v).card ≤ if v ∈ X then 1 else 2

theorem arrows (a : Assignment G X) :
    ∃ S t, Arrows G X S t ∧ X.card ≤ S.card + excess G / 3 := by
  obtain ⟨f,inj,ok⟩ := a
  let g (u : Fin G.n) : Slot G := if m : u ∈ X then f ⟨u,m⟩ else .inl u
  have gi : Set.InjOn g (↑X : Set (Fin G.n)) := by
    intro u mu v mv eq
    have a : u ∈ X := mu
    have b : v ∈ X := mv
    simp only [g,dif_pos a,dif_pos b] at eq
    exact congrArg Subtype.val (inj eq)
  have valid (u) (m : u ∈ X) : AllowedSlot G X u (g u) := by
    simp only [g,dif_pos m]
    exact ok ⟨u,m⟩
  let S := X.filter fun u => real (G := G) (g u)
  let t (u) := target (G := G) u (g u)
  have sub : S ⊆ X := filter_subset _ _
  refine ⟨S,t,⟨sub,?_,?_⟩,?_⟩
  · intro u m
    have h := valid u (sub m)
    have r := (mem_filter.mp m).2
    unfold t
    cases e : g u with
    | inl v => rw [e] at h; exact h
    | inr s =>
      rw [e] at h r
      cases s with
      | inl v => exact h.1
      | inr v => exact False.elim r
  · intro v
    let I := S.filter fun u => t u = v
    let C : Finset (Slot G) := if v ∈ X then {.inl v} else {.inl v,.inr (.inl v)}
    have few : C.card ≤ if v ∈ X then 1 else 2 := by by_cases vh : v ∈ X <;> simp [C,vh]
    have cover : I.image g ⊆ C := by
      intro s m
      obtain ⟨u,mu,rfl⟩ := mem_image.mp m
      obtain ⟨a,b⟩ := mem_filter.mp mu
      have h := valid u (sub a)
      have r := (mem_filter.mp a).2
      unfold t at b
      cases e : g u with
      | inl w =>
        rw [e] at b
        change w = v at b
        by_cases vh : v ∈ X <;> simp [C,b,vh]
      | inr s =>
        rw [e] at b h r
        cases s with
        | inl w =>
          change w = v at b
          subst w
          simp [C,h.2]
        | inr w => exact False.elim r
    have ii : I ⊆ X := (filter_subset _ _).trans sub
    have le := card_le_card cover
    rw [card_image_of_injOn (gi.mono ii)] at le
    exact le.trans few
  let symbols := (univ : Finset (Fin (excess G / 3))).image
    (fun i => (Sum.inr (Sum.inr i) : Slot G))
  have inc : (X \ S).image g ⊆ symbols := by
    intro s m
    obtain ⟨u,mu,rfl⟩ := mem_image.mp m
    obtain ⟨a,b⟩ := mem_sdiff.mp mu
    have r : ¬real (G := G) (g u) := fun h => b (mem_filter.mpr ⟨a,h⟩)
    cases e : g u with
    | inl w => exact (r (by rw [e]; trivial)).elim
    | inr s =>
      cases s with
      | inl w => exact (r (by rw [e]; trivial)).elim
      | inr w => exact mem_image.mpr ⟨w,mem_univ _,rfl⟩
  have le := (card_le_card inc).trans (show symbols.card ≤ _ from card_image_le)
  rw [card_image_of_injOn (gi.mono (show X \ S ⊆ X from sdiff_subset)),card_sdiff sub,
    card_univ,Fintype.card_fin] at le
  omega

structure Fixed (G : Graph) (M : Finset (Pair G)) : Prop where
  dis : DisjointPairs G M
  low : ∀ f ∈ M, Low G f.1 f.2

variable {M : Finset (Pair G)} {t : Fin G.n → Fin G.n}

theorem Fixed.add (h : Fixed G M) {u v} (low : Low G u v)
    (a : ∀ f ∈ M, u ∉ Ends (G := G) f) (b : ∀ f ∈ M, v ∉ Ends (G := G) f) :
    Fixed G (insert (u,v) M) ∧ (insert (u,v) M).card = M.card + 1 := by
  have apart (f) (m : f ∈ M) : Apart (G := G) (u,v) f := by
    have x := a f m
    have y := b f m
    simp only [Ends,mem_insert,mem_singleton,not_or] at x y
    exact ⟨x.1,x.2,y.1,y.2⟩
  refine ⟨⟨?_,?_⟩,card_insert_of_not_mem fun m => a _ m (mem_insert_self _ _)⟩
  · intro e m f n ne
    rcases mem_insert.mp m with rfl | i <;> rcases mem_insert.mp n with rfl | j
    · exact (ne rfl).elim
    · exact apart _ j
    · exact Matching.apart_symm (apart _ i)
    exact h.dis _ i _ j ne
  intro e m
  rcases mem_insert.mp m with rfl | i
  · exact low
  exact h.low _ i

structure Partial (G : Graph) (X : Finset (Fin G.n)) (t : Fin G.n → Fin G.n)
    (M : Finset (Pair G)) (S : Finset (Fin G.n)) : Prop where
  fixed : Fixed G M
  arrows : Arrows G X S t
  clear : ∀ u ∈ S, ∀ f ∈ M, u ∉ Ends (G := G) f ∧ t u ∉ Ends (G := G) f
  bound : X.card ≤ 2 * M.card + S.card + excess G / 3

theorem Partial.peel (p : Partial G X t M S) {u} (m : u ∈ S) (free : u ∉ S.image t) :
    ∃ N B, Partial G X t N B ∧ M.card < N.card := by
  let v := t u
  let I := S.filter fun x => t x = v
  let B := (S \ I).erase v
  have sub : B ⊆ S := (erase_subset _ _).trans sdiff_subset
  have same : u ∈ I := mem_filter.mpr ⟨m,rfl⟩
  have left (x) (a : x ∈ B) := (mem_sdiff.mp (mem_erase.mp a).2).2
  have cost : S.card ≤ B.card + 2 := by
    have i : I ⊆ S := filter_subset _ _
    have size := card_sdiff i
    have lim : I.card ≤ if v ∈ X then 1 else 2 := p.arrows.incoming v
    by_cases n : v ∈ X
    · rw [if_pos n] at lim
      have l := card_le_card i
      have b := card_le_card (show S \ I ⊆ insert v B from by
        intro x a
        by_cases e : x = v
        · exact mem_insert.mpr (Or.inl e)
        exact mem_insert_of_mem (mem_erase.mpr ⟨e,a⟩))
      have c := card_insert_le v B
      omega
    rw [if_neg n] at lim
    have eq : B = S \ I :=
      erase_eq_of_not_mem (fun a => n (p.arrows.sub (mem_sdiff.mp a).1))
    rw [eq]
    omega
  obtain ⟨fixed,card⟩ := p.fixed.add (p.arrows.edge u m) (fun f n => (p.clear _ m f n).1)
    (fun f n => (p.clear _ m f n).2)
  refine ⟨insert (u,v) M,B,⟨fixed,⟨sub.trans p.arrows.sub,
    fun x a => p.arrows.edge x (sub a),fun w =>
      (card_le_card (filter_subset_filter _ sub)).trans (p.arrows.incoming w)⟩,?_,?_⟩,?_⟩
  · intro x a f b
    rcases mem_insert.mp b with rfl | c
    · have xu : x ≠ u := ne_of_mem_of_not_mem same (left x a) |>.symm
      have xv : x ≠ v := (mem_erase.mp a).1
      have tu : t x ≠ u := fun e => free (mem_image.mpr ⟨x,sub a,e⟩)
      have tv : t x ≠ v := fun e => left x a (mem_filter.mpr ⟨sub a,e⟩)
      simp [Ends,xu,xv,tu,tv]
    exact p.clear _ (sub a) _ c
  · have b := p.bound
    change (insert (u,v) M).card = _ at card
    omega
  change (insert (u,v) M).card = _ at card
  omega

theorem permutation (a : Assignment G X) :
    ∃ M S t, Partial G X t M S ∧ S.image t = S ∧ Set.InjOn t (↑S : Set (Fin G.n)) := by
  obtain ⟨S,t,arr,b⟩ := arrows a
  let P := univ.filter fun M => ∃ U, Partial G X t M U
  have init : ∅ ∈ P := by
    have start : Partial G X t ∅ S :=
      ⟨⟨by simp [DisjointPairs],by simp⟩,arr,by simp,by simpa using b⟩
    exact mem_filter.mpr ⟨mem_univ _,S,start⟩
  obtain ⟨M,m,maxi⟩ := P.exists_max_image card ⟨_,init⟩
  obtain ⟨U,p⟩ := (mem_filter.mp m).2
  have sub : U ⊆ U.image t := by
    intro u a
    by_contra free
    obtain ⟨N,B,q,gt⟩ := p.peel a free
    exact (not_le_of_gt gt) (maxi N (mem_filter.mpr ⟨mem_univ _,B,q⟩))
  have eq := eq_of_subset_of_card_le sub card_image_le
  exact ⟨M,U,t,p,eq.symm,card_image_iff.mp (congrArg card eq.symm)⟩

#print axioms permutation
end SevenColour.Packing
