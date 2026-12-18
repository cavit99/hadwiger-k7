import Section6Pilot.TradeIndex
namespace Section6Pilot.TradeIndex
open C21 C21.Graph Finset Family Trade IndexBasic
open scoped Classical
variable {G : Graph} {T A B : Finset (Fin G.n)} {m : Nat} {e : V ≃ ↥T} {r : Frame}

def rev (r : Frame) : Frame := ⟨r.z,r.t,r.p,r.q⟩
theorem revU (e : V ≃ ↥T) (r : Frame) : U (G := G) e (rev r) = U e r := by
  have hw : W (rev r) = W r := by ext; simp [W,rev]; tauto
  rw [U,U,hw]

abbrev σ := Equiv.swap (1 : C) 2
theorem freeRev (D : Finset (Fin G.n)) (f : Fin G.n → C) (x y : Fin G.n) :
    free G D (σ ∘ f) 1 x y = free G D f 2 x y := by
  apply filter_congr
  intro i hi
  have fix : σ i = i := (by decide : ∀ j ∈ J, σ j = j) i hi
  have eq : (fun w => w ∈ D ∧ ((σ ∘ f) w = 1 ∨ (σ ∘ f) w = i)) =
      (fun w => w ∈ D ∧ (f w = 2 ∨ f w = i)) := by
    funext w
    rw [Function.comp_apply,show (σ (f w) = i) = (f w = i) from
      propext (by exact ⟨fun h => σ.injective (h.trans fix.symm),fun h => h.symm ▸ fix⟩)]
    exact congrArg (fun c => w ∈ D ∧ (c ∨ f w = i)) (propext
      ⟨fun h => σ.injective (h.trans (by decide : (1 : C) = σ 2)),fun h => by rw [h]; decide⟩)
  rw [eq]

private theorem region {D : Finset (Fin G.n)} {P : Fin G.n → Prop} {a b : Fin G.n}
    (link : Within G.graph (fun w => w ∈ D ∧ P w) a b) :
    ∃ X : Finset (Fin G.n), a ∈ X ∧ b ∈ X ∧ X ⊆ D ∧ (∀ x ∈ X, P x) ∧
      ∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun w => w ∈ X) x y := by
  obtain ⟨X,ha,mem,pr,_⟩ := PaperFour.ReachBlock.reach_block G (fun w => w ∈ D ∧ P w) a link.reverse.finish
  have lift : ∀ x ∈ X, Within G.graph (fun w => w ∈ X) a x := by
    intro x hx
    have l := (mem x).mp hx
    clear hx
    induction l with
    | refl _ => exact .refl ha
    | step p a' h ih => exact ih.step a' ((mem _).mpr (p.step a' h))
  exact ⟨X,ha,(mem _).mpr link,fun x hx => (pr x hx).1,fun x hx => (pr x hx).2,
    fun x hx y hy => (lift _ hx).reverse.trans (lift _ hy)⟩

theorem eitherSplit (h : Context G e A B m) (ok : good r) (ok' : good (rev r))
    (start : face r 1 1 2 2 ∈ family G e A) :
    face r 1 3 2 2 ∈ family G e A ∨ face (rev r) 1 3 2 2 ∈ family G e A := by
  have l := layout (G := G) e r ok
  obtain ⟨f,hf,hu,hp,hq,hz,ht⟩ :=
    (pattern_iff e l.nd l.part l.dis _ _ _ _ _).mp ((owns e r _ _ _ _).mp start)
  by_contra! bad
  have pq (i : C) (hi : i ∈ J) :
      Within G.graph (fun w => w ∈ A ∪ T ∧ (f w = 1 ∨ f w = i)) (v e r.p) (v e r.q) := by
    by_contra no
    exact bad.1 (ofFree l hf hu hp hq hz ht (i := i) (mem_filter.mpr ⟨hi,no⟩))
  have zt : Within G.graph (fun w => w ∈ A ∪ T ∧ (f w = 2 ∨ f w = 3)) (v e r.z) (v e r.t) := by
    by_contra no
    apply bad.2
    apply ofFree (layout e (rev r) ok') (f := σ ∘ f) (i := 3)
      (fun x hx y hy a => σ.injective.ne (hf x hx y hy a))
    · rw [revU]; intro u h'; rw [Function.comp_apply,hu u h']; decide
    · change σ (f (v e r.z)) = 1; rw [hz]; decide
    · change σ (f (v e r.t)) = 1; rw [ht]; decide
    · change σ (f (v e r.p)) = 2; rw [hp]; decide
    · change σ (f (v e r.q)) = 2; rw [hq]; decide
    · rw [freeRev]; exact mem_filter.mpr ⟨by decide,no⟩
  obtain ⟨X,xp,xq,xd,xf,xc⟩ := region (pq 4 (by decide))
  obtain ⟨Y,yp,yq,yd,yf,yc⟩ := region (pq 5 (by decide))
  obtain ⟨Z,zz,zt',zd,zf,zc⟩ := region zt
  refine PaperFour.TwoPairFixedPathExclusionCriticalSix.two_pair_fixed_path_exclusion_critical_six
    G T A B _ X Y Z _ _ _ _ f h.crit h.sep h.cut h.ha l.nd l.part l.dis l.card h.alpha
    hf hu hp hq hz ht (union_subset (union_subset xd yd) zd) ?_ ?_ xc zc (yc _ yp _ yq) xf yf zf
  · ext w
    simp only [mem_inter,mem_insert,mem_singleton]
    have hw := l.part
    have tw : w ∈ T ↔ w ∈ U e r ∨ w = v e r.p ∨ w = v e r.q ∨ w = v e r.z ∨ w = v e r.t := by
      simp only [hw,mem_union,mem_insert,mem_singleton]
    specialize xf w
    specialize hu w
    grind
  · ext w
    simp only [mem_inter,mem_insert,mem_singleton]
    have tw : w ∈ T ↔ w ∈ U e r ∨ w = v e r.p ∨ w = v e r.q ∨ w = v e r.z ∨ w = v e r.t := by
      simp only [l.part,mem_union,mem_insert,mem_singleton]
    specialize zf w
    specialize hu w
    grind

theorem rainbow (h : Context G e A B m) (ok : good r) (ok' : good (rev r))
    (s : sees m r = true) (s' : sees m (rev r) = true)
    (start : face r 1 1 2 2 ∈ family G e A) : face r 1 3 2 4 ∈ family G e A := by
  have l := layout (G := G) e r ok
  obtain ⟨f,hf,hu,hp,hq,hz,ht⟩ :=
    (pattern_iff e l.nd l.part l.dis _ _ _ _ _).mp ((owns e r _ _ _ _).mp start)
  have n := count h l s hf hu hp hq hz ht
  have n' := count h (layout e _ ok') s' (f := σ ∘ f)
    (fun x hx y hy a => σ.injective.ne (hf x hx y hy a))
    (by rw [revU]; intro u h'; rw [Function.comp_apply,hu u h']; decide)
    (by change σ (f (v e r.z)) = 1; rw [hz]; decide)
    (by change σ (f (v e r.t)) = 1; rw [ht]; decide)
    (by change σ (f (v e r.p)) = 2; rw [hp]; decide)
    (by change σ (f (v e r.q)) = 2; rw [hq]; decide)
  rw [freeRev] at n'
  obtain ⟨i,hi,j,hj,ne,_,_,g,hg,gu,gp,gq,gz,gt⟩ :=
    PaperFour.TwoPairRainbowFromDistinctSpareChoices.two_pair_rainbow_from_distinct_spare_choices
      G (A ∪ T) _ _ _ _ _ f l.nd (by rw [← l.part]; exact subset_union_right)
      hf hu hp hq hz ht n n'
  let τ := (Equiv.swap i (3 : C)).trans (Equiv.swap (Equiv.swap i (3 : C) j) 4)
  have fix : τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 2 ∧ τ i = 3 ∧ τ j = 4 :=
    (by decide +kernel : ∀ a ∈ J, ∀ b ∈ J, a ≠ b →
      let k := (Equiv.swap a (3 : C)).trans (Equiv.swap (Equiv.swap a (3 : C) b) 4)
      k 0 = 0 ∧ k 1 = 1 ∧ k 2 = 2 ∧ k a = 3 ∧ k b = 4) i hi j hj ne
  apply (owns e r _ _ _ _).mpr
  apply (pattern_iff e l.nd l.part l.dis _ _ _ _ _).mpr
  exact ⟨τ ∘ g,fun x hx y hy a => τ.injective.ne (hg x hx y hy a),
    fun u h' => (congrArg τ (gu u h')).trans fix.1,(congrArg τ gp).trans fix.2.1,
    (congrArg τ gq).trans fix.2.2.2.1,(congrArg τ gz).trans fix.2.2.1,
    (congrArg τ gt).trans fix.2.2.2.2⟩

#print axioms eitherSplit
#print axioms rainbow
end Section6Pilot.TradeIndex
