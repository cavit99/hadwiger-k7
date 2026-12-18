import Section6Pilot.Trade
import Section6Pilot.Family
import PaperFour.AllGlue

/-! FamilySAT membership form of the revised one-edge trade. -/
namespace Section6Pilot.Trade
open C21 C21.Graph Finset Section6Pilot.Family
open scoped Classical

variable {G : Graph} {A B T U : Finset (Fin G.n)} {p q z t : Fin G.n}
  (e : Fin 7 ≃ ↥T)

/-- Only the equivalence relation on T matters, not the names of colours. -/
def Own (G : Graph) {T : Finset (Fin G.n)} (e : Fin 7 ≃ ↥T) (A : Finset (Fin G.n))
    (w : Fin G.n → Fin 6) : Prop :=
  blocks (fun i => w (e i)) ∈ family G e A

theorem own_iff (w : Fin G.n → Fin 6) :
    Own G e A w ↔ ∃ f, Proper G (A ∪ T) f ∧ ∀ x ∈ T, f x = w x := by
  constructor
  · rintro ⟨f, hf, he⟩
    have eq : ∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ w x = w y := by
      intro x hx y hy
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨y, hy⟩
      have h := same_block (fun k => f (e k)) i j
      rw [he, same_block, hi, hj] at h
      exact h.symm
    obtain ⟨σ, hσ⟩ := PaperFour.AllGlue.exists_equiv_carry f w T eq
    exact ⟨σ ∘ f, fun x hx y hy a => σ.injective.ne (hf x hx y hy a), hσ⟩
  · rintro ⟨f, hf, hw⟩
    exact ⟨f,hf,congrArg blocks (funext fun i => hw _ (e i).property)⟩

def pattern {n : ℕ} (p q z t : Fin n) (u : Fin n → Fin 6) (a b c d : Fin 6) (v : Fin n) :=
  if v = p then a else if v = q then b else if v = z then c else if v = t then d else u v

theorem pattern_iff (nd : [p,q,z,t].Nodup) (part : T = U ∪ {p,q,z,t})
    (dis : Disjoint U {p,q,z,t}) (u : Fin G.n → Fin 6) (a b c d : Fin 6) :
    Own G e A (pattern p q z t u a b c d) ↔
    ∃ f, Proper G (A ∪ T) f ∧ (∀ x ∈ U, f x = u x) ∧ f p = a ∧ f q = b ∧ f z = c ∧ f t = d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨hpq,hpz,hpt⟩,⟨hqz,hqt⟩,hzt,_⟩ := nd
  have ep : pattern p q z t u a b c d p = a := by simp [pattern]
  have eq : pattern p q z t u a b c d q = b := by simp [pattern,Ne.symm hpq]
  have ez : pattern p q z t u a b c d z = c := by simp [pattern,Ne.symm hpz,Ne.symm hqz]
  have et : pattern p q z t u a b c d t = d := by simp [pattern,Ne.symm hpt,Ne.symm hqt,Ne.symm hzt]
  have eu : ∀ x ∈ U, pattern p q z t u a b c d x = u x := by
    intro x hx
    have h := disjoint_left.mp dis hx
    simp only [mem_insert,mem_singleton,not_or] at h
    simp [pattern,h.1,h.2.1,h.2.2.1,h.2.2.2]
  rw [own_iff]
  constructor
  · rintro ⟨f,hf,h⟩
    exact ⟨f,hf,fun x hx => (h x (by simp [part,hx])).trans (eu x hx),
      (h p (by simp [part])).trans ep,(h q (by simp [part])).trans eq,
      (h z (by simp [part])).trans ez,(h t (by simp [part])).trans et⟩
  · rintro ⟨f,hf,hu,hp,hq,hz,ht⟩
    refine ⟨f,hf,?_⟩
    intro x hx
    simp only [part,mem_union,mem_insert,mem_singleton] at hx
    rcases hx with h | rfl | rfl | rfl | rfl
    · exact (hu x h).trans (eu x h).symm
    · exact hp.trans ep.symm
    · exact hq.trans eq.symm
    · exact hz.trans ez.symm
    · exact ht.trans et.symm

/-- The chosen selector may be set precisely when the third disjunct is used.
All common consequences and a single arm choice are simultaneous. -/
theorem familyTrade (crit : SevenColour.CriticalAt 6 G) (sep : G.Separated A B)
    (cut : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) (ha : A.Nonempty)
    (nd : [p,q,z,t].Nodup) (part : T = U ∪ {p,q,z,t}) (dis : Disjoint U {p,q,z,t})
    (card : U.card = 3)
    (alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (edge : ∀ a ∈ ({p,q,z,t} : Finset _), ∀ b ∈ ({p,q,z,t} : Finset _),
      G.graph.Adj a b → ({a,b} : Finset _) = {p,z})
    (pz : G.graph.Adj p z)
    (start : Own G e A (pattern p q z t (fun _ => 0) 1 1 2 2)) :
    Own G e A (pattern p q z t (fun _ => 0) 1 3 2 2) ∨
    Own G e A (pattern p q z t (fun _ => 0) 1 1 2 1) ∨
    ((∀ S : Finset (Fin G.n), ∀ i : Fin 6, i = 2 ∨ i = 3 →
       Own G e A (pattern p q z t (fun u => if u ∈ S then 5 else 0) 1 1 2 i)) ∧
     (∃ b, Own G e B b ∧ b p = 1 ∧ b q = 1 ∧ b z = 2 ∧ (b t = 2 ∨ b t = 3) ∧
       Set.InjOn b (↑U : Set (Fin G.n)) ∧ Disjoint (U.image b) (({p,q,z,t} : Finset _).image b)) ∧
     (Own G e B (pattern p q z t (fun _ => 0) 1 1 2 1) ∨
      ∃ d ∈ ({p,q} : Finset _),
        Own G e A (pattern p q z t (fun _ => 0) (if d = p then 3 else 1)
          (if d = q then 3 else 1) 2 1) ∧
        ∃ b, Own G e B b ∧ (∀ u ∈ U, ∀ v ∈ T, b u = b v ↔ v ∈ U) ∧ b d = b t)) := by
  obtain ⟨f,hf,fu,fp,fq,fz,ft⟩ := (pattern_iff e nd part dis _ _ _ _ _).mp start
  by_cases hs : NoSplit G A T U p q z t
  · right
    by_cases hm : NoMerge G A T U p q z t
    · right
      obtain ⟨⟨⟨b,hb,bp,bq,bz,bt,bi,bd⟩, paints⟩, outcome⟩ :=
        oneEdgeTrade crit sep cut ha nd part dis card alpha edge pz hf fu fp fq fz ft hs hm
      refine ⟨fun S i hi => (pattern_iff e nd part dis _ _ _ _ _).mpr (paints S i hi),
        ⟨b,⟨b,hb,rfl⟩,bp,bq,bz,bt,bi,bd⟩,?_⟩
      rcases outcome with ⟨c,hc,h⟩ | ⟨d,hd,⟨a,ha',au,az,ad,av⟩,c,hc,cu,cd⟩
      · left
        let w := pattern p q z t (fun _ => 0) 1 1 2 1
        have eq : ∀ x ∈ T, ∀ y ∈ T, c x = c y ↔ w x = w y := by
          have casesT : ∀ x ∈ T, x ∈ U ∨ x ∈ ({p,q,t} : Finset _) ∨ x = z := by
            intro x hx
            simp only [part,mem_union,mem_insert,mem_singleton] at hx ⊢
            tauto
          have wu : ∀ x ∈ U, w x = 0 := by
            intro x hx
            have hn := disjoint_left.mp dis hx
            simp only [mem_insert,mem_singleton,not_or] at hn
            simp [w,pattern,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2]
          have wv : ∀ x ∈ ({p,q,t} : Finset _), w x = 1 := by
            intro x hx
            simp only [mem_insert,mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> simp [w,pattern]
            grind
          have wz : w z = 2 := by simp [w,pattern]; grind
          intro x hx y hy
          rw [h x hx y hy]
          constructor
          · rintro (rfl | ⟨hu,hv⟩ | ⟨hu,hv⟩)
            · rfl
            · exact (wu x hu).trans (wu y hv).symm
            · exact (wv x hu).trans (wv y hv).symm
          · intro he
            rcases casesT x hx with xu | xv | xz <;> rcases casesT y hy with yu | yv | yz
            · exact .inr (.inl ⟨xu,yu⟩)
            · simp [wu x xu,wv y yv] at he
            · simp [wu x xu,yz,wz] at he
            · simp [wv x xv,wu y yu] at he
            · exact .inr (.inr ⟨xv,yv⟩)
            · simp [wv x xv,yz,wz] at he
            · simp [xz,wz,wu y yu] at he
            · simp [xz,wz,wv y yv] at he
            · exact .inl (xz.trans yz.symm)
        obtain ⟨σ,hσ⟩ := PaperFour.AllGlue.exists_equiv_carry c w T eq
        exact (own_iff e w).mpr ⟨σ ∘ c,fun x hx y hy a => σ.injective.ne (hc x hx y hy a),hσ⟩
      · right
        have arm : ∀ v ∈ ({p,q,t} : Finset _), a v = if d = v then 3 else 1 := by
          intro v hv
          split
          · rename_i he; exact he ▸ ad
          · rename_i he; exact av v (mem_erase.mpr ⟨Ne.symm he,hv⟩)
        have dt : d ≠ t := by simp only [mem_insert,mem_singleton] at hd; grind
        exact ⟨d,hd,(pattern_iff e nd part dis _ _ _ _ _).mpr
          ⟨a,ha',au,arm p (by simp),arm q (by simp),az,by simpa [dt] using arm t (by simp)⟩,
          c,⟨c,hc,rfl⟩,cu,cd⟩
    · left
      obtain ⟨a,h,hu,hp,hq,ht,hz⟩ := not_not.mp hm
      exact (pattern_iff e nd part dis _ _ _ _ _).mpr ⟨a,h,hu,hp,hq,hz,ht⟩
  · left
    obtain ⟨a,h,hu,hp,hq,hz,ht⟩ := not_not.mp hs
    let σ := Equiv.swap (a q) (3 : Fin 6)
    have fix : σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 :=
      (by decide : ∀ i ∈ ({3,4,5} : Finset (Fin 6)), Equiv.swap i 3 0 = 0 ∧
        Equiv.swap i 3 1 = 1 ∧ Equiv.swap i 3 2 = 2) (a q) hq
    refine (pattern_iff e nd part dis _ _ _ _ _).mpr
      ⟨σ ∘ a,fun x hx y hy e' => σ.injective.ne (h x hx y hy e'),?_,?_,?_,?_,?_⟩
    · intro u hu'; exact (congrArg σ (hu u hu')).trans fix.1
    · exact (congrArg σ hp).trans fix.2.1
    · exact Equiv.swap_apply_left _ _
    · exact (congrArg σ hz).trans fix.2.2
    · exact (congrArg σ ht).trans fix.2.2

#print axioms familyTrade
end Section6Pilot.Trade
