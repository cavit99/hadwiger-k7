import Section6Pilot.StableEndGraph
import Section6Pilot.TradeFamily
namespace Section6Pilot.RevBridge
open C21 C21.Graph Finset Section6Pilot.StableEnd
open scoped Classical
variable {G : Graph} {A B T U V R S : Finset (Fin G.n)} {p q z t : Fin G.n}
  {f g : Fin G.n → Fin 6} {e : Fin 7 ≃ ↥T}

/-- Membership specified by the nonsingleton blocks; all other vertices
of the terminal set are singletons. -/
def Own (G : Graph) {T : Finset (Fin G.n)} (e : Fin 7 ≃ ↥T) (A : Finset (Fin G.n))
    (M : Finset (Finset (Fin G.n))) : Prop :=
  ∃ w, Trade.Own G e A w ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
    (w x = w y ↔ ∃ J ∈ M, x ∈ J ∧ y ∈ J)

theorem own_iff {M : Finset (Finset (Fin G.n))} :
    Own G e A M ↔ ∃ w, Good G (A ∪ T) w ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
    (w x = w y ↔ ∃ J ∈ M, x ∈ J ∧ y ∈ J) := by
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨a,ha,he⟩ := (Trade.own_iff e w).mp hw
    exact ⟨a,ha,fun x hx y hy hn => by rw [he x hx,he y hy]; exact h x hx y hy hn⟩
  · rintro ⟨w,hw,h⟩; exact ⟨w,⟨w,hw,rfl⟩,h⟩

def Detach (G : Graph) {T : Finset (Fin G.n)} (e : Fin 7 ≃ ↥T)
    (A U V : Finset (Fin G.n)) (t d : Fin G.n) :=
  Own G e A {U.erase d,V.erase t} ∧ Own G e A {U.erase d,V}

/-- W' is an exact block; in particular no block meets both W' and t. -/
def EndOptions (G : Graph) {T : Finset (Fin G.n)} (e : Fin 7 ≃ ↥T)
    (A B U V : Finset (Fin G.n)) (z t : Fin G.n) :=
  let W := insert z (V.erase t)
  ∃ b, Trade.Own G e B b ∧ (∀ x ∈ T, b x = b z ↔ x ∈ W) ∧ b z ≠ b t ∧
    (((∀ u ∈ U, ∀ v ∈ U, b u = b v) ∧ ∀ u ∈ U, b u ≠ b t) ∨
     (∃ d ∈ U, Detach G e A U V t d ∧ ∀ u ∈ U.erase d, ∀ v ∈ U.erase d, b u = b v) ∨
     ((∀ d ∈ U, Detach G e A U V t d) ∧ Own G e A {V.erase t} ∧ Own G e A {V}))

section
variable (part : T = U ∪ V ∪ {z}) (ht : t ∈ V)
include part

theorem casesT (t : Fin G.n) : ∀ x ∈ T, x ∈ U ∨ x ∈ V.erase t ∨ x = z ∨ x = t := by
  intro x hx
  simp only [part,mem_union,mem_singleton] at hx
  simp only [mem_erase]
  grind

include ht
set_option maxHeartbeats 800000 in
theorem mode {X : Finset (Fin G.n)} {k : Fin 6}
    (hf : Good G (A ∪ T) f) (hp : ∀ x ∈ V.erase t, f x = 1)
    (hz : f z = 2) (ft : f t = k) (hk : k = 1 ∨ k = 3)
    (avoid : ∀ x ∈ U, f x ∉ ({1,2,3} : Finset (Fin 6)))
    (ker : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (f x = f y ↔ x ∈ X ∧ y ∈ X))
    (sub : X ⊆ U) :
    Own G e A {X,if k = 1 then V else V.erase t} := by
  apply own_iff.mpr
  refine ⟨f,hf,?_⟩
  intro x hx y hy ne
  have classV (a) : a ∈ (if k = 1 then V else V.erase t) ↔ f a = 1 ∧ a ∈ T := by
    have vT : V ⊆ T := by rw [part]; exact fun _ h => mem_union_left _ (mem_union_right _ h)
    constructor
    · intro h
      split at h
      · by_cases he : a = t
        · subst a; exact ⟨by grind,vT ht⟩
        exact ⟨hp a (mem_erase.mpr ⟨he,h⟩),vT h⟩
      · exact ⟨hp a h,vT (mem_erase.mp h).2⟩
    · rintro ⟨he,ha⟩
      rcases casesT part t a ha with hu|hv|rfl|rfl
      · have := avoid a hu; simp [he] at this
      · split
        · exact (mem_erase.mp hv).2
        · exact hv
      · simp [hz] at he
      · rw [← ft,he,ite_eq_left rfl]; exact ht
  simp only [mem_insert,mem_singleton,exists_eq_or_imp,exists_eq_left,classV,hx,hy,and_true]
  constructor
  · intro eq
    by_cases h : f x = 1
    · exact .inr ⟨h,eq.symm.trans h⟩
    left
    have aux (a b : Fin G.n) (ha : a ∈ T) (hb : b ∈ T) (ab : a ≠ b)
        (eq : f a = f b) (hn : f a ≠ 1) : a ∈ U := by
      rcases casesT part t a ha with hu|hv|rfl|rfl
      · exact hu
      · exact (hn (hp a hv)).elim
      · rcases casesT part t b hb with hu|hv|rfl|rfl
        · have := avoid b hu; simp [← eq,hz] at this
        · simp [hz,hp b hv] at eq
        · exact (ab rfl).elim
        · rcases hk with rfl|rfl <;> simp [hz,ft] at eq
      · rcases hk with rfl|rfl
        · exact (hn ft).elim
        rcases casesT part a b hb with hu|hv|rfl|rfl
        · have := avoid b hu; simp [← eq,ft] at this
        · simp [ft,hp b hv] at eq
        · simp [ft,hz] at eq
        · exact (ab rfl).elim
    exact (ker x (aux x y hx hy ne eq h) y
      (aux y x hy hx ne.symm eq.symm (eq ▸ h)) ne).mp eq
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · exact (ker x (sub a) y (sub b) ne).mpr ⟨a,b⟩
    · exact a.trans b.symm
end


theorem bothModes {X : Finset (Fin G.n)} {r : Fin G.n → Fin 6}
    (part : T = U ∪ V ∪ {z}) (ht : t ∈ V) (pair : V.erase t = {p,q})
    (h : Both G (A ∪ T) U p q z t r) (sub : X ⊆ U)
    (ker : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (r x = r y ↔ x ∈ X ∧ y ∈ X)) :
    Own G e A {X,V.erase t} ∧ Own G e A {X,V} := by
  obtain ⟨a,b,ha,hb,ap,aq,az,at',bp,bq,bz,bt,hu,hk⟩ := h
  have hP : ∀ v ∈ V.erase t, a v = 1 ∧ b v = 1 := by
    intro v hv
    simp only [pair,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact ⟨ap,bp⟩
    · exact ⟨aq,bq⟩
  constructor
  · simpa using mode (e := e) (X := X) (k := 3) part ht ha (fun v hv => (hP v hv).1) az at' (.inr rfl)
      (fun x hx => (hu x hx).1)
      (fun x hx y hy ne => (hk x hx y hy).trans (ker x hx y hy ne)) sub
  · simpa using mode (e := e) (X := X) (k := 1) part ht hb (fun v hv => (hP v hv).2) bz bt (.inl rfl)
      (fun x hx => by rw [(hu x hx).2]; exact (hu x hx).1)
      (fun x hx y hy ne => by
        rw [(hu x hx).2,(hu y hy).2,hk x hx y hy]; exact ker x hx y hy ne) sub

theorem dropEmpty {X : Finset (Fin G.n)} (h : Own G e A {∅,X}) : Own G e A {X} := by
  obtain ⟨w,hw,h⟩ := h
  exact ⟨w,hw,fun x hx y hy ne => by simpa using h x hx y hy ne⟩

theorem endOptions (part : T = U ∪ V ∪ {z}) (ht : t ∈ V)
    (pair : V.erase t = {p,q}) (res : Outcomes G A B T U p q z t) :
    EndOptions G e A B U V z t := by
  obtain ⟨b,⟨hb,bq,bz,bt,bu⟩,alt⟩ := res
  refine ⟨b,⟨b,hb,rfl⟩,?_,by rw [← bz]; exact bt,?_⟩
  · intro x hx
    rw [pair]
    constructor
    · intro eq
      rcases casesT part t x hx with hu|hv|rfl|rfl
      · exact (bu x hu (eq.trans bz.symm)).elim
      · exact mem_insert_of_mem (pair ▸ hv)
      · simp
      · exact (bt (bz.trans eq.symm)).elim
    · intro h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · rfl
      · exact bz
      · exact bq.symm.trans bz
  · have det (d) (h : Both G (A ∪ T) U p q z t (single d)) :
        Detach G e A U V t d := by
      apply bothModes part ht pair h (erase_subset _ _)
      intro x hx y hy ne
      by_cases xd : x = d <;> by_cases yd : y = d <;> simp_all only
        [single,mem_erase,ite_true,ite_false] <;> grind
    rcases alt with h|⟨d,hd,h,hb'⟩|⟨all,r,inj,h⟩
    · exact .inl h
    · exact .inr (.inl ⟨d,hd,det d h,hb'⟩)
    · have rainbow := bothModes (e := e) part ht pair h (empty_subset U)
        (fun x hx y hy ne => by simp [show r x ≠ r y from fun he => ne (inj hx hy he)])
      exact .inr (.inr ⟨fun d hd => det d (all d hd),dropEmpty rainbow.1,dropEmpty rainbow.2⟩)

#print axioms endOptions
end Section6Pilot.RevBridge
