import PaperFour

namespace PaperFour.IntersectingMarkedShapesClose
open C21 C21.Graph Finset
open scoped Classical
private theorem cycle_row
    (F : SimpleGraph (Fin 6)) (S : Finset (Fin 6))
    (mark : Fin 2 → Finset (Fin 6) → Prop)
    (uses : Fin 2 → Finset (Fin 6) → Finset (Fin 6) → Prop)
    (hshape : ∀ a b : Fin 6, (a ∈ S ∧ b ∈ S ∧ F.Adj a b) ↔
      (a,b) ∈ ([(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)] : List (Fin 6 × Fin 6)) ∨
      (b,a) ∈ ([(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)] : List (Fin 6 × Fin 6))) :
    let K := fun (x y : Option (Fin 6)) => match x, y with
      | none, none => False
      | none, some a => a ∈ S
      | some a, none => a ∈ S
      | some a, some b => F.Adj a b
    let edge := fun (P : Finset (Fin 6)) =>
      ∃ p q : Fin 6, P = {p,q} ∧ F.Adj p q
    (∀ a b, a ∈ S ∧ b ∈ S ∧ F.Adj a b → mark 0 {a,b} ∨ mark 1 {a,b}) →
    (∀ i a b, mark i {a,b} → (a ∈ S ∧ b ∈ S ∧ F.Adj a b) ∧
      ∃ P, uses i {a,b} P) →
    (∀ (i : Fin 2) (a b : Fin 6) (P : Finset (Fin 6)),
      mark i {a,b} → uses i {a,b} P → edge P ∧ Disjoint P {a,b} ∧
      ∃ u k t z : Fin 6, ({u,k} : Finset (Fin 6)) = {a,b} ∧ u ≠ k ∧
        (univ \ ({a,b} ∪ P) : Finset (Fin 6)) = {t,z} ∧ F.Adj t z ∧
        (z ∈ S ∨ F.Adj z u ∨ F.Adj z k) ∧ mark i {k,t} ∧ ¬ uses i {k,t} P ∧
        (F.Adj z u → uses i {u,k} {t,z} ∨ uses i {k,t} {u,z})) →
    (∀ (i : Fin 2) (a b c d : Fin 6), [a,b,c,d].Nodup →
      mark i {a,b} → mark i {c,d} →
      (let W := insert (none : Option (Fin 6))
          ((univ \ ({a,b,c} : Finset (Fin 6))).image some)
       ∃ f : Option (Fin 6) → Bool,
         ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ K x y → f x ≠ f y) →
      uses i {a,b} {c,d} ∨ uses i {c,d} {a,b}) → False := by
  intro K edge hcover hmarked hused hdisjoint
  let C (j : Fin 6) : Finset (Fin 6) := {j,j+1}
  let E (a b : Fin 6) : Prop := a+1 = b ∨ b+1 = a
  have hlist : ∀ a b : Fin 6,
      ((a,b) ∈ ([(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)] : List (Fin 6 × Fin 6)) ∨
       (b,a) ∈ ([(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)] : List (Fin 6 × Fin 6))) ↔
      E a b := by
    dsimp only [E]
    decide
  have hD (a b : Fin 6) : (a ∈ S ∧ b ∈ S ∧ F.Adj a b) ↔ E a b :=
    (hshape a b).trans (hlist a b)
  have hsucc (j : Fin 6) : j ∈ S ∧ j+1 ∈ S ∧ F.Adj j (j+1) :=
    (hD j (j+1)).2 (Or.inl rfl)
  have hS (j : Fin 6) : j ∈ S := (hsucc j).1
  have hF (a b : Fin 6) : F.Adj a b ↔ E a b :=
    ⟨fun h => (hD a b).1 ⟨hS a,hS b,h⟩, fun h => ((hD a b).2 h).2.2⟩
  have hc (j : Fin 6) : mark 0 (C j) ∨ mark 1 (C j) :=
    hcover j (j+1) (hsucc j)
  let K₀ (x y : Option (Fin 6)) : Prop := match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some a, some b => E a b
  have hK (x y : Option (Fin 6)) : K x y ↔ K₀ x y := by
    cases x <;> cases y <;> simp [K, K₀, hS, hF]
  let δ (r : Bool) : Fin 6 := if r then 3 else 2
  let f (j : Fin 6) (r : Bool) (x : Option (Fin 6)) : Bool :=
    decide (x = some (j + (if r then 2 else 3)))
  have hSmall : ∀ (j : Fin 6) (r : Bool),
      let c := j + δ r
      let W := insert (none : Option (Fin 6))
        ((univ \ ({j,j+1,c} : Finset (Fin 6))).image some)
      [j,j+1,c,c+1].Nodup ∧
        ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ K₀ x y → f j r x ≠ f j r y := by
    have hn : ∀ (j : Fin 6) (r : Bool),
        [j,j+1,j+δ r,j+δ r+1].Nodup := by
      dsimp only [δ]
      decide
    have hcol : ∀ (j : Fin 6) (r : Bool) (a b : Fin 6),
        a ∉ ({j,j+1,j+δ r} : Finset (Fin 6)) →
        b ∉ ({j,j+1,j+δ r} : Finset (Fin 6)) →
        a ≠ b → ¬ E a b → f j r (some a) ≠ f j r (some b) := by
      dsimp only [δ, E, f]
      decide
    intro j r
    refine ⟨hn j r, ?_⟩
    have hmem (a : Fin 6)
        (ha : some a ∈ insert (none : Option (Fin 6))
          ((univ \ ({j,j+1,j+δ r} : Finset (Fin 6))).image some)) :
        a ∉ ({j,j+1,j+δ r} : Finset (Fin 6)) := by
      rcases Finset.mem_insert.mp ha with he | hi
      · cases he
      · obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hi
        have hva : v = a := Option.some.inj he
        exact hva ▸ (Finset.mem_sdiff.mp hv).2
    intro x hx y hy hxy hne
    cases x with
    | none =>
      cases y with
      | none => exact (hxy rfl).elim
      | some b => exact (hne trivial).elim
    | some a =>
      cases y with
      | none => exact (hne trivial).elim
      | some b =>
        exact hcol j r a b (hmem a hx) (hmem b hy)
          (fun he => hxy (congrArg some he)) hne
  have hforce (i : Fin 2) (j : Fin 6) (r : Bool)
      (hj : mark i (C j)) (hk : mark i (C (j + δ r))) :
      uses i (C j) (C (j + δ r)) ∨ uses i (C (j + δ r)) (C j) := by
    obtain ⟨hn, hf⟩ := hSmall j r
    exact hdisjoint i j (j+1) (j + δ r) (j + δ r + 1) hn hj hk
      ⟨f j r, fun x hx y hy hxy hne =>
        hf x hx y hy hxy (fun he => hne ((hK x y).2 he))⟩
  have hturn : ∀ j k t z : Fin 6, k ∈ C j → t ∉ C j → z ∉ C j →
      E k t → E t z →
      (({k,t} : Finset (Fin 6)) = C (j+5) ∧
        ({t,z} : Finset (Fin 6)) = C (j+4)) ∨
      (({k,t} : Finset (Fin 6)) = C (j+1) ∧
        ({t,z} : Finset (Fin 6)) = C (j+2)) := by
    dsimp only [C, E]
    decide
  have hparts : ∀ j x : Fin 6,
      (x ∈ C (j+2) ↔ x ∉ C j ∧ x ∉ C (j+4)) ∧
      (x ∈ C (j+4) ↔ x ∉ C j ∧ x ∉ C (j+2)) := by
    dsimp only [C]
    decide
  have husage (i : Fin 2) (j : Fin 6) (P : Finset (Fin 6))
      (hm : mark i (C j)) (hu : uses i (C j) P) :
      (P = C (j+2) ∧ mark i (C (j+5))) ∨
      (P = C (j+4) ∧ mark i (C (j+1))) := by
    obtain ⟨_, hd, u, k, t, z, huk, _, hrest, htz, _, hkt, _, _⟩ :=
      hused i j (j+1) P hm hu
    change Disjoint P (C j) at hd
    change (univ \ (C j ∪ P) : Finset (Fin 6)) = {t,z} at hrest
    have hk : k ∈ C j := by
      change k ∈ ({j,j+1} : Finset (Fin 6))
      rw [← huk]
      simp
    have hout (x : Fin 6) (hx : x ∈ ({t,z} : Finset (Fin 6))) : x ∉ C j := by
      rw [← hrest] at hx
      exact fun hj => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union.mpr (Or.inl hj))
    have hP (x : Fin 6) : x ∈ P ↔ x ∉ C j ∧ x ∉ ({t,z} : Finset (Fin 6)) := by
      rw [← hrest]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hx
        exact ⟨fun hj => Finset.disjoint_left.mp hd hx hj, fun hn => hn (Or.inr hx)⟩
      · rintro ⟨hj, hn⟩
        by_contra hp
        exact hn (fun h => h.elim hj hp)
    have hEt : E k t := (hF k t).1 (hmarked i k t hkt).1.2.2
    rcases hturn j k t z hk (hout t (by simp)) (hout z (by simp)) hEt
        ((hF t z).1 htz) with ⟨he, hr⟩ | ⟨he, hr⟩
    · refine Or.inl ⟨Finset.ext (fun x => ?_), ?_⟩
      · rw [hP, hr]
        exact ((hparts j x).1).symm
      · simpa only [he] using hkt
    · refine Or.inr ⟨Finset.ext (fun x => ?_), ?_⟩
      · rw [hP, hr]
        exact ((hparts j x).2).symm
      · simpa only [he] using hkt
  have hne : ∀ j : Fin 6,
      (C (j+3) ≠ C (j+2) ∧ C (j+3) ≠ C (j+4)) ∧
      (C j ≠ C ((j+3)+2) ∧ C j ≠ C ((j+3)+4)) ∧
      (C (j+2) ≠ C (j+4) ∧ C j ≠ C ((j+2)+2)) := by
    dsimp only [C]
    decide
  have hopp (i : Fin 2) (j : Fin 6) (hj : mark i (C j)) (hk : mark i (C (j+3))) :
      False := by
    obtain ⟨⟨ha,hb⟩, ⟨hd,he⟩, _⟩ := hne j
    rcases hforce i j true hj hk with hu | hu
    · rcases husage i j _ hj hu with ⟨h,_⟩ | ⟨h,_⟩
      · exact ha h
      · exact hb h
    · rcases husage i (j+3) _ hk hu with ⟨h,_⟩ | ⟨h,_⟩
      · exact hd h
      · exact he h
  have hnoTwo (i : Fin 2) (j : Fin 6) (hj : mark i (C j)) (hk : mark i (C (j+2))) :
      False := by
    obtain ⟨_, _, ha, hb⟩ := hne j
    rcases hforce i j false hj hk with hu | hu
    · rcases husage i j _ hj hu with ⟨_,hm⟩ | ⟨h,_⟩
      · apply hopp i (j+2) hk
        simpa only [add_assoc, show (2 : Fin 6) + 3 = 5 by decide] using hm
      · exact ha h
    · rcases husage i (j+2) _ hk hu with ⟨h,_⟩ | ⟨_,hm⟩
      · exact hb h
      · apply hopp i j hj
        simpa only [add_assoc, show (2 : Fin 6) + 1 = 3 by decide] using hm
  have hchoose (i : Fin 2) (j : Fin 6) : mark i (C j) ∨ mark i (C (j+3)) := by
    have hall : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases hall i with hi | hi
    · subst i
      rcases hc j with hj | hj
      · exact Or.inl hj
      · rcases hc (j+3) with hk | hk
        · exact Or.inr hk
        · exact (hopp 1 j hj hk).elim
    · subst i
      rcases hc j with hj | hj
      · rcases hc (j+3) with hk | hk
        · exact (hopp 0 j hj hk).elim
        · exact Or.inr hk
      · exact Or.inl hj
  have hfinish (i : Fin 2) (h0 : mark i (C 0)) : False := by
    obtain ⟨P,hP⟩ := (hmarked i 0 (0+1) h0).2
    rcases husage i 0 P h0 hP with ⟨_,h5⟩ | ⟨_,h1⟩
    · rcases hchoose i 1 with h1 | h4
      · exact hnoTwo i 5 h5 h1
      · exact hnoTwo i 4 h4 h0
    · rcases hchoose i 2 with h2 | h5
      · exact hnoTwo i 0 h0 h2
      · exact hnoTwo i 5 h5 h1
  exact (hc 0).elim (hfinish 0) (hfinish 1)
private theorem three_edge_path_row
    (F : SimpleGraph (Fin 6)) (S : Finset (Fin 6))
    (mark : Fin 2 → Finset (Fin 6) → Prop)
    (uses : Fin 2 → Finset (Fin 6) → Finset (Fin 6) → Prop)
    (hbip : ∀ a b : Fin 6, F.Adj a b → a.val % 2 ≠ b.val % 2)
    (hshape : ∀ a b : Fin 6, (a ∈ S ∧ b ∈ S ∧ F.Adj a b) ↔
      (a,b) ∈ ([(0,1),(1,2),(2,3)] : List (Fin 6 × Fin 6)) ∨
      (b,a) ∈ ([(0,1),(1,2),(2,3)] : List (Fin 6 × Fin 6))) :
    let K := fun (x y : Option (Fin 6)) => match x, y with
      | none, none => False
      | none, some a => a ∈ S
      | some a, none => a ∈ S
      | some a, some b => F.Adj a b
    let edge := fun (P : Finset (Fin 6)) =>
      ∃ p q : Fin 6, P = {p,q} ∧ F.Adj p q
    (∀ a b, a ∈ S ∧ b ∈ S ∧ F.Adj a b → mark 0 {a,b} ∨ mark 1 {a,b}) →
    (∀ i a b, mark i {a,b} → (a ∈ S ∧ b ∈ S ∧ F.Adj a b) ∧
      ∃ P, uses i {a,b} P) →
    (∀ (i : Fin 2) (a b : Fin 6) (P : Finset (Fin 6)),
      mark i {a,b} → uses i {a,b} P → edge P ∧ Disjoint P {a,b} ∧
      ∃ u k t z : Fin 6, ({u,k} : Finset (Fin 6)) = {a,b} ∧ u ≠ k ∧
        (univ \ ({a,b} ∪ P) : Finset (Fin 6)) = {t,z} ∧ F.Adj t z ∧
        (z ∈ S ∨ F.Adj z u ∨ F.Adj z k) ∧ mark i {k,t} ∧ ¬ uses i {k,t} P ∧
        (F.Adj z u → uses i {u,k} {t,z} ∨ uses i {k,t} {u,z})) →
    (∀ (i : Fin 2) (a b c d : Fin 6), [a,b,c,d].Nodup →
      mark i {a,b} → mark i {c,d} →
      (let W := insert (none : Option (Fin 6))
          ((univ \ ({a,b,c} : Finset (Fin 6))).image some)
       ∃ f : Option (Fin 6) → Bool,
         ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ K x y → f x ≠ f y) →
      uses i {a,b} {c,d} ∨ uses i {c,d} {a,b}) → False := by
  intro K edge hcover hmarked hused hdisjoint
  let v (j : Fin 3) : Fin 6 := ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩
  let w (j : Fin 3) : Fin 6 := ⟨j.val + 1, by have h := j.isLt; omega⟩
  let X (j : Fin 3) : Finset (Fin 6) := {v j, w j}
  let E (a b : Fin 6) : Prop :=
    (a.val + 1 = b.val ∧ b.val ≤ 3) ∨ (b.val + 1 = a.val ∧ a.val ≤ 3)
  let O (a b : Fin 6) : Prop := a.val % 2 ≠ b.val % 2
  have hlist : ∀ a b : Fin 6,
      ((a,b) ∈ ([(0,1),(1,2),(2,3)] : List (Fin 6 × Fin 6)) ∨
       (b,a) ∈ ([(0,1),(1,2),(2,3)] : List (Fin 6 × Fin 6))) ↔ E a b := by
    dsimp only [E]
    decide
  have hD (a b : Fin 6) : (a ∈ S ∧ b ∈ S ∧ F.Adj a b) ↔ E a b :=
    (hshape a b).trans (hlist a b)
  have hSpath (z : Fin 6) (hz : z.val ≤ 3) : z ∈ S := by
    have h : ∀ a : Fin 6, a.val ≤ 3 → E a (if a.val % 2 = 0 then 1 else 2) := by
      dsimp only [E]
      decide
    exact ((hD z _).2 (h z hz)).1
  have hpar : ∀ k t z : Fin 6, E k t → O t z → ¬ O z k := by
    dsimp only [E, O]
    decide
  have hstep : ∀ (j : Fin 3) (t : Fin 6),
      (t = v j ∨ t = w j) ∨
      ((E (v j) t → (j = 1 ∧ t = 0) ∨ (j = 2 ∧ t = 1)) ∧
       (E (w j) t → (j = 0 ∧ t = 2) ∨ (j = 1 ∧ t = 3))) := by
    dsimp only [v, w, E]
    decide
  have htail : ∀ z : Fin 6,
      (z ≠ 0 → z ≠ 1 → O 2 z → z = 3 ∨ z = 5) ∧
      (z ≠ 1 → z ≠ 2 → O 0 z → (3 < z.val ∨ E 0 z) → z = 5) ∧
      (z ≠ 1 → z ≠ 2 → O 3 z → (3 < z.val ∨ E 3 z) → z = 4) ∧
      (z ≠ 2 → z ≠ 3 → O 1 z → z = 0 ∨ z = 4) := by
    intro z
    fin_cases z <;> simp [O, E]
  have hturn : ∀ (j : Fin 3) (u k t z : Fin 6),
      ({u,k} : Finset (Fin 6)) = X j → t ∉ X j → z ∉ X j →
      E k t → O t z → (z.val ≤ 3 → E t z) →
      (j = 0 ∧ u = 0 ∧ k = 1 ∧ t = 2 ∧ (z = 3 ∨ z = 5)) ∨
      (j = 1 ∧ u = 2 ∧ k = 1 ∧ t = 0 ∧ z = 5) ∨
      (j = 1 ∧ u = 1 ∧ k = 2 ∧ t = 3 ∧ z = 4) ∨
      (j = 2 ∧ u = 3 ∧ k = 2 ∧ t = 1 ∧ (z = 0 ∨ z = 4)) := by
    intro j u k t z h ht hz hE hO hzE
    have hout (x : Fin 6) (hx : x ∉ X j) : ¬ (x = v j ∨ x = w j) := by
      simpa only [X, Finset.mem_insert, Finset.mem_singleton] using hx
    have hv : v j = u ∨ v j = k := by
      have hv' : v j ∈ ({u,k} : Finset (Fin 6)) := by rw [h]; simp [X]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hv'
    have hw : w j = u ∨ w j = k := by
      have hw' : w j ∈ ({u,k} : Finset (Fin 6)) := by rw [h]; simp [X]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hw'
    have hvw : v j ≠ w j := by
      intro he
      have hval := congrArg Fin.val he
      change j.val = j.val + 1 at hval
      omega
    have hpair : (u = v j ∧ k = w j) ∨ (u = w j ∧ k = v j) := by
      rcases hv with hv | hv <;> rcases hw with hw | hw
      · exact (hvw (hv.trans hw.symm)).elim
      · exact Or.inl ⟨hv.symm, hw.symm⟩
      · exact Or.inr ⟨hw.symm, hv.symm⟩
      · exact (hvw (hv.trans hw.symm)).elim
    have hs := (hstep j t).resolve_left (hout t ht)
    have hzv : z ≠ v j := fun he => hout z hz (Or.inl he)
    have hzw : z ≠ w j := fun he => hout z hz (Or.inr he)
    have hzcase : 3 < z.val ∨ E t z := by
      by_cases hzle : z.val ≤ 3
      · exact Or.inr (hzE hzle)
      · exact Or.inl (Nat.lt_of_not_ge hzle)
    rcases htail z with ⟨h₀, h₁, h₂, h₃⟩
    rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases hs.2 hE with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl,rfl,rfl,h₀ hzv hzw hO⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,h₂ hzv hzw hO hzcase⟩))
    · rcases hs.1 hE with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,h₁ hzv hzw hO hzcase⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,h₃ hzv hzw hO⟩))
  have h01 : ({1,0} : Finset (Fin 6)) = X 0 := by
    dsimp only [X, v, w]
    decide
  have h12 : ({2,1} : Finset (Fin 6)) = X 1 := by
    dsimp only [X, v, w]
    decide
  have h23 : ({3,2} : Finset (Fin 6)) = X 2 := by
    dsimp only [X, v, w]
    decide
  have hdata (i : Fin 2) (j : Fin 3) (P : Finset (Fin 6))
      (hm : mark i (X j)) (hu : uses i (X j) P) :
      match j.val with
      | 0 => mark i (X 1) ∧
          (P = {4,5} ∨ (P = {3,4} ∧ ¬ uses i (X 1) {3,4} ∧
            (uses i (X 0) {2,5} ∨ uses i (X 1) {0,5})))
      | 1 => (P = {3,4} ∧ mark i (X 0) ∧
            (uses i (X 1) {0,5} ∨ uses i (X 0) {2,5})) ∨
          (P = {0,5} ∧ mark i (X 2) ∧
            (uses i (X 1) {3,4} ∨ uses i (X 2) {1,4}))
      | _ => mark i (X 1) ∧
          (P = {4,5} ∨ (P = {0,5} ∧ ¬ uses i (X 1) {0,5} ∧
            (uses i (X 2) {1,4} ∨ uses i (X 1) {3,4}))) := by
    obtain ⟨_, hd, u, k, t, z, huk, _, hrest, htz, hz, hkt, hn, hf⟩ :=
      hused i (v j) (w j) P hm hu
    change Disjoint P (X j) at hd
    change (univ \ (X j ∪ P) : Finset (Fin 6)) = {t,z} at hrest
    have hx (x : Fin 6) : x ∈ ({t,z} : Finset (Fin 6)) ↔ x ∉ X j ∧ x ∉ P := by
      rw [← hrest]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    have hp : P = univ \ (X j ∪ {t,z}) := by
      ext x
      have hn' : x ∈ P → x ∉ X j :=
        fun hp' hj => Finset.disjoint_left.mp hd hp' hj
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, hx]
      tauto
    have htS := (hmarked i k t hkt).1
    have hkt' := (hD k t).1 htS
    have htz' : O t z := hbip t z htz
    have hz' : E t z ∨ F.Adj z u := by
      rcases hz with hs | ha | ha
      · exact Or.inl ((hD t z).1 ⟨htS.2.1, hs, htz⟩)
      · exact Or.inr ha
      · exact (hpar k t z hkt' htz' (hbip z k ha)).elim
    have hzE (h : z.val ≤ 3) : E t z :=
      (hD t z).1 ⟨htS.2.1, hSpath z h, htz⟩
    rcases hturn j u k t z huk ((hx t).1 (by simp)).1
        ((hx z).1 (by simp)).1 hkt' htz' hzE with
      ⟨rfl,rfl,rfl,rfl,hz₀⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,hz₂⟩
    · rcases hz₀ with rfl | rfl
      · exact ⟨hkt, Or.inl (hp.trans (by dsimp only [X, v, w]; decide))⟩
      · have ha : F.Adj 5 0 := hz'.resolve_left (by dsimp only [E]; decide)
        have hPeq : P = {3,4} := hp.trans (by dsimp only [X, v, w]; decide)
        rw [hPeq] at hn
        exact ⟨hkt, Or.inr ⟨hPeq, hn, hf ha⟩⟩
    · have ha : F.Adj 5 2 := hz'.resolve_left (by dsimp only [E]; decide)
      exact Or.inl ⟨hp.trans (by dsimp only [X, v, w]; decide),
        by simpa only [h01] using hkt, by simpa only [h01, h12] using hf ha⟩
    · have ha : F.Adj 4 1 := hz'.resolve_left (by dsimp only [E]; decide)
      exact Or.inr ⟨hp.trans (by dsimp only [X, v, w]; decide), hkt, hf ha⟩
    · rcases hz₂ with rfl | rfl
      · exact ⟨by simpa only [h12] using hkt,
          Or.inl (hp.trans (by dsimp only [X, v, w]; decide))⟩
      · have ha : F.Adj 4 3 := hz'.resolve_left (by dsimp only [E]; decide)
        have hPeq : P = {0,5} := hp.trans (by dsimp only [X, v, w]; decide)
        rw [hPeq] at hn
        exact ⟨by simpa only [h12] using hkt,
          Or.inr ⟨hPeq, by simpa only [h12] using hn, by simpa only [h12, h23] using hf ha⟩⟩
  have hbanL (i : Fin 2) (hm : mark i (X 0)) : ¬ uses i (X 0) {2,5} := by
    intro hu
    rcases (hdata i 0 _ hm hu).2 with h | ⟨h, _, _⟩
    · exact (show ({2,5} : Finset (Fin 6)) ≠ {4,5} by decide) h
    · exact (show ({2,5} : Finset (Fin 6)) ≠ {3,4} by decide) h
  have hbanR (i : Fin 2) (hm : mark i (X 2)) : ¬ uses i (X 2) {1,4} := by
    intro hu
    rcases (hdata i 2 _ hm hu).2 with h | ⟨h, _, _⟩
    · exact (show ({1,4} : Finset (Fin 6)) ≠ {4,5} by decide) h
    · exact (show ({1,4} : Finset (Fin 6)) ≠ {0,5} by decide) h
  have hmidL (i : Fin 2) (hm : mark i (X 1)) (hu : uses i (X 1) {3,4}) :
      mark i (X 0) ∧ uses i (X 1) {0,5} := by
    rcases hdata i 1 _ hm hu with ⟨_, h, hf⟩ | ⟨he, _, _⟩
    · exact ⟨h, hf.resolve_right (hbanL i h)⟩
    · exact ((show ({3,4} : Finset (Fin 6)) ≠ {0,5} by decide) he).elim
  have hmidR (i : Fin 2) (hm : mark i (X 1)) (hu : uses i (X 1) {0,5}) :
      mark i (X 2) ∧ uses i (X 1) {3,4} := by
    rcases hdata i 1 _ hm hu with ⟨he, _, _⟩ | ⟨_, h, hf⟩
    · exact ((show ({0,5} : Finset (Fin 6)) ≠ {3,4} by decide) he).elim
    · exact ⟨h, hf.resolve_right (hbanR i h)⟩
  have hleft (i : Fin 2) (P : Finset (Fin 6)) (hm : mark i (X 0))
      (hu : uses i (X 0) P) : P = {4,5} ∧ mark i (X 1) := by
    rcases hdata i 0 P hm hu with ⟨h, hP | ⟨_, hn, hf⟩⟩
    · exact ⟨hP, h⟩
    · exact (hn (hmidR i h (hf.resolve_left (hbanL i hm))).2).elim
  have hright (i : Fin 2) (P : Finset (Fin 6)) (hm : mark i (X 2))
      (hu : uses i (X 2) P) : P = {4,5} := by
    rcases hdata i 2 P hm hu with ⟨h, hP | ⟨_, hn, hf⟩⟩
    · exact hP
    · exact (hn (hmidL i h (hf.resolve_left (hbanR i hm))).2).elim
  have hS3 : (3 : Fin 6) ∈ S := hSpath 3 (by decide)
  have hfinish (i : Fin 2) (h0 : mark i (X 0)) : False := by
    obtain ⟨P, hu⟩ := (hmarked i 0 1 h0).2
    obtain ⟨hP, h1⟩ := hleft i P h0 hu
    rw [hP] at hu
    have h45 : F.Adj 4 5 := by
      obtain ⟨p, q, hpq, ha⟩ := (hused i 0 1 {4,5} h0 hu).1
      have hc : ∀ p q : Fin 6, ({4,5} : Finset (Fin 6)) = {p,q} →
          (p = 4 ∧ q = 5) ∨ (p = 5 ∧ q = 4) := by decide
      rcases hc p q hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ha
      · exact ha.symm
    have h2 : mark i (X 2) := by
      obtain ⟨Q, hQ⟩ := (hmarked i 1 2 h1).2
      rcases hdata i 1 Q h1 hQ with ⟨he, _, _⟩ | ⟨_, hm, _⟩
      · rw [he] at hQ
        exact (hmidR i h1 (hmidL i h1 hQ).2).1
      · exact hm
    have hW : insert (none : Option (Fin 6))
        ((univ \ ({0,1,2} : Finset (Fin 6))).image some) =
        {none, some 3, some 4, some 5} := by decide
    have hf : ∃ f : Option (Fin 6) → Bool,
        ∀ x ∈ ({none, some 3, some 4, some 5} : Finset (Option (Fin 6))),
          ∀ y ∈ ({none, some 3, some 4, some 5} : Finset (Option (Fin 6))),
            x ≠ y → ¬ K x y → f x ≠ f y := by
      refine ⟨fun x => decide (x = some 4 ∨ x = some 5), ?_⟩
      intro x hx y hy hxy hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl <;>
        first
        | exact (hxy rfl).elim
        | exact (hne hS3).elim
        | exact (hne h45).elim
        | exact (hne h45.symm).elim
        | decide
    have hn : ([0,1,2,3] : List (Fin 6)).Nodup := by decide
    rcases hdisjoint i 0 1 2 3 hn h0 h2 (by rw [hW]; exact hf) with hl | hr
    · exact (show ({2,3} : Finset (Fin 6)) ≠ {4,5} by decide) (hleft i _ h0 hl).1
    · exact (show ({0,1} : Finset (Fin 6)) ≠ {4,5} by decide) (hright i _ h2 hr)
  exact (hcover 0 1 ((hD 0 1).2 (by dsimp only [E]; decide))).elim
    (hfinish 0) (hfinish 1)

private theorem four_edge_path_row
    (F : SimpleGraph (Fin 6)) (S : Finset (Fin 6))
    (mark : Fin 2 → Finset (Fin 6) → Prop)
    (uses : Fin 2 → Finset (Fin 6) → Finset (Fin 6) → Prop)
    (hbip : ∀ a b : Fin 6, F.Adj a b → a.val % 2 ≠ b.val % 2)
    (hshape : ∀ a b : Fin 6, (a ∈ S ∧ b ∈ S ∧ F.Adj a b) ↔
      (a,b) ∈ ([(0,1),(1,2),(2,3),(3,4)] : List (Fin 6 × Fin 6)) ∨
      (b,a) ∈ ([(0,1),(1,2),(2,3),(3,4)] : List (Fin 6 × Fin 6))) :
    let K := fun (x y : Option (Fin 6)) => match x, y with
      | none, none => False
      | none, some a => a ∈ S
      | some a, none => a ∈ S
      | some a, some b => F.Adj a b
    let edge := fun (P : Finset (Fin 6)) =>
      ∃ p q : Fin 6, P = {p,q} ∧ F.Adj p q
    (∀ a b, a ∈ S ∧ b ∈ S ∧ F.Adj a b → mark 0 {a,b} ∨ mark 1 {a,b}) →
    (∀ i a b, mark i {a,b} → (a ∈ S ∧ b ∈ S ∧ F.Adj a b) ∧
      ∃ P, uses i {a,b} P) →
    (∀ (i : Fin 2) (a b : Fin 6) (P : Finset (Fin 6)),
      mark i {a,b} → uses i {a,b} P → edge P ∧ Disjoint P {a,b} ∧
      ∃ u k t z : Fin 6, ({u,k} : Finset (Fin 6)) = {a,b} ∧ u ≠ k ∧
        (univ \ ({a,b} ∪ P) : Finset (Fin 6)) = {t,z} ∧ F.Adj t z ∧
        (z ∈ S ∨ F.Adj z u ∨ F.Adj z k) ∧ mark i {k,t} ∧ ¬ uses i {k,t} P ∧
        (F.Adj z u → uses i {u,k} {t,z} ∨ uses i {k,t} {u,z})) →
    (∀ (i : Fin 2) (a b c d : Fin 6), [a,b,c,d].Nodup →
      mark i {a,b} → mark i {c,d} →
      (let W := insert (none : Option (Fin 6))
          ((univ \ ({a,b,c} : Finset (Fin 6))).image some)
       ∃ f : Option (Fin 6) → Bool,
         ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ K x y → f x ≠ f y) →
      uses i {a,b} {c,d} ∨ uses i {c,d} {a,b}) → False := by
  intro K edge hcover hmarked hused hdisjoint
  let v (j : Fin 4) : Fin 6 := ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩
  let w (j : Fin 4) : Fin 6 := ⟨j.val + 1, by have h := j.isLt; omega⟩
  let X (j : Fin 4) : Finset (Fin 6) := {v j, w j}
  let E (a b : Fin 6) : Prop :=
    (a.val + 1 = b.val ∧ b.val ≤ 4) ∨ (b.val + 1 = a.val ∧ a.val ≤ 4)
  let O (a b : Fin 6) : Prop := a.val % 2 ≠ b.val % 2
  have hlist : ∀ a b : Fin 6,
      ((a,b) ∈ ([(0,1),(1,2),(2,3),(3,4)] : List (Fin 6 × Fin 6)) ∨
       (b,a) ∈ ([(0,1),(1,2),(2,3),(3,4)] : List (Fin 6 × Fin 6))) ↔ E a b := by
    dsimp only [E]
    decide
  have hD (a b : Fin 6) : (a ∈ S ∧ b ∈ S ∧ F.Adj a b) ↔ E a b :=
    (hshape a b).trans (hlist a b)
  have hSpath (z : Fin 6) (hz : z.val ≤ 4) : z ∈ S := by
    have h : ∀ a : Fin 6, a.val ≤ 4 →
        E a (if a.val = 4 then 3 else if a.val % 2 = 0 then 1 else 2) := by
      dsimp only [E]
      decide
    exact ((hD z _).2 (h z hz)).1
  have hpar : ∀ k t z : Fin 6, E k t → O t z → ¬ O z k := by
    dsimp only [E, O]
    decide
  have hstep : ∀ (j : Fin 4) (t : Fin 6),
      (t = v j ∨ t = w j) ∨
      ((E (v j) t → (j = 1 ∧ t = 0) ∨ (j = 2 ∧ t = 1) ∨ (j = 3 ∧ t = 2)) ∧
       (E (w j) t → (j = 0 ∧ t = 2) ∨ (j = 1 ∧ t = 3) ∨ (j = 2 ∧ t = 4))) := by
    dsimp only [v, w, E]
    decide
  have htail : ∀ z : Fin 6,
      (z ≠ 0 → z ≠ 1 → O 2 z → z = 3 ∨ z = 5) ∧
      (z ≠ 1 → z ≠ 2 → O 0 z → (4 < z.val ∨ E 0 z) → z = 5) ∧
      (z ≠ 1 → z ≠ 2 → O 3 z → (4 < z.val ∨ E 3 z) → z = 4) ∧
      (z ≠ 2 → z ≠ 3 → O 1 z → (4 < z.val ∨ E 1 z) → z = 0) ∧
      (z ≠ 2 → z ≠ 3 → O 4 z → (4 < z.val ∨ E 4 z) → z = 5) ∧
      (z ≠ 3 → z ≠ 4 → O 2 z → z = 1 ∨ z = 5) := by
    intro z
    fin_cases z <;> simp [O, E]
  have hturn : ∀ (j : Fin 4) (u k t z : Fin 6),
      ({u,k} : Finset (Fin 6)) = X j → t ∉ X j → z ∉ X j →
      E k t → O t z → (z.val ≤ 4 → E t z) →
      (j = 0 ∧ u = 0 ∧ k = 1 ∧ t = 2 ∧ (z = 3 ∨ z = 5)) ∨
      (j = 1 ∧ u = 2 ∧ k = 1 ∧ t = 0 ∧ z = 5) ∨
      (j = 1 ∧ u = 1 ∧ k = 2 ∧ t = 3 ∧ z = 4) ∨
      (j = 2 ∧ u = 3 ∧ k = 2 ∧ t = 1 ∧ z = 0) ∨
      (j = 2 ∧ u = 2 ∧ k = 3 ∧ t = 4 ∧ z = 5) ∨
      (j = 3 ∧ u = 4 ∧ k = 3 ∧ t = 2 ∧ (z = 1 ∨ z = 5)) := by
    intro j u k t z h ht hz hE hO hzE
    have hout (x : Fin 6) (hx : x ∉ X j) : ¬ (x = v j ∨ x = w j) := by
      simpa only [X, Finset.mem_insert, Finset.mem_singleton] using hx
    have hv : v j = u ∨ v j = k := by
      have hv' : v j ∈ ({u,k} : Finset (Fin 6)) := by rw [h]; simp [X]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hv'
    have hw : w j = u ∨ w j = k := by
      have hw' : w j ∈ ({u,k} : Finset (Fin 6)) := by rw [h]; simp [X]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hw'
    have hvw : v j ≠ w j := by
      intro he
      have hval := congrArg Fin.val he
      change j.val = j.val + 1 at hval
      omega
    have hpair : (u = v j ∧ k = w j) ∨ (u = w j ∧ k = v j) := by
      rcases hv with hv | hv <;> rcases hw with hw | hw
      · exact (hvw (hv.trans hw.symm)).elim
      · exact Or.inl ⟨hv.symm, hw.symm⟩
      · exact Or.inr ⟨hw.symm, hv.symm⟩
      · exact (hvw (hv.trans hw.symm)).elim
    have hs := (hstep j t).resolve_left (hout t ht)
    have hzv : z ≠ v j := fun he => hout z hz (Or.inl he)
    have hzw : z ≠ w j := fun he => hout z hz (Or.inr he)
    have hzcase : 4 < z.val ∨ E t z := by
      by_cases hzle : z.val ≤ 4
      · exact Or.inr (hzE hzle)
      · exact Or.inl (Nat.lt_of_not_ge hzle)
    rcases htail z with ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩
    rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases hs.2 hE with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl,rfl,rfl,h₀ hzv hzw hO⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,h₂ hzv hzw hO hzcase⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,h₄ hzv hzw hO hzcase⟩))))
    · rcases hs.1 hE with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,h₁ hzv hzw hO hzcase⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,h₃ hzv hzw hO hzcase⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,h₅ hzv hzw hO⟩))))
  have h01 : ({1,0} : Finset (Fin 6)) = X 0 := by dsimp only [X, v, w]; decide
  have h12 : ({2,1} : Finset (Fin 6)) = X 1 := by dsimp only [X, v, w]; decide
  have h23 : ({3,2} : Finset (Fin 6)) = X 2 := by dsimp only [X, v, w]; decide
  have h34 : ({4,3} : Finset (Fin 6)) = X 3 := by dsimp only [X, v, w]; decide
  have hdata (i : Fin 2) (j : Fin 4) (P : Finset (Fin 6))
      (hm : mark i (X j)) (hu : uses i (X j) P) :
      match j.val with
      | 0 => mark i (X 1) ∧ (P = {4,5} ∨ (P = {3,4} ∧ ¬ uses i (X 1) {3,4}))
      | 1 => (P = {3,4} ∧ (uses i (X 1) {0,5} ∨ uses i (X 0) {2,5})) ∨
          (P = {0,5} ∧ mark i (X 2))
      | 2 => (P = {4,5} ∧ mark i (X 1)) ∨ (P = {0,1} ∧ mark i (X 3))
      | _ => mark i (X 2) ∧ (P = {0,5} ∨ (P = {0,1} ∧ ¬ uses i (X 2) {0,1})) := by
    obtain ⟨_, hd, u, k, t, z, huk, _, hrest, htz, hz, hkt, hn, hf⟩ :=
      hused i (v j) (w j) P hm hu
    change Disjoint P (X j) at hd
    change (univ \ (X j ∪ P) : Finset (Fin 6)) = {t,z} at hrest
    have hx (x : Fin 6) : x ∈ ({t,z} : Finset (Fin 6)) ↔ x ∉ X j ∧ x ∉ P := by
      rw [← hrest]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    have hp : P = univ \ (X j ∪ {t,z}) := by
      ext x
      have hn' : x ∈ P → x ∉ X j :=
        fun hp' hj => Finset.disjoint_left.mp hd hp' hj
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, hx]
      tauto
    have htS := (hmarked i k t hkt).1
    have hkt' := (hD k t).1 htS
    have htz' : O t z := hbip t z htz
    have hz' : E t z ∨ F.Adj z u := by
      rcases hz with hs | ha | ha
      · exact Or.inl ((hD t z).1 ⟨htS.2.1, hs, htz⟩)
      · exact Or.inr ha
      · exact (hpar k t z hkt' htz' (hbip z k ha)).elim
    have hzE (h : z.val ≤ 4) : E t z :=
      (hD t z).1 ⟨htS.2.1, hSpath z h, htz⟩
    rcases hturn j u k t z huk ((hx t).1 (by simp)).1
        ((hx z).1 (by simp)).1 hkt' htz' hzE with
      ⟨rfl,rfl,rfl,rfl,hz₀⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,hz₃⟩
    · rcases hz₀ with rfl | rfl
      · exact ⟨hkt, Or.inl (hp.trans (by dsimp only [X, v, w]; decide))⟩
      · have hPeq : P = {3,4} := hp.trans (by dsimp only [X, v, w]; decide)
        rw [hPeq] at hn
        exact ⟨hkt, Or.inr ⟨hPeq, hn⟩⟩
    · have ha : F.Adj 5 2 := hz'.resolve_left (by dsimp only [E]; decide)
      exact Or.inl ⟨hp.trans (by dsimp only [X, v, w]; decide),
        by simpa only [h01, h12] using hf ha⟩
    · exact Or.inr ⟨hp.trans (by dsimp only [X, v, w]; decide), hkt⟩
    · exact Or.inl ⟨hp.trans (by dsimp only [X, v, w]; decide),
        by simpa only [h12] using hkt⟩
    · exact Or.inr ⟨hp.trans (by dsimp only [X, v, w]; decide), hkt⟩
    · rcases hz₃ with rfl | rfl
      · exact ⟨by simpa only [h23] using hkt,
          Or.inl (hp.trans (by dsimp only [X, v, w]; decide))⟩
      · have hPeq : P = {0,1} := hp.trans (by dsimp only [X, v, w]; decide)
        rw [hPeq] at hn
        exact ⟨by simpa only [h23] using hkt,
          Or.inr ⟨hPeq, by simpa only [h23] using hn⟩⟩
  have htri (i : Fin 2) (a b c d p q : Fin 6)
      (hn : [a,b,c,d].Nodup)
      (hm1 : mark i {a,b}) (hm2 : mark i {c,d})
      (hW : univ \ ({a,b,c} : Finset (Fin 6)) = {p,q,5})
      (hp5 : p ≠ 5) (hq5 : q ≠ 5)
      (hpq : p ∈ S ∧ q ∈ S ∧ F.Adj p q) :
      uses i {a,b} {c,d} ∨ uses i {c,d} {a,b} := by
    refine hdisjoint i a b c d hn hm1 hm2 ⟨fun x => decide (x = some 5), ?_⟩
    have hW' : insert (none : Option (Fin 6))
        ((univ \ ({a,b,c} : Finset (Fin 6))).image some) =
        {none, some p, some q, some 5} := by
      rw [hW]
      simp [Finset.image_insert, Finset.image_singleton]
    intro x hx y hy hxy hne
    rw [hW'] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      first
      | exact (hxy rfl).elim
      | exact (hne hpq.1).elim
      | exact (hne hpq.2.1).elim
      | exact (hne hpq.2.2).elim
      | exact (hne hpq.2.2.symm).elim
      | simp [hp5, hq5]
  have hfinish (i : Fin 2) (h0 : mark i (X 0)) : False := by
    obtain ⟨P0, hP0⟩ := (hmarked i 0 1 h0).2
    have h1 : mark i (X 1) := (hdata i 0 P0 h0 hP0).1
    have h0_no25 : ¬ uses i (X 0) {2,5} := by
      intro hu
      rcases (hdata i 0 _ h0 hu).2 with h | ⟨h, _⟩
      · exact (show ({2,5} : Finset (Fin 6)) ≠ {4,5} by decide) h
      · exact (show ({2,5} : Finset (Fin 6)) ≠ {3,4} by decide) h
    have h0_no23 : ¬ uses i (X 0) (X 2) := by
      intro hu
      rcases (hdata i 0 _ h0 hu).2 with h | ⟨h, _⟩
      · exact (show (X 2 : Finset (Fin 6)) ≠ {4,5} by dsimp [X, v, w]; decide) h
      · exact (show (X 2 : Finset (Fin 6)) ≠ {3,4} by dsimp [X, v, w]; decide) h
    have h2 : mark i (X 2) := by
      obtain ⟨Q, hQ⟩ := (hmarked i 1 2 h1).2
      rcases hdata i 1 Q h1 hQ with ⟨_, hf⟩ | ⟨_, hm2⟩
      · have h1_05 : uses i (X 1) {0,5} := hf.resolve_right h0_no25
        rcases hdata i 1 {0,5} h1 h1_05 with ⟨he, _⟩ | ⟨_, hm2⟩
        · exact ((show ({0,5} : Finset (Fin 6)) ≠ {3,4} by decide) he).elim
        · exact hm2
      · exact hm2
    have h20 : uses i (X 2) (X 0) := by
      have hd := htri i 0 1 2 3 3 4 (by decide) h0 h2 (by decide) (by decide) (by decide)
        ((hD 3 4).2 (by dsimp only [E]; decide))
      exact hd.resolve_left h0_no23
    have h3 : mark i (X 3) := by
      rcases hdata i 2 (X 0) h2 h20 with ⟨he, _⟩ | ⟨_, hm3⟩
      · exact ((show (X 0 : Finset (Fin 6)) ≠ {4,5} by dsimp [X, v, w]; decide) he).elim
      · exact hm3
    have h3_no12 : ¬ uses i (X 3) (X 1) := by
      intro hu
      rcases (hdata i 3 _ h3 hu).2 with h | ⟨h, _⟩
      · exact (show (X 1 : Finset (Fin 6)) ≠ {0,5} by dsimp [X, v, w]; decide) h
      · exact (show (X 1 : Finset (Fin 6)) ≠ {0,1} by dsimp [X, v, w]; decide) h
    have h13 : uses i (X 1) (X 3) := by
      have h3' : mark i {4,3} := by simpa only [h34] using h3
      have h1' : mark i {2,1} := by simpa only [h12] using h1
      have hd := htri i 4 3 2 1 0 1 (by decide) h3' h1' (by decide) (by decide) (by decide)
        ((hD 0 1).2 (by dsimp only [E]; decide))
      simpa only [h34, h12] using hd.resolve_left (by simpa only [h34, h12] using h3_no12)
    have h0_no34 : ¬ uses i (X 0) (X 3) := by
      intro hu
      rcases (hdata i 0 (X 3) h0 hu).2 with he | ⟨_, hn⟩
      · exact (show (X 3 : Finset (Fin 6)) ≠ {4,5} by dsimp [X, v, w]; decide) he
      · exact hn h13
    have h30 : uses i (X 3) (X 0) := by
      have hd := htri i 3 4 0 1 1 2 (by decide) h3 h0 (by decide) (by decide) (by decide)
        ((hD 1 2).2 (by dsimp only [E]; decide))
      exact hd.resolve_right h0_no34
    rcases (hdata i 3 (X 0) h3 h30).2 with he | ⟨_, hn⟩
    · exact (show (X 0 : Finset (Fin 6)) ≠ {0,5} by dsimp [X, v, w]; decide) he
    · exact hn h20
  exact (hcover 0 1 ((hD 0 1).2 (by dsimp only [E]; decide))).elim
    (hfinish 0) (hfinish 1)

private theorem star_row
    (F : SimpleGraph (Fin 6)) (S : Finset (Fin 6))
    (mark : Fin 2 → Finset (Fin 6) → Prop)
    (uses : Fin 2 → Finset (Fin 6) → Finset (Fin 6) → Prop)
    (hbip : ∀ a b : Fin 6, F.Adj a b →
      (a ∈ ({0,4,5} : Finset (Fin 6)) ∧ b ∈ ({1,2,3} : Finset (Fin 6))) ∨
      (a ∈ ({1,2,3} : Finset (Fin 6)) ∧ b ∈ ({0,4,5} : Finset (Fin 6))))
    (hshape : ∀ a b : Fin 6, (a ∈ S ∧ b ∈ S ∧ F.Adj a b) ↔
      (a,b) ∈ ([(0,1),(0,2),(0,3)] : List (Fin 6 × Fin 6)) ∨
      (b,a) ∈ ([(0,1),(0,2),(0,3)] : List (Fin 6 × Fin 6))) :
    let edge := fun (P : Finset (Fin 6)) =>
      ∃ p q : Fin 6, P = {p,q} ∧ F.Adj p q
    (∀ a b, a ∈ S ∧ b ∈ S ∧ F.Adj a b → mark 0 {a,b} ∨ mark 1 {a,b}) →
    (∀ i a b, mark i {a,b} → (a ∈ S ∧ b ∈ S ∧ F.Adj a b) ∧
      ∃ P, uses i {a,b} P) →
    (∀ (i : Fin 2) (a b : Fin 6) (P : Finset (Fin 6)),
      mark i {a,b} → uses i {a,b} P → edge P ∧ Disjoint P {a,b} ∧
      ∃ u k t z : Fin 6, ({u,k} : Finset (Fin 6)) = {a,b} ∧ u ≠ k ∧
        (univ \ ({a,b} ∪ P) : Finset (Fin 6)) = {t,z} ∧ F.Adj t z ∧
        (z ∈ S ∨ F.Adj z u ∨ F.Adj z k) ∧ mark i {k,t} ∧ ¬ uses i {k,t} P ∧
        (F.Adj z u → uses i {u,k} {t,z} ∨ uses i {k,t} {u,z})) →
    (∀ (i : Fin 2) (a b : Fin 6), (a ∈ S ∧ b ∈ S ∧ F.Adj a b) →
      ∃ tag : Fin 6 → Bool,
        ∀ X Y : Finset (Fin 6), mark i X → Disjoint X Y → edge Y →
        (∃ e : Bool, (∀ x ∈ X \ {a,b}, tag x = e) ∧ (∀ y ∈ Y \ {a,b}, tag y = !e)) →
        uses i X Y) →
    False := by
  intro edge hcover hmarked hused hstar_rule
  let E (a b : Fin 6) : Prop :=
    (a = 0 ∧ b ∈ ({1,2,3} : Finset (Fin 6))) ∨
    (b = 0 ∧ a ∈ ({1,2,3} : Finset (Fin 6)))
  have hlist : ∀ a b : Fin 6,
      ((a,b) ∈ ([(0,1),(0,2),(0,3)] : List (Fin 6 × Fin 6)) ∨
       (b,a) ∈ ([(0,1),(0,2),(0,3)] : List (Fin 6 × Fin 6))) ↔ E a b := by
    dsimp only [E]
    decide
  have hD (a b : Fin 6) : (a ∈ S ∧ b ∈ S ∧ F.Adj a b) ↔ E a b :=
    (hshape a b).trans (hlist a b)
  have hS123 : ∀ x : Fin 6, x ∈ ({1,2,3} : Finset (Fin 6)) → x ∈ S := by
    intro x hx
    exact ((hD 0 x).2 (Or.inl ⟨rfl, hx⟩)).2.1
  have hnotS (x : Fin 6) (hx : x ∈ ({1,2,3} : Finset (Fin 6)))
      (z : Fin 6) (hz : z ∈ ({4,5} : Finset (Fin 6))) (ha : F.Adj x z) : z ∉ S := by
    intro hzS
    have hE := (hD x z).1 ⟨hS123 x hx, hzS, ha⟩
    have hno : ∀ x z : Fin 6, x ∈ ({1,2,3} : Finset (Fin 6)) →
        z ∈ ({4,5} : Finset (Fin 6)) → ¬ E x z := by
      dsimp only [E]
      decide
    exact hno x z hx hz hE
  have hnotAdj0 (z : Fin 6) (hz : z ∈ ({4,5} : Finset (Fin 6))) : ¬ F.Adj z 0 := by
    intro ha
    have hno : ∀ z : Fin 6, z ∈ ({4,5} : Finset (Fin 6)) →
        ¬ ((z ∈ ({0,4,5} : Finset (Fin 6)) ∧ (0 : Fin 6) ∈ ({1,2,3} : Finset (Fin 6))) ∨
           (z ∈ ({1,2,3} : Finset (Fin 6)) ∧ (0 : Fin 6) ∈ ({0,4,5} : Finset (Fin 6)))) := by
      decide
    exact hno z hz (hbip z 0 ha)
  have hstep (i : Fin 2) (x y v z w : Fin 6)
      (hx : x ∈ ({1,2,3} : Finset (Fin 6)))
      (hy : y ∈ ({1,2,3} : Finset (Fin 6))) (hxy : x ≠ y)
      (hv : v ∈ ({1,2,3} : Finset (Fin 6))) (hvx : v ≠ x) (hvy : v ≠ y)
      (hz : z ∈ ({4,5} : Finset (Fin 6)))
      (hw : w ∈ ({4,5} : Finset (Fin 6))) (hzw : z ≠ w)
      (hm : mark i {0,x}) (hu : uses i {0,x} {y,z}) :
      F.Adj y z ∧ F.Adj v w ∧ F.Adj x w ∧
      mark i {0,v} ∧ ¬ uses i {0,v} {y,z} ∧
      (uses i {0,x} {v,w} ∨ uses i {0,v} {x,w}) := by
    obtain ⟨hedge, _, u, k, t, z', huk, hukne, hrest, htz', hz', hkt, hn, hf⟩ :=
      hused i 0 x {y,z} hm hu
    have hyz : F.Adj y z := by
      rcases hedge with ⟨p, q, hpq, hpqa⟩
      have heq : ∀ p q : Fin 6, ({y,z} : Finset (Fin 6)) = {p,q} →
          (p = y ∧ q = z) ∨ (p = z ∧ q = y) := by
        intro p q hpq'
        have hp : p ∈ ({y,z} : Finset (Fin 6)) := by rw [hpq']; simp
        have hq : q ∈ ({y,z} : Finset (Fin 6)) := by rw [hpq']; simp
        have hy' : y ∈ ({p,q} : Finset (Fin 6)) := by rw [← hpq']; simp
        have hz' : z ∈ ({p,q} : Finset (Fin 6)) := by rw [← hpq']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hy' hz'
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact (by rcases hz' with h | h <;> exact Or.inl ⟨rfl, h.symm⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (by rcases hy' with h | h <;> exact Or.inr ⟨rfl, h.symm⟩)
      rcases heq p q hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hpqa
      · exact hpqa.symm
    have hEkt : E k t := (hD k t).1 (hmarked i k t hkt).1
    have htin : t ∈ ({t,z'} : Finset (Fin 6)) := by simp
    have hzin : z' ∈ ({t,z'} : Finset (Fin 6)) := by simp
    rw [← hrest] at htin hzin
    have ht0 : t ≠ 0 := fun h => (Finset.mem_sdiff.mp htin).2
      (Finset.mem_union.mpr (Or.inl (by simp [h])))
    have hk0 : k = 0 := by
      rcases hEkt with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rfl
      · exact (ht0 rfl).elim
    have hu_x : u = x := by
      have huin : u ∈ ({0,x} : Finset (Fin 6)) := by rw [← huk]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at huin
      rcases huin with rfl | rfl
      · exact (hukne hk0.symm).elim
      · rfl
    subst k
    subst u
    have htv : t = v := by
      have ht123 : t ∈ ({1,2,3} : Finset (Fin 6)) := by
        rcases hEkt with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (ht0 h).elim
      have htx : t ≠ x := fun h => (Finset.mem_sdiff.mp htin).2
        (Finset.mem_union.mpr (Or.inl (by simp [h])))
      have hty : t ≠ y := fun h => (Finset.mem_sdiff.mp htin).2
        (Finset.mem_union.mpr (Or.inr (by simp [h])))
      have hmem123 : ∀ a : Fin 6, a ∈ ({1,2,3} : Finset (Fin 6)) → 1 ≤ a.val ∧ a.val ≤ 3 := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> decide
      have hx' := hmem123 x hx
      have hy' := hmem123 y hy
      have hv' := hmem123 v hv
      have ht' := hmem123 t ht123
      have h1 : v.val ≠ x.val := Fin.val_ne_of_ne hvx
      have h2 : v.val ≠ y.val := Fin.val_ne_of_ne hvy
      have h3 : t.val ≠ x.val := Fin.val_ne_of_ne htx
      have h4 : t.val ≠ y.val := Fin.val_ne_of_ne hty
      have h5 : x.val ≠ y.val := Fin.val_ne_of_ne hxy
      exact Fin.ext (by omega)
    subst t
    have hzw' : z' = w := by
      have hz0 : z' ≠ 0 := fun h => (Finset.mem_sdiff.mp hzin).2
        (Finset.mem_union.mpr (Or.inl (by simp [h])))
      have hzx : z' ≠ x := fun h => (Finset.mem_sdiff.mp hzin).2
        (Finset.mem_union.mpr (Or.inl (by simp [h])))
      have hzy : z' ≠ y := fun h => (Finset.mem_sdiff.mp hzin).2
        (Finset.mem_union.mpr (Or.inr (by simp [h])))
      have hzz : z' ≠ z := fun h => (Finset.mem_sdiff.mp hzin).2
        (Finset.mem_union.mpr (Or.inr (by simp [h])))
      have hzt : z' ≠ v := (F.ne_of_adj htz').symm
      have hmem123 : ∀ a : Fin 6, a ∈ ({1,2,3} : Finset (Fin 6)) → 1 ≤ a.val ∧ a.val ≤ 3 := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> decide
      have hmem45 : ∀ a : Fin 6, a ∈ ({4,5} : Finset (Fin 6)) → a.val = 4 ∨ a.val = 5 := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> decide
      have hx' := hmem123 x hx
      have hy' := hmem123 y hy
      have hv' := hmem123 v hv
      have hz'45 := hmem45 z hz
      have hw'45 := hmem45 w hw
      have h_lt := z'.isLt
      have h0 : z'.val ≠ 0 := Fin.val_ne_of_ne hz0
      have h1 : z'.val ≠ x.val := Fin.val_ne_of_ne hzx
      have h2 : z'.val ≠ y.val := Fin.val_ne_of_ne hzy
      have h3 : z'.val ≠ z.val := Fin.val_ne_of_ne hzz
      have h4 : z'.val ≠ v.val := Fin.val_ne_of_ne hzt
      have h5 : x.val ≠ y.val := Fin.val_ne_of_ne hxy
      have h6 : v.val ≠ x.val := Fin.val_ne_of_ne hvx
      have h7 : v.val ≠ y.val := Fin.val_ne_of_ne hvy
      have h8 : z.val ≠ w.val := Fin.val_ne_of_ne hzw
      exact Fin.ext (by omega)
    subst z'
    have hwx : F.Adj w x := by
      rcases hz' with hwS | hwx | hw0
      · exact (hnotS v hv w hw htz' hwS).elim
      · exact hwx
      · exact (hnotAdj0 w hw hw0).elim
    have h0x_eq : ({x, 0} : Finset (Fin 6)) = {0, x} := Finset.pair_comm x 0
    have hvw_eq : ({v, w} : Finset (Fin 6)) = {v, w} := rfl
    refine ⟨hyz, htz', hwx.symm, hkt, hn, ?_⟩
    simpa only [h0x_eq] using hf hwx
  have hshape_P (i : Fin 2) (x : Fin 6) (P : Finset (Fin 6))
      (hx : x ∈ ({1,2,3} : Finset (Fin 6))) (hm : mark i {0,x}) (hu : uses i {0,x} P) :
      ∃ y z : Fin 6, y ∈ ({1,2,3} : Finset (Fin 6)) ∧ y ≠ x ∧
        z ∈ ({4,5} : Finset (Fin 6)) ∧ P = {y,z} := by
    obtain ⟨_, hd, _, k, t, z', huk, hukne, hrest, htz', _, hkt, _, _⟩ :=
      hused i 0 x P hm hu
    have hEkt : E k t := (hD k t).1 (hmarked i k t hkt).1
    have htin : t ∈ ({t,z'} : Finset (Fin 6)) := by simp
    have hzin : z' ∈ ({t,z'} : Finset (Fin 6)) := by simp
    rw [← hrest] at htin hzin
    have ht0 : t ≠ 0 := fun h => (Finset.mem_sdiff.mp htin).2
      (Finset.mem_union.mpr (Or.inl (by simp [h])))
    have ht123 : t ∈ ({1,2,3} : Finset (Fin 6)) := by
      rcases hEkt with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (ht0 h).elim
    have htx : t ≠ x := fun h => (Finset.mem_sdiff.mp htin).2
      (Finset.mem_union.mpr (Or.inl (by simp [h])))
    have hz45 : z' ∈ ({4,5} : Finset (Fin 6)) := by
      have hz0 : z' ≠ 0 := fun h => (Finset.mem_sdiff.mp hzin).2
        (Finset.mem_union.mpr (Or.inl (by simp [h])))
      rcases hbip t z' htz' with ⟨ht', _⟩ | ⟨_, hz'⟩
      · have hno : ∀ t : Fin 6, t ∈ ({1,2,3} : Finset (Fin 6)) →
            t ∉ ({0,4,5} : Finset (Fin 6)) := by decide
        exact (hno t ht123 ht').elim
      · have hpick : ∀ z' : Fin 6, z' ∈ ({0,4,5} : Finset (Fin 6)) →
            z' ≠ 0 → z' ∈ ({4,5} : Finset (Fin 6)) := by decide
        exact hpick z' hz' hz0
    have hP_eq : P = univ \ ({0,x} ∪ {t,z'}) := by
      ext a
      have hax : a ∈ ({t,z'} : Finset (Fin 6)) ↔ a ∉ ({0,x} : Finset (Fin 6)) ∧ a ∉ P := by
        rw [← hrest]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
        tauto
      have hna : a ∈ P → a ∉ ({0,x} : Finset (Fin 6)) :=
        fun hp ha => Finset.disjoint_left.mp hd hp ha
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hp h
        rcases h with h | h
        · exact hna hp h
        · exact (hax.1 h).2 hp
      · intro h
        by_contra hnp
        exact h (Or.inr (hax.2 ⟨fun hx => h (Or.inl hx), hnp⟩))
    have h123 : ∀ a : Fin 6, a ∈ ({1,2,3} : Finset (Fin 6)) → 1 ≤ a.val ∧ a.val ≤ 3 := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> simp
    have h45 : ∀ a : Fin 6, a ∈ ({4,5} : Finset (Fin 6)) → a.val = 4 ∨ a.val = 5 := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp
    have hx' := h123 x hx
    have ht' := h123 t ht123
    have htx' := Fin.val_ne_of_ne htx
    have hz'' := h45 z' hz45
    let y : Fin 6 := ⟨6 - x.val - t.val, by omega⟩
    let z : Fin 6 := ⟨9 - z'.val, by omega⟩
    have hy : y ∈ ({1,2,3} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      dsimp [y]; omega
    have hyx : y ≠ x := by
      intro h; have := congrArg Fin.val h; dsimp [y] at this; omega
    have hz : z ∈ ({4,5} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      dsimp [z]; omega
    have hcomp : univ \ ({0,x} ∪ {t,z'}) = {y,z} := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      have ha := a.isLt
      dsimp [y, z]
      omega
    exact ⟨y, z, hy, hyx, hz, hP_eq.trans hcomp⟩
  have hbool_or : ∀ (x y z : Bool), x ≠ y → x = z → z = !y := by
    intro x y z
    cases x <;> cases y <;> cases z <;> decide
  have hpick4 (c1 c2 d1 d2 y z : Fin 6)
      (hc1 : c1.val = 2 ∨ c1.val = 3) (hc2 : c2.val = 2 ∨ c2.val = 3) (hcc : c1.val ≠ c2.val)
      (hd1 : d1.val = 4 ∨ d1.val = 5) (hd2 : d2.val = 4 ∨ d2.val = 5) (hdd : d1.val ≠ d2.val)
      (hy : y.val = 1 ∨ y.val = 2 ∨ y.val = 3) (hyc : y.val ≠ c1.val)
      (hz : z.val = 4 ∨ z.val = 5) :
      (y = c2 ∧ z = d2) ∨ (y = 1 ∧ z = d1) ∨ (y = 1 ∧ z = d2) ∨ (y = c2 ∧ z = d1) := by
    have hor : (y.val = c2.val ∧ z.val = d2.val) ∨ (y.val = 1 ∧ z.val = d1.val) ∨
        (y.val = 1 ∧ z.val = d2.val) ∨ (y.val = c2.val ∧ z.val = d1.val) := by omega
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
    · exact Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩))
  have hdisj_pair (a1 a2 b1 b2 : Fin 6)
      (h1 : a1 ≠ b1) (h2 : a1 ≠ b2) (h3 : a2 ≠ b1) (h4 : a2 ≠ b2) :
      Disjoint ({a1, a2} : Finset (Fin 6)) {b1, b2} := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction
  have hno_cross (i : Fin 2) (t b z w : Fin 6)
      (ht : t ∈ ({2,3} : Finset (Fin 6))) (hb : b ∈ ({2,3} : Finset (Fin 6))) (htb : t ≠ b)
      (hz : z ∈ ({4,5} : Finset (Fin 6))) (hw : w ∈ ({4,5} : Finset (Fin 6))) (hzw : z ≠ w)
      (hm1 : mark i {0,1}) (hm_t : mark i {0,t})
      (hu1 : uses i {0,1} {b,w}) (hnt : ¬ uses i {0,t} {b,w})
      (hu_t : uses i {0,t} {1,z}) : False := by
    have ht123 : t ∈ ({1,2,3} : Finset (Fin 6)) := by
      have hsub : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → a ∈ ({1,2,3} : Finset (Fin 6)) := by decide
      exact hsub t ht
    have hb123 : b ∈ ({1,2,3} : Finset (Fin 6)) := by
      have hsub : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → a ∈ ({1,2,3} : Finset (Fin 6)) := by decide
      exact hsub b hb
    have h1t : (1 : Fin 6) ≠ t := by
      have hne : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → (1 : Fin 6) ≠ a := by decide
      exact hne t ht
    have h1b : (1 : Fin 6) ≠ b := by
      have hne : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → (1 : Fin 6) ≠ a := by decide
      exact hne b hb
    obtain ⟨hbw, _, _, _, _, _⟩ :=
      hstep i 1 b t w z (by decide) hb123 h1b ht123 h1t.symm htb hw hz hzw.symm hm1 hu1
    obtain ⟨h1z, _, htw, hm_b, hnb, h1⟩ :=
      hstep i t 1 b z w ht123 (by decide) h1t.symm hb123 htb.symm h1b.symm hz hw hzw hm_t hu_t
    have hu_b : uses i {0,b} {t,w} := h1.resolve_left hnt
    obtain ⟨_, h1z', hbz, _, hn1_tw, h2⟩ :=
      hstep i b t 1 w z hb123 ht123 htb.symm (by decide) h1b h1t hw hz hzw.symm hm_b hu_b
    have hu1_bz : uses i {0,1} {b,z} := h2.resolve_left hnb
    obtain ⟨_, _, _, _, hnt_bz, h3⟩ :=
      hstep i 1 b t z w (by decide) hb123 h1b ht123 h1t.symm htb hz hw hzw hm1 hu1_bz
    have hu_tw' : uses i {0,t} {1,w} := h3.resolve_left hn1_tw
    obtain ⟨_, _, _, _, hnb_1w, h4⟩ :=
      hstep i t 1 b w z ht123 (by decide) h1t.symm hb123 htb.symm h1b.symm hw hz hzw.symm hm_t hu_tw'
    have hu_b_tz : uses i {0,b} {t,z} := h4.resolve_left hnt_bz
    obtain ⟨htz, _, _, _, hn1_tz, _⟩ :=
      hstep i b t 1 z w hb123 ht123 htb.symm (by decide) h1b h1t hz hw hzw hm_b hu_b_tz
    obtain ⟨tag, htag⟩ := hstar_rule i 0 1 ((hD 0 1).2 (Or.inl ⟨rfl, by decide⟩))
    have htag0 : ∀ y u : Fin 6, y ∈ ({2,3} : Finset (Fin 6)) → u ∈ ({4,5} : Finset (Fin 6)) →
        F.Adj y u → ¬ uses i {0,1} {y,u} → tag y ≠ tag u := by
      intro y u hy hu hyu hnu hsame
      apply hnu
      apply htag {0,1} {y,u} hm1
      · have hne0 : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → (0 : Fin 6) ≠ a ∧ (1 : Fin 6) ≠ a := by decide
        have hne4 : ∀ a : Fin 6, a ∈ ({4,5} : Finset (Fin 6)) → (0 : Fin 6) ≠ a ∧ (1 : Fin 6) ≠ a := by decide
        exact hdisj_pair 0 1 y u (hne0 y hy).1 (hne4 u hu).1 (hne0 y hy).2 (hne4 u hu).2
      · exact ⟨y, u, rfl, hyu⟩
      · refine ⟨!(tag y), ?_, ?_⟩
        · intro a ha
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ⟨rfl | rfl, hna⟩ <;> simp at hna
        · intro a ha
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ⟨rfl | rfl, _⟩
          · simp
          · simp [hsame]
    have htag_t1 : ∀ c u : Fin 6, c ∈ ({2,3} : Finset (Fin 6)) → u ∈ ({4,5} : Finset (Fin 6)) →
        mark i {0,c} → F.Adj 1 u → ¬ uses i {0,c} {1,u} → tag c = tag u := by
      intro c u hc hu hmc h1u hnu
      by_contra hne
      apply hnu
      have hc0 : c ≠ 0 := (by decide : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → a ≠ 0) c hc
      have hc1 : c ≠ 1 := (by decide : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → a ≠ 1) c hc
      have hu0 : u ≠ 0 := (by decide : ∀ a : Fin 6, a ∈ ({4,5} : Finset (Fin 6)) → a ≠ 0) u hu
      have hu1 : u ≠ 1 := (by decide : ∀ a : Fin 6, a ∈ ({4,5} : Finset (Fin 6)) → a ≠ 1) u hu
      have hcu : c ≠ u := fun h => by subst h; exact (by decide : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → a ∉ ({4,5} : Finset (Fin 6))) c hc hu
      apply htag {0,c} {1,u} hmc
      · exact hdisj_pair 0 c 1 u (by decide) hu0.symm hc1 hcu
      · exact ⟨1, u, rfl, h1u⟩
      · refine ⟨tag c, ?_, ?_⟩
        · intro a ha
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ⟨rfl | rfl, hna⟩
          · exact (hna (Or.inl rfl)).elim
          · rfl
        · intro a ha
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ⟨ha1 | hau, hna⟩
          · exact (hna (Or.inr ha1)).elim
          · rw [hau]; exact hbool_or (tag u) (tag c) (tag u) (Ne.symm hne) rfl
    have htw_ne : tag t ≠ tag w := htag0 t w ht hw htw hn1_tw
    have htz_ne : tag t ≠ tag z := htag0 t z ht hz htz hn1_tz
    have hbz_eq : tag b = tag z := htag_t1 b z hb hz hm_b h1z hnb
    have hbt_eq : tag b = tag t := by
      by_contra hne
      apply hnt
      apply htag {0,t} {b,w} hm_t
      · have hb0 : (0 : Fin 6) ≠ b := (by decide : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → (0 : Fin 6) ≠ a) b hb
        have hw0 : (0 : Fin 6) ≠ w := (by decide : ∀ a : Fin 6, a ∈ ({4,5} : Finset (Fin 6)) → (0 : Fin 6) ≠ a) w hw
        have htw' : t ≠ w := fun h => by subst h; exact (by decide : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → a ∉ ({4,5} : Finset (Fin 6))) t ht hw
        exact hdisj_pair 0 t b w hb0 hw0 htb htw'
      · exact ⟨b, w, rfl, hbw⟩
      · refine ⟨tag t, ?_, ?_⟩
        · intro a ha
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ⟨rfl | rfl, hna⟩
          · exact (hna (Or.inl rfl)).elim
          · rfl
        · intro a ha
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ⟨hab | haw, _⟩
          · rw [hab]; exact hbool_or (tag b) (tag t) (tag b) hne rfl
          · rw [haw]; exact hbool_or (tag w) (tag t) (tag w) htw_ne.symm rfl
    exact htz_ne (hbt_eq.symm.trans hbz_eq)
  have hfinish (i : Fin 2) (hm1 : mark i {0,1}) : False := by
    obtain ⟨P1, hP1⟩ := (hmarked i 0 1 hm1).2
    obtain ⟨b, w, hb123, hb1, hw45, rfl⟩ := hshape_P i 1 P1 (by decide) hm1 hP1
    have h123 : ∀ a : Fin 6, a ∈ ({1,2,3} : Finset (Fin 6)) → 1 ≤ a.val ∧ a.val ≤ 3 := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> simp
    have h45 : ∀ a : Fin 6, a ∈ ({4,5} : Finset (Fin 6)) → a.val = 4 ∨ a.val = 5 := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp
    have hb' := h123 b hb123
    have hb1' := Fin.val_ne_of_ne hb1
    have hw' := h45 w hw45
    let t : Fin 6 := ⟨5 - b.val, by omega⟩
    let z : Fin 6 := ⟨9 - w.val, by omega⟩
    have ht23 : t ∈ ({2,3} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; dsimp [t]; omega
    have hb23 : b ∈ ({2,3} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    have htb : t ≠ b := by
      intro h; have := congrArg Fin.val h; dsimp [t] at this; omega
    have hz45 : z ∈ ({4,5} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; dsimp [z]; omega
    have hzw : z ≠ w := by
      intro h; have := congrArg Fin.val h; dsimp [z] at this; omega
    have ht123 : t ∈ ({1,2,3} : Finset (Fin 6)) := by
      have hsub : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → a ∈ ({1,2,3} : Finset (Fin 6)) := by decide
      exact hsub t ht23
    have ht1 : (1 : Fin 6) ≠ t := by
      have hne : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → (1 : Fin 6) ≠ a := by decide
      exact hne t ht23
    obtain ⟨hbw, htz, h1z, hm_t, hnt_bw, hor1⟩ :=
      hstep i 1 b t w z (by decide) hb123 hb1.symm ht123 ht1.symm htb hw45 hz45 hzw.symm hm1 hP1
    have hu1_tz : uses i {0,1} {t,z} := by
      refine hor1.resolve_right ?_
      intro hu_t1z
      exact hno_cross i t b z w ht23 hb23 htb hz45 hw45 hzw hm1 hm_t hP1 hnt_bw hu_t1z
    obtain ⟨_, hbw', h1w, hm_b, hnb_tz, _⟩ :=
      hstep i 1 t b z w (by decide) ht123 ht1 hb123 hb1 htb.symm hz45 hw45 hzw hm1 hu1_tz
    have hkill_tw : ¬ uses i {0,t} {1,w} := by
      intro hu_tw
      obtain ⟨_, _, _, _, hnb_1w, hor_t⟩ :=
        hstep i t 1 b w z ht123 (by decide) ht1.symm hb123 htb.symm hb1 hw45 hz45 hzw.symm hm_t hu_tw
      have hu_bz : uses i {0,t} {b,z} := hor_t.resolve_right hnb_tz
      obtain ⟨hbz, _, _, _, hn1_bz, _⟩ :=
        hstep i t b 1 z w ht123 hb123 htb (by decide) ht1 hb1.symm hz45 hw45 hzw hm_t hu_bz
      obtain ⟨tag, htag⟩ := hstar_rule i 0 1 ((hD 0 1).2 (Or.inl ⟨rfl, by decide⟩))
      have htag0 : ∀ y u : Fin 6, y ∈ ({2,3} : Finset (Fin 6)) → u ∈ ({4,5} : Finset (Fin 6)) →
          F.Adj y u → ¬ uses i {0,1} {y,u} → tag y ≠ tag u := by
        intro y u hy hu hyu hnu hsame
        apply hnu
        apply htag {0,1} {y,u} hm1
        · have hne0 : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → (0 : Fin 6) ≠ a ∧ (1 : Fin 6) ≠ a := by decide
          have hne4 : ∀ a : Fin 6, a ∈ ({4,5} : Finset (Fin 6)) → (0 : Fin 6) ≠ a ∧ (1 : Fin 6) ≠ a := by decide
          exact hdisj_pair 0 1 y u (hne0 y hy).1 (hne4 u hu).1 (hne0 y hy).2 (hne4 u hu).2
        · exact ⟨y, u, rfl, hyu⟩
        · refine ⟨!(tag y), ?_, ?_⟩
          · intro a ha
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with ⟨rfl | rfl, hna⟩ <;> simp at hna
          · intro a ha
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with ⟨rfl | rfl, _⟩
            · simp
            · simp [hsame]
      have htag_t1 : ∀ c u : Fin 6, c ∈ ({2,3} : Finset (Fin 6)) → u ∈ ({4,5} : Finset (Fin 6)) →
          mark i {0,c} → F.Adj 1 u → ¬ uses i {0,c} {1,u} → tag c = tag u := by
        intro c u hc hu hmc h1u hnu
        by_contra hne
        apply hnu
        apply htag {0,c} {1,u} hmc
        · have hc1' : c ≠ 1 := (by decide : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → a ≠ 1) c hc
          have hu0 : (0 : Fin 6) ≠ u := (by decide : ∀ a : Fin 6, a ∈ ({4,5} : Finset (Fin 6)) → (0 : Fin 6) ≠ a) u hu
          have hcu : c ≠ u := fun h => by subst h; exact (by decide : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → a ∉ ({4,5} : Finset (Fin 6))) c hc hu
          exact hdisj_pair 0 c 1 u (by decide) hu0 hc1' hcu
        · exact ⟨1, u, rfl, h1u⟩
        · refine ⟨tag c, ?_, ?_⟩
          · intro a ha
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with ⟨rfl | rfl, hna⟩
            · exact (hna (Or.inl rfl)).elim
            · rfl
          · intro a ha
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with ⟨ha1 | hau, hna⟩
            · exact (hna (Or.inr ha1)).elim
            · rw [hau]; exact hbool_or (tag u) (tag c) (tag u) (Ne.symm hne) rfl
      have hbz_ne : tag b ≠ tag z := htag0 b z hb23 hz45 hbz hn1_bz
      have hbw_eq : tag b = tag w := htag_t1 b w hb23 hw45 hm_b h1w hnb_1w
      have htz_eq : tag t = tag z :=
        htag_t1 t z ht23 hz45 hm_t h1z (fun hu => hno_cross i t b z w ht23 hb23 htb hz45 hw45 hzw hm1 hm_t hP1 hnt_bw hu)
      have hbt_eq : tag b = tag t := by
        by_contra hne
        apply hnt_bw
        apply htag {0,t} {b,w} hm_t
        · have hb0 : (0 : Fin 6) ≠ b := (by decide : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → (0 : Fin 6) ≠ a) b hb23
          have hw0 : (0 : Fin 6) ≠ w := (by decide : ∀ a : Fin 6, a ∈ ({4,5} : Finset (Fin 6)) → (0 : Fin 6) ≠ a) w hw45
          have htw' : t ≠ w := fun h => by subst h; exact (by decide : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → a ∉ ({4,5} : Finset (Fin 6))) t ht23 hw45
          exact hdisj_pair 0 t b w hb0 hw0 htb htw'
        · exact ⟨b, w, rfl, hbw⟩
        · refine ⟨tag t, ?_, ?_⟩
          · intro a ha
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with ⟨rfl | rfl, hna⟩
            · exact (hna (Or.inl rfl)).elim
            · rfl
          · intro a ha
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with ⟨hab | haw, _⟩
            · rw [hab]; exact hbool_or (tag b) (tag t) (tag b) hne rfl
            · rw [haw]; exact hbool_or (tag b) (tag t) (tag w) hne hbw_eq
      exact hbz_ne ((hbt_eq.trans htz_eq))
    obtain ⟨Pt, hPt⟩ := (hmarked i 0 t hm_t).2
    obtain ⟨y_t, z_t, hy_t, hyt, hz_t, rfl⟩ := hshape_P i t Pt ht123 hm_t hPt
    have hPt_cases : (y_t = b ∧ z_t = w) ∨ (y_t = 1 ∧ z_t = z) ∨ (y_t = 1 ∧ z_t = w) ∨ (y_t = b ∧ z_t = z) := by
      have h23 : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → a.val = 2 ∨ a.val = 3 := by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp
      have h123' : ∀ a : Fin 6, a ∈ ({1,2,3} : Finset (Fin 6)) → a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> simp
      exact hpick4 t b z w y_t z_t (h23 t ht23) (h23 b hb23) (Fin.val_ne_of_ne htb)
        (h45 z hz45) (h45 w hw45) (Fin.val_ne_of_ne hzw)
        (h123' y_t hy_t) (Fin.val_ne_of_ne hyt) (h45 z_t hz_t)
    have hu_t_bz : uses i {0,t} {b,z} := by
      rcases hPt_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hnt_bw hPt).elim
      · exact (hno_cross i t b z w ht23 hb23 htb hz45 hw45 hzw hm1 hm_t hP1 hnt_bw hPt).elim
      · exact (hkill_tw hPt).elim
      · exact hPt
    obtain ⟨hbz, _, htw, _, hn1_bz, hor_t2⟩ :=
      hstep i t b 1 z w ht123 hb123 htb (by decide) ht1 hb1.symm hz45 hw45 hzw hm_t hu_t_bz
    have hu1_tw : uses i {0,1} {t,w} := hor_t2.resolve_left hkill_tw
    obtain ⟨_, _, _, _, hnb_tw, _⟩ :=
      hstep i 1 t b w z (by decide) ht123 ht1 hb123 hb1 htb.symm hw45 hz45 hzw.symm hm1 hu1_tw
    obtain ⟨Pb, hPb⟩ := (hmarked i 0 b hm_b).2
    obtain ⟨y_b, z_b, hy_b, hyb, hz_b, rfl⟩ := hshape_P i b Pb hb123 hm_b hPb
    have hPb_cases : (y_b = t ∧ z_b = z) ∨ (y_b = t ∧ z_b = w) ∨ (y_b = 1 ∧ z_b = z) ∨ (y_b = 1 ∧ z_b = w) := by
      have h23 : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → a.val = 2 ∨ a.val = 3 := by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp
      have h123' : ∀ a : Fin 6, a ∈ ({1,2,3} : Finset (Fin 6)) → a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> simp
      rcases hpick4 b t w z y_b z_b (h23 b hb23) (h23 t ht23) (Fin.val_ne_of_ne htb.symm)
          (h45 w hw45) (h45 z hz45) (Fin.val_ne_of_ne hzw.symm)
          (h123' y_b hy_b) (Fin.val_ne_of_ne hyb) (h45 z_b hz_b) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
    have hu_b_1w : uses i {0,b} {1,w} := by
      rcases hPb_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hnb_tz hPb).elim
      · exact (hnb_tw hPb).elim
      · obtain ⟨_, _, _, _, _, hor_b⟩ :=
          hstep i b 1 t z w hb123 (by decide) hb1 ht123 htb ht1.symm hz45 hw45 hzw hm_b hPb
        rcases hor_b with h | h
        · exact (hnb_tw h).elim
        · exact (hnt_bw h).elim
      · exact hPb
    obtain ⟨_, _, _, _, hnt_1w, _⟩ :=
      hstep i b 1 t w z hb123 (by decide) hb1 ht123 htb ht1.symm hw45 hz45 hzw.symm hm_b hu_b_1w
    obtain ⟨tag, htag⟩ := hstar_rule i 0 1 ((hD 0 1).2 (Or.inl ⟨rfl, by decide⟩))
    have htag0 : ∀ y u : Fin 6, y ∈ ({2,3} : Finset (Fin 6)) → u ∈ ({4,5} : Finset (Fin 6)) →
        F.Adj y u → ¬ uses i {0,1} {y,u} → tag y ≠ tag u := by
      intro y u hy hu hyu hnu hsame
      apply hnu
      apply htag {0,1} {y,u} hm1
      · have hne0 : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → (0 : Fin 6) ≠ a ∧ (1 : Fin 6) ≠ a := by decide
        have hne4 : ∀ a : Fin 6, a ∈ ({4,5} : Finset (Fin 6)) → (0 : Fin 6) ≠ a ∧ (1 : Fin 6) ≠ a := by decide
        exact hdisj_pair 0 1 y u (hne0 y hy).1 (hne4 u hu).1 (hne0 y hy).2 (hne4 u hu).2
      · exact ⟨y, u, rfl, hyu⟩
      · refine ⟨!(tag y), ?_, ?_⟩
        · intro a ha
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ⟨rfl | rfl, hna⟩ <;> simp at hna
        · intro a ha
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ⟨rfl | rfl, _⟩
          · simp
          · simp [hsame]
    have htag_t1 : ∀ c u : Fin 6, c ∈ ({2,3} : Finset (Fin 6)) → u ∈ ({4,5} : Finset (Fin 6)) →
        mark i {0,c} → F.Adj 1 u → ¬ uses i {0,c} {1,u} → tag c = tag u := by
      intro c u hc hu hmc h1u hnu
      by_contra hne
      apply hnu
      apply htag {0,c} {1,u} hmc
      · have hc1' : c ≠ 1 := (by decide : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → a ≠ 1) c hc
        have hu0 : (0 : Fin 6) ≠ u := (by decide : ∀ a : Fin 6, a ∈ ({4,5} : Finset (Fin 6)) → (0 : Fin 6) ≠ a) u hu
        have hcu : c ≠ u := fun h => by subst h; exact (by decide : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → a ∉ ({4,5} : Finset (Fin 6))) c hc hu
        exact hdisj_pair 0 c 1 u (by decide) hu0 hc1' hcu
      · exact ⟨1, u, rfl, h1u⟩
      · refine ⟨tag c, ?_, ?_⟩
        · intro a ha
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ⟨rfl | rfl, hna⟩
          · exact (hna (Or.inl rfl)).elim
          · rfl
        · intro a ha
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ⟨ha1 | hau, hna⟩
          · exact (hna (Or.inr ha1)).elim
          · rw [hau]; exact hbool_or (tag u) (tag c) (tag u) (Ne.symm hne) rfl
    have hbz_ne : tag b ≠ tag z := htag0 b z hb23 hz45 hbz hn1_bz
    have htz_eq : tag t = tag z :=
      htag_t1 t z ht23 hz45 hm_t h1z (fun hu => hno_cross i t b z w ht23 hb23 htb hz45 hw45 hzw hm1 hm_t hP1 hnt_bw hu)
    have htw_eq : tag t = tag w := htag_t1 t w ht23 hw45 hm_t h1w hnt_1w
    apply hnb_tw
    apply htag {0,b} {t,w} hm_b
    · have ht0 : (0 : Fin 6) ≠ t := (by decide : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → (0 : Fin 6) ≠ a) t ht23
      have hw0 : (0 : Fin 6) ≠ w := (by decide : ∀ a : Fin 6, a ∈ ({4,5} : Finset (Fin 6)) → (0 : Fin 6) ≠ a) w hw45
      have hbw' : b ≠ w := fun h => by subst h; exact (by decide : ∀ a : Fin 6, a ∈ ({2,3} : Finset (Fin 6)) → a ∉ ({4,5} : Finset (Fin 6))) b hb23 hw45
      exact hdisj_pair 0 b t w ht0 hw0 htb.symm hbw'
    · exact ⟨t, w, rfl, htw⟩
    · refine ⟨tag b, ?_, ?_⟩
      · intro a ha
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ⟨rfl | rfl, hna⟩
        · exact (hna (Or.inl rfl)).elim
        · rfl
      · intro a ha
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ⟨hat | haw, _⟩
        · rw [hat]; exact hbool_or (tag t) (tag b) (tag t) (fun h => hbz_ne (h.symm.trans htz_eq)) rfl
        · rw [haw]; exact hbool_or (tag w) (tag b) (tag w) (fun h => hbz_ne ((h.symm.trans htw_eq.symm).trans htz_eq)) rfl
  exact (hcover 0 1 ((hD 0 1).2 (Or.inl ⟨rfl, by decide⟩))).elim
    (hfinish 0) (hfinish 1)

private theorem transport_hyp
    (F : SimpleGraph (Fin 6)) (S : Finset (Fin 6))
    (mark : Fin 2 → Finset (Fin 6) → Prop)
    (uses : Fin 2 → Finset (Fin 6) → Finset (Fin 6) → Prop)
    (q : Equiv.Perm (Fin 6))
    (hcover : ∀ a b, (a ∈ S ∧ b ∈ S ∧ F.Adj a b) → mark 0 {a,b} ∨ mark 1 {a,b})
    (hmarked : ∀ i a b, mark i {a,b} → (a ∈ S ∧ b ∈ S ∧ F.Adj a b) ∧ ∃ P, uses i {a,b} P)
    (hused : ∀ (i : Fin 2) (a b : Fin 6) (P : Finset (Fin 6)),
      mark i {a,b} → uses i {a,b} P →
      (∃ p q : Fin 6, P = {p,q} ∧ F.Adj p q) ∧ Disjoint P {a,b} ∧
      ∃ u k t z : Fin 6, ({u,k} : Finset (Fin 6)) = {a,b} ∧ u ≠ k ∧
        (univ \ ({a,b} ∪ P) : Finset (Fin 6)) = {t,z} ∧ F.Adj t z ∧
        (z ∈ S ∨ F.Adj z u ∨ F.Adj z k) ∧ mark i {k,t} ∧ ¬ uses i {k,t} P ∧
        (F.Adj z u → uses i {u,k} {t,z} ∨ uses i {k,t} {u,z}))
    (hdisjoint : ∀ (i : Fin 2) (a b c d : Fin 6), [a,b,c,d].Nodup →
      mark i {a,b} → mark i {c,d} →
      (let W := insert (none : Option (Fin 6)) ((univ \ ({a,b,c} : Finset (Fin 6))).image some)
       ∃ f : Option (Fin 6) → Bool, ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
         ¬ (match x, y with
            | none, none => False
            | none, some a => a ∈ S
            | some a, none => a ∈ S
            | some a, some b => F.Adj a b) → f x ≠ f y) →
      uses i {a,b} {c,d} ∨ uses i {c,d} {a,b})
    (hstar_rule : ∀ (i : Fin 2) (a b : Fin 6), (a ∈ S ∧ b ∈ S ∧ F.Adj a b) →
      ∃ tag : Fin 6 → Bool,
        ∀ X Y : Finset (Fin 6), mark i X → Disjoint X Y →
        (∃ p q : Fin 6, Y = {p,q} ∧ F.Adj p q) →
        (∃ e : Bool, (∀ x ∈ X \ {a,b}, tag x = e) ∧ (∀ y ∈ Y \ {a,b}, tag y = !e)) →
        uses i X Y) :
    let F' : SimpleGraph (Fin 6) :=
      { Adj := fun a b => F.Adj (q a) (q b)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => F.ne_of_adj h rfl⟩ }
    let S' : Finset (Fin 6) := univ.filter (fun a => q a ∈ S)
    let mark' : Fin 2 → Finset (Fin 6) → Prop := fun i A => mark i (A.image q)
    let uses' : Fin 2 → Finset (Fin 6) → Finset (Fin 6) → Prop :=
      fun i A B => uses i (A.image q) (B.image q)
    let K' := fun (x y : Option (Fin 6)) => match x, y with
      | none, none => False
      | none, some a => a ∈ S'
      | some a, none => a ∈ S'
      | some a, some b => F'.Adj a b
    let edge' := fun (P : Finset (Fin 6)) => ∃ p r : Fin 6, P = {p,r} ∧ F'.Adj p r
    (∀ a b, (a ∈ S' ∧ b ∈ S' ∧ F'.Adj a b) ↔ (q a ∈ S ∧ q b ∈ S ∧ F.Adj (q a) (q b))) ∧
    (∀ a b, (a ∈ S' ∧ b ∈ S' ∧ F'.Adj a b) → mark' 0 {a,b} ∨ mark' 1 {a,b}) ∧
    (∀ i a b, mark' i {a,b} → (a ∈ S' ∧ b ∈ S' ∧ F'.Adj a b) ∧ ∃ P, uses' i {a,b} P) ∧
    (∀ (i : Fin 2) (a b : Fin 6) (P : Finset (Fin 6)),
      mark' i {a,b} → uses' i {a,b} P → edge' P ∧ Disjoint P {a,b} ∧
      ∃ u k t z : Fin 6, ({u,k} : Finset (Fin 6)) = {a,b} ∧ u ≠ k ∧
        (univ \ ({a,b} ∪ P) : Finset (Fin 6)) = {t,z} ∧ F'.Adj t z ∧
        (z ∈ S' ∨ F'.Adj z u ∨ F'.Adj z k) ∧ mark' i {k,t} ∧ ¬ uses' i {k,t} P ∧
        (F'.Adj z u → uses' i {u,k} {t,z} ∨ uses' i {k,t} {u,z})) ∧
    (∀ (i : Fin 2) (a b c d : Fin 6), [a,b,c,d].Nodup →
      mark' i {a,b} → mark' i {c,d} →
      (let W := insert (none : Option (Fin 6))
          ((univ \ ({a,b,c} : Finset (Fin 6))).image some)
       ∃ f : Option (Fin 6) → Bool,
         ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ K' x y → f x ≠ f y) →
      uses' i {a,b} {c,d} ∨ uses' i {c,d} {a,b}) ∧
    (∀ (i : Fin 2) (a b : Fin 6), (a ∈ S' ∧ b ∈ S' ∧ F'.Adj a b) →
      ∃ tag : Fin 6 → Bool,
        ∀ X Y : Finset (Fin 6), mark' i X → Disjoint X Y → edge' Y →
        (∃ e : Bool, (∀ x ∈ X \ {a,b}, tag x = e) ∧ (∀ y ∈ Y \ {a,b}, tag y = !e)) →
        uses' i X Y) := by
    let D := fun (a b : Fin 6) => a ∈ S ∧ b ∈ S ∧ F.Adj a b
    let K := fun (x y : Option (Fin 6)) => match x, y with
      | none, none => False
      | none, some a => a ∈ S
      | some a, none => a ∈ S
      | some a, some b => F.Adj a b
    intro F' S' mark' uses' K' edge'
    have hpair (a b : Fin 6) : ({a,b} : Finset (Fin 6)).image q = {q a, q b} := by
      simp [Finset.image_insert, Finset.image_singleton]
    have hD' (a b : Fin 6) : (a ∈ S' ∧ b ∈ S' ∧ F'.Adj a b) ↔ D (q a) (q b) := by
      simp [S', F', D]
    refine ⟨hD', ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      simpa only [mark', hpair] using hcover (q a) (q b) ((hD' a b).1 hab)
    · intro i a b hm
      have hm' : mark i {q a, q b} := by simpa only [mark', hpair] using hm
      obtain ⟨hDab, P, hP⟩ := hmarked i (q a) (q b) hm'
      refine ⟨(hD' a b).2 hDab, P.image q.symm, ?_⟩
      have him : (P.image q.symm).image q = P := by
        ext x
        simp
      simpa only [uses', hpair, him] using hP
    · intro i a b P hm hu
      have hm' : mark i {q a, q b} := by simpa only [mark', hpair] using hm
      have hu' : uses i {q a, q b} (P.image q) := by simpa only [uses', hpair] using hu
      obtain ⟨⟨r1, r2, hr, hradj⟩, hd, u, k, t, z, huk, hukne, hrest, htz, hz, hkt, hn, hf⟩ :=
        hused i (q a) (q b) (P.image q) hm' hu'
      have hedge' : edge' P := by
        refine ⟨q.symm r1, q.symm r2, ?_, ?_⟩
        · ext x
          have hmem : q x ∈ P.image q ↔ q x ∈ ({r1, r2} : Finset (Fin 6)) := by rw [hr]
          have hqx : q x ∈ P.image q ↔ x ∈ P := by simp
          rw [hqx] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          constructor
          · intro hx
            rcases hmem.1 hx with h | h
            · exact Or.inl (by rw [← q.symm_apply_apply x, h])
            · exact Or.inr (by rw [← q.symm_apply_apply x, h])
          · rintro (rfl | rfl)
            · exact hmem.2 (Or.inl (q.apply_symm_apply r1))
            · exact hmem.2 (Or.inr (q.apply_symm_apply r2))
        · simpa [F'] using hradj
      have hd' : Disjoint P {a,b} :=
        (Finset.disjoint_image q.injective).mp (by simpa only [hpair] using hd)
      refine ⟨hedge', hd', q.symm u, q.symm k, q.symm t, q.symm z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext x
        have hmem : q x ∈ ({u, k} : Finset (Fin 6)) ↔ q x ∈ ({q a, q b} : Finset (Fin 6)) := by rw [huk]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        constructor
        · intro hx
          rcases hx with rfl | rfl
          · exact (hmem.1 (Or.inl (q.apply_symm_apply u))).imp
              (fun h => q.injective h) (fun h => q.injective h)
          · exact (hmem.1 (Or.inr (q.apply_symm_apply k))).imp
              (fun h => q.injective h) (fun h => q.injective h)
        · rintro (rfl | rfl)
          · rcases hmem.2 (Or.inl rfl) with h | h
            · exact Or.inl (by rw [← q.symm_apply_apply x, h])
            · exact Or.inr (by rw [← q.symm_apply_apply x, h])
          · rcases hmem.2 (Or.inr rfl) with h | h
            · exact Or.inl (by rw [← q.symm_apply_apply x, h])
            · exact Or.inr (by rw [← q.symm_apply_apply x, h])
      · intro heq
        exact hukne (q.symm.injective heq)
      · ext x
        have hmem : q x ∈ (univ \ ({q a, q b} ∪ P.image q) : Finset (Fin 6)) ↔
            q x ∈ ({t, z} : Finset (Fin 6)) := by rw [hrest]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        have hiff : ¬ ((q x = q a ∨ q x = q b) ∨ ∃ y ∈ P, q y = q x) ↔
            ¬ ((x = a ∨ x = b) ∨ x ∈ P) := by
          constructor
          · rintro h ((rfl | rfl) | hp)
            · exact h (Or.inl (Or.inl rfl))
            · exact h (Or.inl (Or.inr rfl))
            · exact h (Or.inr ⟨x, hp, rfl⟩)
          · rintro h ((h1 | h2) | ⟨y, hy, hyx⟩)
            · exact h (Or.inl (Or.inl (q.injective h1)))
            · exact h (Or.inl (Or.inr (q.injective h2)))
            · exact h (Or.inr (q.injective hyx ▸ hy))
        rw [hiff] at hmem
        constructor
        · intro hx
          rcases hmem.1 hx with h | h
          · exact Or.inl (by rw [← q.symm_apply_apply x, h])
          · exact Or.inr (by rw [← q.symm_apply_apply x, h])
        · rintro (rfl | rfl)
          · exact hmem.2 (Or.inl (q.apply_symm_apply t))
          · exact hmem.2 (Or.inr (q.apply_symm_apply z))
      · simpa [F'] using htz
      · simpa [S', F'] using hz
      · simpa only [mark', hpair, q.apply_symm_apply] using hkt
      · simpa only [uses', hpair, q.apply_symm_apply] using hn
      · intro hzu
        have hzu' : F.Adj z u := by simpa [F'] using hzu
        simpa only [uses', hpair, q.apply_symm_apply] using hf hzu'
    · intro i a b c d hnodup hm1 hm2 ⟨f', hf'⟩
      have hnodup' : [q a, q b, q c, q d].Nodup := by
        simpa using hnodup.map q.injective
      have hm1' : mark i {q a, q b} := by simpa only [mark', hpair] using hm1
      have hm2' : mark i {q c, q d} := by simpa only [mark', hpair] using hm2
      have hdis : uses i {q a, q b} {q c, q d} ∨ uses i {q c, q d} {q a, q b} := by
        refine hdisjoint i (q a) (q b) (q c) (q d) hnodup' hm1' hm2'
          ⟨fun x => f' (x.map q.symm), ?_⟩
        intro x hx y hy hxy hne
        have hmem (z : Option (Fin 6))
            (hz : z ∈ insert (none : Option (Fin 6))
              ((univ \ ({q a, q b, q c} : Finset (Fin 6))).image some)) :
            z.map q.symm ∈ insert (none : Option (Fin 6))
              ((univ \ ({a, b, c} : Finset (Fin 6))).image some) := by
          rcases Finset.mem_insert.mp hz with rfl | hi
          · simp
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
            refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q.symm v, ?_, rfl⟩)
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton] at hv ⊢
            intro h
            apply hv
            rcases h with h | h | h
            · exact Or.inl (by rw [← q.apply_symm_apply v, h])
            · exact Or.inr (Or.inl (by rw [← q.apply_symm_apply v, h]))
            · exact Or.inr (Or.inr (by rw [← q.apply_symm_apply v, h]))
        have hK : ¬ K' (x.map q.symm) (y.map q.symm) := by
          intro h
          apply hne
          cases x with
          | none =>
            cases y with
            | none => exact h
            | some b2 => simpa [K', S'] using h
          | some a2 =>
            cases y with
            | none => simpa [K', S'] using h
            | some b2 => simpa [K', F'] using h
        have hne_opt : x.map q.symm ≠ y.map q.symm := fun h =>
          hxy (Option.map_injective q.symm.injective h)
        exact hf' _ (hmem x hx) _ (hmem y hy) hne_opt hK
      simpa only [uses', hpair] using hdis
    · intro i a b hab
      obtain ⟨tag, htag⟩ := hstar_rule i (q a) (q b) ((hD' a b).1 hab)
      refine ⟨fun x => tag (q x), ?_⟩
      intro X Y hm hd hed hev
      rcases hed with ⟨r1, r2, hr, hradj⟩
      rcases hev with ⟨e, heX, heY⟩
      apply htag (X.image q) (Y.image q) hm
      · exact (Finset.disjoint_image q.injective).mpr hd
      · exact ⟨q r1, q r2, by rw [hr, hpair], hradj⟩
      · refine ⟨e, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton] at hx
          rcases hx with ⟨hx1, hnab⟩
          rcases hx1 with ⟨x', hx', hx_eq⟩
          rw [← hx_eq] at hnab ⊢
          exact heX x' (Finset.mem_sdiff.mpr ⟨hx', fun h => hnab (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl
            · simp
            · simp)⟩)
        · intro y hy
          simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton] at hy
          rcases hy with ⟨hy1, hnab⟩
          rcases hy1 with ⟨y', hy', hy_eq⟩
          rw [← hy_eq] at hnab ⊢
          exact heY y' (Finset.mem_sdiff.mpr ⟨hy', fun h => hnab (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl
            · simp
            · simp)⟩)

theorem intersecting_marked_shapes_close : ∀ (F : SimpleGraph (Fin 6)) (L R S : Finset (Fin 6)) (mark : Fin 2 → Finset (Fin 6) → Prop) (uses : Fin 2 → Finset (Fin 6) → Finset (Fin 6) → Prop), let D := fun (a b : Fin 6) => a ∈ S ∧ b ∈ S ∧ F.Adj a b; let edge := fun (P : Finset (Fin 6)) => ∃ p q : Fin 6, P = {p,q} ∧ F.Adj p q; let K := fun (x y : Option (Fin 6)) => match x, y with | none, none => False | none, some a => a ∈ S | some a, none => a ∈ S | some a, some b => F.Adj a b; L.card = 3 → R.card = 3 → Disjoint L R → L ∪ R = univ → (∀ a b, F.Adj a b → (a ∈ L ∧ b ∈ R) ∨ (a ∈ R ∧ b ∈ L)) → (∃ p : Equiv.Perm (Fin 6), ∃ M ∈ ([[(0,1),(0,2),(0,3)],[(0,1),(1,2),(2,3)],[(0,1),(1,2),(2,3),(3,4)],[(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]] : List (List (Fin 6 × Fin 6))), ∀ a b : Fin 6, D (p a) (p b) ↔ (a,b) ∈ M ∨ (b,a) ∈ M) → (∀ a b, D a b → mark 0 {a,b} ∨ mark 1 {a,b}) → (∀ i a b, mark i {a,b} → D a b ∧ ∃ P, uses i {a,b} P) → (∀ (i : Fin 2) (a b : Fin 6) (P : Finset (Fin 6)), mark i {a,b} → uses i {a,b} P → edge P ∧ Disjoint P {a,b} ∧ ∃ u k t z : Fin 6, ({u,k} : Finset (Fin 6)) = {a,b} ∧ u ≠ k ∧ (univ \ ({a,b} ∪ P) : Finset (Fin 6)) = {t,z} ∧ F.Adj t z ∧ (z ∈ S ∨ F.Adj z u ∨ F.Adj z k) ∧ mark i {k,t} ∧ ¬ uses i {k,t} P ∧ (F.Adj z u → uses i {u,k} {t,z} ∨ uses i {k,t} {u,z})) → (∀ (i : Fin 2) (a b c d : Fin 6), [a,b,c,d].Nodup → mark i {a,b} → mark i {c,d} → (let W := insert (none : Option (Fin 6)) ((univ \ ({a,b,c} : Finset (Fin 6))).image some); ∃ f : Option (Fin 6) → Bool, ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ K x y → f x ≠ f y) → uses i {a,b} {c,d} ∨ uses i {c,d} {a,b}) → (∀ (i : Fin 2) (a b : Fin 6), D a b → ∃ tag : Fin 6 → Bool, ∀ X Y : Finset (Fin 6), mark i X → Disjoint X Y → edge Y → (∃ e : Bool, (∀ x ∈ X \ {a,b}, tag x = e) ∧ (∀ y ∈ Y \ {a,b}, tag y = !e)) → uses i X Y) → False := by
  intro F L R S mark uses D edge K hL hR hdisjLR hunivLR hLR ⟨p, M, hM, hshape⟩ hcover hmarked hused hdisjoint hstar_rule
  have hmem_list : M = [(0,1),(0,2),(0,3)] ∨ M = [(0,1),(1,2),(2,3)] ∨
      M = [(0,1),(1,2),(2,3),(3,4)] ∨ M = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)] := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hM
  rcases hmem_list with rfl | rfl | rfl | rfl
  · obtain ⟨hD', hc', hm', hu', _, hstar'⟩ :=
      transport_hyp F S mark uses p hcover hmarked hused hdisjoint hstar_rule
    have hbip_side : ∀ a b : Fin 6, F.Adj (p a) (p b) →
        (a ∈ ({0,4,5} : Finset (Fin 6)) ∧ b ∈ ({1,2,3} : Finset (Fin 6))) ∨
        (a ∈ ({1,2,3} : Finset (Fin 6)) ∧ b ∈ ({0,4,5} : Finset (Fin 6))) := by
      have h01 : F.Adj (p 0) (p 1) := ((hshape 0 1).2 (Or.inl (by decide))).2.2
      have h02 : F.Adj (p 0) (p 2) := ((hshape 0 2).2 (Or.inl (by decide))).2.2
      have h03 : F.Adj (p 0) (p 3) := ((hshape 0 3).2 (Or.inl (by decide))).2.2
      have hside_aux (A B : Finset (Fin 6)) (hA : A.card = 3) (hB : B.card = 3)
          (hdisj : Disjoint A B) (huniv : A ∪ B = univ)
          (hAB : ∀ a b, F.Adj a b → (a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A))
          (hp0 : p 0 ∈ A) :
          ∀ a b : Fin 6, F.Adj (p a) (p b) →
            (a ∈ ({0,4,5} : Finset (Fin 6)) ∧ b ∈ ({1,2,3} : Finset (Fin 6))) ∨
            (a ∈ ({1,2,3} : Finset (Fin 6)) ∧ b ∈ ({0,4,5} : Finset (Fin 6))) := by
        have hp1 : p 1 ∈ B := by
          rcases hAB _ _ h01 with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact (Finset.disjoint_left.mp hdisj hp0 h).elim
        have hp2 : p 2 ∈ B := by
          rcases hAB _ _ h02 with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact (Finset.disjoint_left.mp hdisj hp0 h).elim
        have hp3 : p 3 ∈ B := by
          rcases hAB _ _ h03 with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact (Finset.disjoint_left.mp hdisj hp0 h).elim
        have hB_eq : B = {p 1, p 2, p 3} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · have h12 : p 1 ≠ p 2 := fun h => by have := p.injective h; omega
            have h13 : p 1 ≠ p 3 := fun h => by have := p.injective h; omega
            have h23 : p 2 ≠ p 3 := fun h => by have := p.injective h; omega
            rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
              Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton, hB]
        have hp4 : p 4 ∈ A := by
          have hmem : p 4 ∈ A ∪ B := huniv ▸ Finset.mem_univ _
          refine (Finset.mem_union.mp hmem).resolve_right ?_
          rw [hB_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h) <;> have := p.injective h <;> omega
        have hp5 : p 5 ∈ A := by
          have hmem : p 5 ∈ A ∪ B := huniv ▸ Finset.mem_univ _
          refine (Finset.mem_union.mp hmem).resolve_right ?_
          rw [hB_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h) <;> have := p.injective h <;> omega
        have hmem_side : ∀ x : Fin 6,
            (x ∈ ({0,4,5} : Finset (Fin 6)) → p x ∈ A) ∧
            (x ∈ ({1,2,3} : Finset (Fin 6)) → p x ∈ B) := by
          intro x
          fin_cases x <;> simp [hp0, hp1, hp2, hp3, hp4, hp5]
        intro a b hab
        have hpart : ∀ x : Fin 6, x ∈ ({0,4,5} : Finset (Fin 6)) ∨ x ∈ ({1,2,3} : Finset (Fin 6)) := by
          decide
        rcases hpart a with ha0 | ha1 <;> rcases hpart b with hb0 | hb1
        · rcases hAB _ _ hab with ⟨_, hbB⟩ | ⟨haB, _⟩
          · exact (Finset.disjoint_left.mp hdisj ((hmem_side b).1 hb0) hbB).elim
          · exact (Finset.disjoint_left.mp hdisj ((hmem_side a).1 ha0) haB).elim
        · exact Or.inl ⟨ha0, hb1⟩
        · exact Or.inr ⟨ha1, hb0⟩
        · rcases hAB _ _ hab with ⟨haA, _⟩ | ⟨_, hbA⟩
          · exact (Finset.disjoint_left.mp hdisj haA ((hmem_side a).2 ha1)).elim
          · exact (Finset.disjoint_left.mp hdisj hbA ((hmem_side b).2 hb1)).elim
      rcases hLR _ _ h01 with ⟨h0L, _⟩ | ⟨h0R, _⟩
      · exact hside_aux L R hL hR hdisjLR hunivLR hLR h0L
      · exact hside_aux R L hR hL hdisjLR.symm (Finset.union_comm L R ▸ hunivLR)
          (fun a b h => (hLR a b h).symm) h0R
    exact star_row _ _ (fun i A => mark i (A.image p)) (fun i A B => uses i (A.image p) (B.image p))
      hbip_side (fun a b => (hD' a b).trans (hshape a b)) hc' hm' hu' hstar'
  · have hs0 : Equiv.swap (4 : Fin 6) 5 0 = 0 := by decide
    have hs1 : Equiv.swap (4 : Fin 6) 5 1 = 1 := by decide
    have hs2 : Equiv.swap (4 : Fin 6) 5 2 = 2 := by decide
    have hs3 : Equiv.swap (4 : Fin 6) 5 3 = 3 := by decide
    have hs4 : Equiv.swap (4 : Fin 6) 5 4 = 5 := by decide
    have hs5 : Equiv.swap (4 : Fin 6) 5 5 = 4 := by decide
    have hswap_ok : ∀ a b : Fin 6,
        (((Equiv.swap (4 : Fin 6) 5 a, Equiv.swap (4 : Fin 6) 5 b) ∈
            ([(0,1),(1,2),(2,3)] : List (Fin 6 × Fin 6)) ∨
          (Equiv.swap (4 : Fin 6) 5 b, Equiv.swap (4 : Fin 6) 5 a) ∈
            ([(0,1),(1,2),(2,3)] : List (Fin 6 × Fin 6))) ↔
         ((a,b) ∈ ([(0,1),(1,2),(2,3)] : List (Fin 6 × Fin 6)) ∨
          (b,a) ∈ ([(0,1),(1,2),(2,3)] : List (Fin 6 × Fin 6)))) := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hs0, hs1, hs2, hs3, hs4, hs5]
    have h01 : F.Adj (p 0) (p 1) := ((hshape 0 1).2 (Or.inl (by decide))).2.2
    have h12 : F.Adj (p 1) (p 2) := ((hshape 1 2).2 (Or.inl (by decide))).2.2
    have h23 : F.Adj (p 2) (p 3) := ((hshape 2 3).2 (Or.inl (by decide))).2.2
    have hpath3 (A B : Finset (Fin 6)) (hA : A.card = 3) (hB : B.card = 3)
        (hdisj : Disjoint A B) (huniv : A ∪ B = univ)
        (hAB : ∀ a b, F.Adj a b → (a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A))
        (hp0 : p 0 ∈ A) : False := by
      have hp1 : p 1 ∈ B := by
        rcases hAB _ _ h01 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (Finset.disjoint_left.mp hdisj hp0 h).elim
      have hp2 : p 2 ∈ A := by
        rcases hAB _ _ h12 with ⟨h, _⟩ | ⟨_, h⟩
        · exact (Finset.disjoint_left.mp hdisj h hp1).elim
        · exact h
      have hp3 : p 3 ∈ B := by
        rcases hAB _ _ h23 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (Finset.disjoint_left.mp hdisj hp2 h).elim
      have hcase4 : (p 4 ∈ A ∧ p 5 ∈ B) ∨ (p 4 ∈ B ∧ p 5 ∈ A) := by
        have h4 : p 4 ∈ A ∨ p 4 ∈ B := Finset.mem_union.mp (huniv ▸ Finset.mem_univ _)
        have h5 : p 5 ∈ A ∨ p 5 ∈ B := Finset.mem_union.mp (huniv ▸ Finset.mem_univ _)
        rcases h4 with h4A | h4B <;> rcases h5 with h5A | h5B
        · exfalso
          have hsub : {p 0, p 2, p 4, p 5} ⊆ A := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have hcard : ({p 0, p 2, p 4, p 5} : Finset (Fin 6)).card = 4 := by
            have h02 : p 0 ≠ p 2 := fun h => by have := p.injective h; omega
            have h04 : p 0 ≠ p 4 := fun h => by have := p.injective h; omega
            have h05 : p 0 ≠ p 5 := fun h => by have := p.injective h; omega
            have h24 : p 2 ≠ p 4 := fun h => by have := p.injective h; omega
            have h25 : p 2 ≠ p 5 := fun h => by have := p.injective h; omega
            have h45 : p 4 ≠ p 5 := fun h => by have := p.injective h; omega
            rw [Finset.card_insert_of_notMem (by simp [h02, h04, h05]),
              Finset.card_insert_of_notMem (by simp [h24, h25]),
              Finset.card_insert_of_notMem (by simp [h45]), Finset.card_singleton]
          have hle := Finset.card_le_card hsub
          omega
        · exact Or.inl ⟨h4A, h5B⟩
        · exact Or.inr ⟨h4B, h5A⟩
        · exfalso
          have hsub : {p 1, p 3, p 4, p 5} ⊆ B := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have hcard : ({p 1, p 3, p 4, p 5} : Finset (Fin 6)).card = 4 := by
            have h13 : p 1 ≠ p 3 := fun h => by have := p.injective h; omega
            have h14 : p 1 ≠ p 4 := fun h => by have := p.injective h; omega
            have h15 : p 1 ≠ p 5 := fun h => by have := p.injective h; omega
            have h34 : p 3 ≠ p 4 := fun h => by have := p.injective h; omega
            have h35 : p 3 ≠ p 5 := fun h => by have := p.injective h; omega
            have h45 : p 4 ≠ p 5 := fun h => by have := p.injective h; omega
            rw [Finset.card_insert_of_notMem (by simp [h13, h14, h15]),
              Finset.card_insert_of_notMem (by simp [h34, h35]),
              Finset.card_insert_of_notMem (by simp [h45]), Finset.card_singleton]
          have hle := Finset.card_le_card hsub
          omega
      rcases hcase4 with ⟨hp4, hp5⟩ | ⟨hp4, hp5⟩
      · obtain ⟨hD', hc', hm', hu', hdis', _⟩ :=
          transport_hyp F S mark uses p hcover hmarked hused hdisjoint hstar_rule
        have hpar : ∀ x : Fin 6, (x.val % 2 = 0 → p x ∈ A) ∧ (x.val % 2 = 1 → p x ∈ B) := by
          intro x
          fin_cases x <;> simp [hp0, hp1, hp2, hp3, hp4, hp5]
        have hbip : ∀ a b : Fin 6, F.Adj (p a) (p b) → a.val % 2 ≠ b.val % 2 := by
          intro a b hab heq
          have ha2 : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
          rcases ha2 with ha0 | ha1
          · have hb0 : b.val % 2 = 0 := heq.symm.trans ha0
            rcases hAB _ _ hab with ⟨_, hbB⟩ | ⟨haB, _⟩
            · exact Finset.disjoint_left.mp hdisj ((hpar b).1 hb0) hbB
            · exact Finset.disjoint_left.mp hdisj ((hpar a).1 ha0) haB
          · have hb1 : b.val % 2 = 1 := heq.symm.trans ha1
            rcases hAB _ _ hab with ⟨haA, _⟩ | ⟨_, hbA⟩
            · exact Finset.disjoint_left.mp hdisj haA ((hpar a).2 ha1)
            · exact Finset.disjoint_left.mp hdisj hbA ((hpar b).2 hb1)
        exact three_edge_path_row _ _ (fun i A => mark i (A.image p)) (fun i A B => uses i (A.image p) (B.image p))
          hbip (fun a b => (hD' a b).trans (hshape a b)) hc' hm' hu' hdis'
      · let q : Equiv.Perm (Fin 6) := (Equiv.swap (4 : Fin 6) 5).trans p
        obtain ⟨hD', hc', hm', hu', hdis', _⟩ :=
          transport_hyp F S mark uses q hcover hmarked hused hdisjoint hstar_rule
        have hq : ∀ x : Fin 6, q x = p (Equiv.swap (4 : Fin 6) 5 x) := fun _ => rfl
        have hs0 : Equiv.swap (4 : Fin 6) 5 0 = 0 := by decide
        have hs1 : Equiv.swap (4 : Fin 6) 5 1 = 1 := by decide
        have hs2 : Equiv.swap (4 : Fin 6) 5 2 = 2 := by decide
        have hs3 : Equiv.swap (4 : Fin 6) 5 3 = 3 := by decide
        have hs4 : Equiv.swap (4 : Fin 6) 5 4 = 5 := by decide
        have hs5 : Equiv.swap (4 : Fin 6) 5 5 = 4 := by decide
        have hpar : ∀ x : Fin 6, (x.val % 2 = 0 → q x ∈ A) ∧ (x.val % 2 = 1 → q x ∈ B) := by
          intro x
          fin_cases x <;> simp [hq, hs0, hs1, hs2, hs3, hs4, hs5, hp0, hp1, hp2, hp3, hp4, hp5]
        have hbip : ∀ a b : Fin 6, F.Adj (q a) (q b) → a.val % 2 ≠ b.val % 2 := by
          intro a b hab heq
          have ha2 : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
          rcases ha2 with ha0 | ha1
          · have hb0 : b.val % 2 = 0 := heq.symm.trans ha0
            rcases hAB _ _ hab with ⟨_, hbB⟩ | ⟨haB, _⟩
            · exact Finset.disjoint_left.mp hdisj ((hpar b).1 hb0) hbB
            · exact Finset.disjoint_left.mp hdisj ((hpar a).1 ha0) haB
          · have hb1 : b.val % 2 = 1 := heq.symm.trans ha1
            rcases hAB _ _ hab with ⟨haA, _⟩ | ⟨_, hbA⟩
            · exact Finset.disjoint_left.mp hdisj haA ((hpar a).2 ha1)
            · exact Finset.disjoint_left.mp hdisj hbA ((hpar b).2 hb1)
        exact three_edge_path_row _ _ (fun i A => mark i (A.image q)) (fun i A B => uses i (A.image q) (B.image q))
          hbip (fun a b => ((hD' a b).trans (hshape _ _)).trans (hswap_ok a b))
          hc' hm' hu' hdis'
    rcases hLR _ _ h01 with ⟨h0L, _⟩ | ⟨h0R, _⟩
    · exact hpath3 L R hL hR hdisjLR hunivLR hLR h0L
    · exact hpath3 R L hR hL hdisjLR.symm (Finset.union_comm L R ▸ hunivLR)
        (fun a b h => (hLR a b h).symm) h0R
  · obtain ⟨hD', hc', hm', hu', hdis', _⟩ :=
      transport_hyp F S mark uses p hcover hmarked hused hdisjoint hstar_rule
    have h01 : F.Adj (p 0) (p 1) := ((hshape 0 1).2 (Or.inl (by decide))).2.2
    have h12 : F.Adj (p 1) (p 2) := ((hshape 1 2).2 (Or.inl (by decide))).2.2
    have h23 : F.Adj (p 2) (p 3) := ((hshape 2 3).2 (Or.inl (by decide))).2.2
    have h34 : F.Adj (p 3) (p 4) := ((hshape 3 4).2 (Or.inl (by decide))).2.2
    have hpath4 (A B : Finset (Fin 6)) (hA : A.card = 3) (hB : B.card = 3)
        (hdisj : Disjoint A B) (huniv : A ∪ B = univ)
        (hAB : ∀ a b, F.Adj a b → (a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A))
        (hp0 : p 0 ∈ A) : ∀ a b : Fin 6, F.Adj (p a) (p b) → a.val % 2 ≠ b.val % 2 := by
      have hp1 : p 1 ∈ B := by
        rcases hAB _ _ h01 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (Finset.disjoint_left.mp hdisj hp0 h).elim
      have hp2 : p 2 ∈ A := by
        rcases hAB _ _ h12 with ⟨h, _⟩ | ⟨_, h⟩
        · exact (Finset.disjoint_left.mp hdisj h hp1).elim
        · exact h
      have hp3 : p 3 ∈ B := by
        rcases hAB _ _ h23 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (Finset.disjoint_left.mp hdisj hp2 h).elim
      have hp4 : p 4 ∈ A := by
        rcases hAB _ _ h34 with ⟨h, _⟩ | ⟨_, h⟩
        · exact (Finset.disjoint_left.mp hdisj h hp3).elim
        · exact h
      have hA_eq : A = {p 0, p 2, p 4} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · have h02 : p 0 ≠ p 2 := fun h => by have := p.injective h; omega
          have h04 : p 0 ≠ p 4 := fun h => by have := p.injective h; omega
          have h24 : p 2 ≠ p 4 := fun h => by have := p.injective h; omega
          rw [Finset.card_insert_of_notMem (by simp [h02, h04]),
            Finset.card_insert_of_notMem (by simp [h24]), Finset.card_singleton, hA]
      have hp5 : p 5 ∈ B := by
        have hmem : p 5 ∈ A ∪ B := huniv ▸ Finset.mem_univ _
        refine (Finset.mem_union.mp hmem).resolve_left ?_
        rw [hA_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h) <;> have := p.injective h <;> omega
      have hpar : ∀ x : Fin 6, (x.val % 2 = 0 → p x ∈ A) ∧ (x.val % 2 = 1 → p x ∈ B) := by
        intro x
        fin_cases x <;> simp [hp0, hp1, hp2, hp3, hp4, hp5]
      intro a b hab heq
      have ha2 : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
      rcases ha2 with ha0 | ha1
      · have hb0 : b.val % 2 = 0 := heq.symm.trans ha0
        rcases hAB _ _ hab with ⟨_, hbB⟩ | ⟨haB, _⟩
        · exact Finset.disjoint_left.mp hdisj ((hpar b).1 hb0) hbB
        · exact Finset.disjoint_left.mp hdisj ((hpar a).1 ha0) haB
      · have hb1 : b.val % 2 = 1 := heq.symm.trans ha1
        rcases hAB _ _ hab with ⟨haA, _⟩ | ⟨_, hbA⟩
        · exact Finset.disjoint_left.mp hdisj haA ((hpar a).2 ha1)
        · exact Finset.disjoint_left.mp hdisj hbA ((hpar b).2 hb1)
    have hbip : ∀ a b : Fin 6, F.Adj (p a) (p b) → a.val % 2 ≠ b.val % 2 := by
      rcases hLR _ _ h01 with ⟨h0L, _⟩ | ⟨h0R, _⟩
      · exact hpath4 L R hL hR hdisjLR hunivLR hLR h0L
      · exact hpath4 R L hR hL hdisjLR.symm (Finset.union_comm L R ▸ hunivLR)
          (fun a b h => (hLR a b h).symm) h0R
    exact four_edge_path_row _ _ (fun i A => mark i (A.image p)) (fun i A B => uses i (A.image p) (B.image p))
      hbip (fun a b => (hD' a b).trans (hshape a b)) hc' hm' hu' hdis'
  · obtain ⟨hD', hc', hm', hu', hdis', _⟩ :=
      transport_hyp F S mark uses p hcover hmarked hused hdisjoint hstar_rule
    exact cycle_row _ _ (fun i A => mark i (A.image p)) (fun i A B => uses i (A.image p) (B.image p))
      (fun a b => (hD' a b).trans (hshape a b)) hc' hm' hu' hdis'

end PaperFour.IntersectingMarkedShapesClose

#print axioms PaperFour.IntersectingMarkedShapesClose.intersecting_marked_shapes_close
