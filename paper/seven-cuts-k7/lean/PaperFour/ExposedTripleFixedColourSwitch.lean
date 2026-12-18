import PaperFour.SwitchOne
import PaperFour.SinglePalette
import PaperFour.SidePath
import PaperFour.PreservedPath

namespace PaperFour.ExposedTripleFixedColourSwitch
open C21 C21.Graph Finset
open scoped Classical
private theorem exposed_pair_eq {V : Type*} [DecidableEq V] {u v p q : V}
    (huv : u ≠ v) :
    ({u, v} : Finset V) = {p, q} ↔
      (u = p ∧ v = q) ∨ (u = q ∧ v = p) := by
  constructor
  · intro h
    have hu : u ∈ ({p, q} : Finset V) := by rw [← h]; simp
    have hv : v ∈ ({p, q} : Finset V) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (huv (hu.trans hv.symm)).elim
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact (huv (hu.trans hv.symm)).elim
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · rw [hu, hv]
    · rw [hu, hv]
      ext t
      simp [or_comm]

private theorem exposed_component_swap (G : Graph) (D : Finset (Fin G.n))
    (f : Fin G.n → Fin 6) (p : Fin G.n) (i j : Fin 6)
    (hp : ∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → f u ≠ f v) :
    let C := fun t => Within G.graph (fun v => v ∈ D ∧ (f v = i ∨ f v = j)) p t
    ∃ g : Fin G.n → Fin 6,
      (∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → g u ≠ g v) ∧
      (∀ t, C t → g t = (Equiv.swap i j) (f t)) ∧
      (∀ t, ¬ C t → g t = f t) := by
  classical
  let C := fun t => Within G.graph (fun v => v ∈ D ∧ (f v = i ∨ f v = j)) p t
  let B : Finset (Fin G.n) := Finset.univ \ D
  let g := fun t => if C t then (Equiv.swap i j) (f t) else f t
  have hB (t : Fin G.n) : t ∉ B ↔ t ∈ D := by simp [B]
  have hp' (u : Fin G.n) (hu : u ∉ B) (v : Fin G.n) (hv : v ∉ B) :
      G.graph.Adj u v → f u ≠ f v := hp u ((hB u).1 hu) v ((hB v).1 hv)
  have hsub (t : Fin G.n) (ht : C t) : t ∉ B ∧ (f t = i ∨ f t = j) :=
    ⟨(hB t).2 ht.finish.1, ht.finish.2⟩
  have hclosed (u v : Fin G.n) (hu : C u) (e : G.graph.Adj u v)
      (hv : v ∉ B) (hc : f v = i ∨ f v = j) : C v :=
    hu.step e ⟨(hB v).1 hv, hc⟩
  have hmem (t : Fin G.n) (ht : C t) : g t = (Equiv.swap i j) (f t) := by
    simp [g, ht]
  have hnot (t : Fin G.n) (ht : ¬ C t) : g t = f t := by simp [g, ht]
  refine ⟨g, ?_, hmem, hnot⟩
  intro u hu v hv e
  exact SidePath.partial_swap_proper G 6 B f g i j C hp' hsub hclosed hmem hnot
    u ((hB u).2 hu) v ((hB v).2 hv) e

private theorem exposed_component_carrier (G : Graph) (D T : Finset (Fin G.n))
    (P : Fin G.n → Prop) (u v : Fin G.n)
    (hu : u ∈ T) (hv : v ∈ T) (p : Within G.graph P u v)
    (hD : ∀ t, P t → t ∈ D) (hT : ∀ t ∈ T, P t → t = u ∨ t = v) :
    ∃ X : Finset (Fin G.n),
      (X ⊆ D ∧ X ∩ T = {u, v} ∧
        (∀ s ∈ X, ∀ t ∈ X, Within G.graph (fun w => w ∈ X) s t)) ∧
      ∀ t ∈ X, P t := by
  classical
  let X := Finset.univ.filter (fun t => Within G.graph P u t)
  have hm (t : Fin G.n) : t ∈ X ↔ Within G.graph P u t := by simp [X]
  have hP (t : Fin G.n) (ht : t ∈ X) : P t := ((hm t).1 ht).finish
  have liftPath (t : Fin G.n) (q : Within G.graph P u t) :
      Within G.graph (fun w => w ∈ X) u t := by
    induction q with
    | refl h => exact .refl ((hm _).2 (.refl h))
    | step q e h ih => exact .step ih e ((hm _).2 (.step q e h))
  refine ⟨X, ⟨?_, ?_, ?_⟩, hP⟩
  · intro t ht
    exact hD t (hP t ht)
  · ext t
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun ht => hT t ht.2 (hP t ht.1)
    · rintro (h | h)
      · rw [h]
        exact ⟨(hm u).2 (.refl p.start), hu⟩
      · rw [h]
        exact ⟨(hm v).2 p, hv⟩
  · intro s hs t ht
    exact (liftPath s ((hm s).1 hs)).reverse.trans (liftPath t ((hm t).1 ht))
private theorem exposed_drop_pair (G : Graph) (D T : Finset (Fin G.n))
    (N : Finset (Finset (Fin G.n))) (f : Fin G.n → Fin 6) (p q : Fin G.n)
    (k : Fin 6) (hTD : T ⊆ D) (hp : p ∈ T)
    (hproper : ∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → f u ≠ f v)
    (hmatch : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      (f u = f v ↔ ({u,v} : Finset (Fin G.n)) ∈ insert {p,q} N))
    (hk : ∀ t ∈ T, f t ≠ k) (hN : ∀ U ∈ N, p ∉ U)
    (hpath : ¬ Within G.graph (fun t => t ∈ D ∧ (f t = f p ∨ f t = k)) p q) :
    ∃ g : Fin G.n → Fin 6,
      (∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → g u ≠ g v) ∧
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v →
        (g u = g v ↔ ({u,v} : Finset (Fin G.n)) ∈ N)) := by
  classical
  obtain ⟨g, hg, hswap, hstay⟩ :=
    exposed_component_swap G D f p (f p) k hproper
  have hgp : g p = k := by
    simpa using hswap p (.refl ⟨hTD hp, Or.inl rfl⟩)
  have hfix (t : Fin G.n) (ht : t ∈ T) (htp : t ≠ p) : g t = f t := by
    apply hstay t
    intro path
    rcases path.finish.2 with he | he
    · have hpair := (hmatch t ht p hp htp).1 he
      rcases Finset.mem_insert.mp hpair with heq | hmem
      · rcases (exposed_pair_eq htp).1 heq with h | h
        · exact htp h.1
        · have htq := h.1
          rw [htq] at path
          exact hpath path
      · exact hN _ hmem (by simp)
    · exact hk t ht he
  refine ⟨g, hg, ?_⟩
  intro u hu v hv huv
  by_cases hup : u = p
  · subst u
    rw [hgp, hfix v hv huv.symm]
    exact ⟨fun he => (hk v hv he.symm).elim, fun he => (hN _ he (by simp)).elim⟩
  by_cases hvp : v = p
  · subst v
    rw [hgp, hfix u hu huv]
    exact ⟨fun he => (hk u hu he).elim, fun he => (hN _ he (by simp)).elim⟩
  have hne : ({u,v} : Finset (Fin G.n)) ≠ {p,q} := by
    intro he
    rcases (exposed_pair_eq huv).1 he with h | h
    · exact hup h.1
    · exact hvp h.2
  rw [hfix u hu hup, hfix v hv hvp, hmatch u hu v hv huv]
  simp [hne]
private theorem exposed_move_pair (G : Graph) (D T : Finset (Fin G.n))
    (N : Finset (Finset (Fin G.n))) (f : Fin G.n → Fin 6) (p q r : Fin G.n)
    (hTD : T ⊆ D) (hp : p ∈ T) (hpq : p ≠ q) (hpr : p ≠ r)
    (hproper : ∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → f u ≠ f v)
    (hmatch : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      (f u = f v ↔ ({u,v} : Finset (Fin G.n)) ∈ insert {p,q} N))
    (hN : ∀ U ∈ N, p ∉ U) (huniq : ∀ t ∈ T, f t = f r → t = r)
    (hblocked : ∀ w, w = q ∨ w = r →
      ¬ Within G.graph
        (fun t => (t ∈ D ∧ (f t = f p ∨ f t = f r)) ∧ (t ≠ q ∧ t ≠ r ∨ t = w)) p w) :
    ∃ g : Fin G.n → Fin 6,
      (∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → g u ≠ g v) ∧
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v →
        (g u = g v ↔ ({u,v} : Finset (Fin G.n)) ∈ insert {p,r} N)) := by
  classical
  let E := fun t => t ∈ D ∧ (f t = f p ∨ f t = f r)
  let E₀ := fun t => E t ∧ t ≠ q ∧ t ≠ r
  have extend (u v : Fin G.n) (path : Within G.graph E₀ p u)
      (e : G.graph.Adj u v) (hv : E v) : Within G.graph E₀ p v := by
    have hit (w : Fin G.n) (hw : w = q ∨ w = r) (ev : v = w) : False := by
      have path' : Within G.graph (fun t => E t ∧ (t ≠ q ∧ t ≠ r ∨ t = w)) p u :=
        Within.mono (fun _ ht => ⟨ht.1, Or.inl ht.2⟩) path
      have last : Within G.graph (fun t => E t ∧ (t ≠ q ∧ t ≠ r ∨ t = w)) p v :=
        path'.step e ⟨hv, Or.inr ev⟩
      exact hblocked w hw (ev ▸ last)
    exact .step path e ⟨hv, hit q (Or.inl rfl), hit r (Or.inr rfl)⟩
  have trim (t : Fin G.n) (path : Within G.graph E p t) : Within G.graph E₀ p t := by
    induction path with
    | refl h => exact .refl ⟨h, hpq, hpr⟩
    | step _ e h ih => exact extend _ _ ih e h
  obtain ⟨g, hg, hswap, hstay⟩ :=
    exposed_component_swap G D f p (f p) (f r) hproper
  have hgp : g p = f r := by
    simpa using hswap p (.refl ⟨hTD hp, Or.inl rfl⟩)
  have hfix (t : Fin G.n) (ht : t ∈ T) (htp : t ≠ p) : g t = f t := by
    apply hstay t
    intro path
    have h := (trim t path).finish
    rcases h.1.2 with he | he
    · rcases Finset.mem_insert.mp ((hmatch t ht p hp htp).1 he) with heq | hmem
      · rcases (exposed_pair_eq htp).1 heq with heq | heq
        · exact htp heq.1
        · exact h.2.1 heq.1
      · exact hN _ hmem (by simp)
    · exact h.2.2 (huniq t ht he)
  have hnew (t : Fin G.n) (ht : t ∈ T) (htp : t ≠ p) :
      f r = f t ↔ ({p,t} : Finset (Fin G.n)) ∈ insert {p,r} N := by
    rw [Finset.mem_insert]
    constructor
    · intro he
      rw [huniq t ht he.symm]
      exact Or.inl rfl
    · rintro (he | he)
      · rcases (exposed_pair_eq htp.symm).1 he with h | h
        · rw [h.2]
        · exact (htp h.2).elim
      · exact (hN _ he (by simp)).elim
  refine ⟨g, hg, ?_⟩
  intro u hu v hv huv
  by_cases hup : u = p
  · subst u
    rw [hgp, hfix v hv huv.symm]
    exact hnew v hv huv.symm
  by_cases hvp : v = p
  · subst v
    have he : ({u,p} : Finset (Fin G.n)) = {p,u} := by
      ext t
      simp [or_comm]
    rw [hgp, hfix u hu huv, he]
    exact (show f u = f r ↔ f r = f u from eq_comm).trans (hnew u hu huv)
  have hne (w : Fin G.n) : ({u,v} : Finset (Fin G.n)) ≠ {p,w} := by
    intro he
    rcases (exposed_pair_eq huv).1 he with he | he
    · exact hup he.1
    · exact hvp he.2
  rw [hfix u hu hup, hfix v hv hvp, hmatch u hu v hv huv]
  simp [hne q, hne r]
private theorem exposed_colour_disjoint {V : Type*} {f : V → Fin 6}
    {X Y : Finset V} {i j k l : Fin 6}
    (hX : ∀ v ∈ X, f v = i ∨ f v = j)
    (hY : ∀ v ∈ Y, f v = k ∨ f v = l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Disjoint X Y := by
  rw [Finset.disjoint_left]
  intro v hv hw
  rcases hX v hv with hi | hj <;> rcases hY v hw with hk | hl
  · exact hik (hi.symm.trans hk)
  · exact hil (hi.symm.trans hl)
  · exact hjk (hj.symm.trans hk)
  · exact hjl (hj.symm.trans hl)

theorem exposed_triple_fixed_colour_switch : ∀ (G : Graph) (A T : Finset (Fin G.n)) (a b c d x y z : Fin G.n) (f : Fin G.n → Fin 6), Disjoint A T → [a,b,c,d,x,y,z].Nodup → T = ({a,b,c,d,x,y,z} : Finset (Fin G.n)) → ¬ G.graph.Adj x z → let exactOn := fun (m : Finset (Finset (Fin G.n))) (g : Fin G.n → Fin 6) => (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧ (∀ u ∈ T, ∀ v ∈ T, u ≠ v → (g u = g v ↔ ({u,v} : Finset (Fin G.n)) ∈ m)); let carrier := fun (X : Finset (Fin G.n)) (u v : Fin G.n) => X ⊆ A ∪ T ∧ X ∩ T = {u,v} ∧ (∀ p ∈ X, ∀ q ∈ X, Within G.graph (fun w => w ∈ X) p q); let linked := fun w => ∃ X Y Z : Finset (Fin G.n), carrier X a b ∧ carrier Y c d ∧ carrier Z x w ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z; exactOn {{a,b},{c,d},{x,y}} f → (¬ ∃ g, exactOn {{a,b},{c,d},{x,z}} g) → ¬ linked y → ¬ linked z → ∃ g, exactOn {{a,b},{x,y}} g ∨ exactOn {{c,d},{x,y}} g := by
  classical
  intro G A T a b c d x y z f _hAT hn hT _hnon
  dsimp only
  intro hinit hforb hly hlz
  simp [List.nodup_cons] at hn
  obtain ⟨⟨hab,hac,had,hax,hay,haz⟩, ⟨hbc,hbd,hbx,hby,hbz⟩,
    ⟨hcd,hcx,hcy,hcz⟩, ⟨hdx,hdy,hdz⟩, ⟨hxy,hxz⟩, hyz⟩ := hn
  let D := A ∪ T
  let P : Finset (Fin G.n) := {a,b}
  let Q : Finset (Fin G.n) := {c,d}
  let R : Finset (Fin G.n) := {x,y}
  let M : Finset (Finset (Fin G.n)) := {P,Q,R}
  have ha : a ∈ T := by simp [hT]
  have hb : b ∈ T := by simp [hT]
  have hc : c ∈ T := by simp [hT]
  have hd : d ∈ T := by simp [hT]
  have hx : x ∈ T := by simp [hT]
  have hy : y ∈ T := by simp [hT]
  have hz : z ∈ T := by simp [hT]
  have hTD : T ⊆ D := by
    intro t ht
    exact Finset.mem_union.mpr (Or.inr ht)
  have hp : ∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → f u ≠ f v := hinit.1
  have hm : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      (f u = f v ↔ ({u,v} : Finset (Fin G.n)) ∈ M) := hinit.2
  have hFa (t : Fin G.n) (ht : t ∈ T) : f t = f a ↔ t ∈ P := by
    by_cases e : t = a
    · simp [e, P]
    · simpa [M, P, Q, R, exposed_pair_eq e, e, hab, hac, had, hax, hay] using
        hm t ht a ha e
  have hFc (t : Fin G.n) (ht : t ∈ T) : f t = f c ↔ t ∈ Q := by
    by_cases e : t = c
    · simp [e, Q]
    · simpa [M, P, Q, R, exposed_pair_eq e, e, Ne.symm hac, Ne.symm hbc, hcd, hcx, hcy]
        using hm t ht c hc e
  have hFx (t : Fin G.n) (ht : t ∈ T) : f t = f x ↔ t ∈ R := by
    by_cases e : t = x
    · simp [e, R]
    · simpa [M, P, Q, R, exposed_pair_eq e, e, Ne.symm hax, Ne.symm hbx, Ne.symm hcx,
        Ne.symm hdx, hxy] using hm t ht x hx e
  have hFz (t : Fin G.n) (ht : t ∈ T) : f t = f z ↔ t = z := by
    by_cases e : t = z
    · simp [e]
    · simpa [M, P, Q, R, exposed_pair_eq e, e, Ne.symm haz, Ne.symm hbz, Ne.symm hcz,
        Ne.symm hdz, Ne.symm hxz, Ne.symm hyz] using hm t ht z hz e
  let L : Finset (Fin 6) := {f a, f c, f x, f z}
  have hL (t : Fin G.n) (ht : t ∈ T) : f t ∈ L := by
    have eb : f b = f a := (hFa b hb).2 (by simp [P])
    have ed : f d = f c := (hFc d hd).2 (by simp [Q])
    have ey : f y = f x := (hFx y hy).2 (by simp [R])
    rw [hT] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with e | e | e | e | e | e | e <;> simp [e, L, eb, ed, ey]
  have hle (i : Fin 6) (F : Finset (Fin 6)) : (insert i F).card ≤ F.card + 1 := by
    by_cases hi : i ∈ F
    · rw [Finset.insert_eq_of_mem hi]
      exact Nat.le_succ _
    · exact le_of_eq (Finset.card_insert_of_notMem hi)
  have hLc : L.card ≤ 4 := by
    calc
      L.card ≤ ({f c, f x, f z} : Finset (Fin 6)).card + 1 := hle (f a) {f c, f x, f z}
      _ ≤ ({f x, f z} : Finset (Fin 6)).card + 2 :=
        Nat.add_le_add_right (hle (f c) {f x, f z}) 1
      _ ≤ ({f z} : Finset (Fin 6)).card + 3 :=
        Nat.add_le_add_right (hle (f x) {f z}) 2
      _ = 4 := by simp
  have fresh (F : Finset (Fin 6)) (hF : F.card < 6) : ∃ i, i ∉ F := by
    by_contra h
    have hsub : (Finset.univ : Finset (Fin 6)) ⊆ F := by
      intro i _
      by_contra hi
      exact h ⟨i, hi⟩
    have hcard : 6 ≤ F.card := by simpa using Finset.card_le_card hsub
    exact (Nat.not_lt_of_ge hcard) hF
  obtain ⟨i, hi⟩ := fresh L (Nat.lt_of_le_of_lt hLc (by decide))
  have hLi : (insert i L).card ≤ 5 := (hle i L).trans (Nat.add_le_add_right hLc 1)
  obtain ⟨j, hj⟩ := fresh (insert i L) (Nat.lt_of_le_of_lt hLi (by decide))
  have hij : i ≠ j := fun e => hj (Finset.mem_insert.mpr (Or.inl e.symm))
  have hiT (t : Fin G.n) (ht : t ∈ T) : f t ≠ i := by
    intro e
    have h := hL t ht
    rw [e] at h
    exact hi h
  have hjT (t : Fin G.n) (ht : t ∈ T) : f t ≠ j := by
    intro e
    have h := hL t ht
    rw [e] at h
    exact hj (Finset.mem_insert.mpr (Or.inr h))
  let I := fun t => t ∈ D ∧ (f t = f a ∨ f t = i)
  let J := fun t => t ∈ D ∧ (f t = f c ∨ f t = j)
  by_cases na : ¬ Within G.graph I a b
  · have hN (U : Finset (Fin G.n)) (hU : U ∈ ({Q,R} : Finset (Finset (Fin G.n)))) :
        a ∉ U := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with e | e <;> rw [e] <;> simp [Q, R, hac, had, hax, hay]
    obtain ⟨g, hg, he⟩ := exposed_drop_pair G D T {Q,R} f a b i hTD ha hp hm hiT hN na
    exact ⟨g, Or.inr ⟨hg, he⟩⟩
  have pa : Within G.graph I a b := not_not.mp na
  by_cases nc : ¬ Within G.graph J c d
  · have hM : M = insert Q ({P,R} : Finset (Finset (Fin G.n))) := by
      apply Finset.ext
      intro U
      simp only [M, Finset.mem_insert, Finset.mem_singleton, or_left_comm]
    have hm' := hm
    rw [hM] at hm'
    have hN (U : Finset (Fin G.n)) (hU : U ∈ ({P,R} : Finset (Finset (Fin G.n)))) :
        c ∉ U := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with e | e <;> rw [e] <;> simp [P, R, Ne.symm hac, Ne.symm hbc, hcx, hcy]
    obtain ⟨g, hg, he⟩ := exposed_drop_pair G D T {P,R} f c d j hTD hc hp hm' hjT hN nc
    exact ⟨g, Or.inl ⟨hg, he⟩⟩
  have pc : Within G.graph J c d := not_not.mp nc
  obtain ⟨X, hX, hXI⟩ := exposed_component_carrier G D T I a b ha hb pa
    (fun _ h => h.1) (by
      intro t ht h
      rcases h.2 with e | e
      · simpa [P] using (hFa t ht).1 e
      · exact (hiT t ht e).elim)
  obtain ⟨Y, hY, hYJ⟩ := exposed_component_carrier G D T J c d hc hd pc
    (fun _ h => h.1) (by
      intro t ht h
      rcases h.2 with e | e
      · simpa [Q] using (hFc t ht).1 e
      · exact (hjT t ht e).elim)
  have fac : f a ≠ f c := by
    intro e
    simpa [P, Ne.symm hac, Ne.symm hbc] using (hFa c hc).1 e.symm
  have fax : f a ≠ f x := by
    intro e
    simpa [R, hax, hay] using (hFx a ha).1 e
  have faz : f a ≠ f z := fun e => haz ((hFz a ha).1 e)
  have fcx : f c ≠ f x := by
    intro e
    simpa [R, hcx, hcy] using (hFx c hc).1 e
  have fcz : f c ≠ f z := fun e => hcz ((hFz c hc).1 e)
  have hXY : Disjoint X Y :=
    exposed_colour_disjoint (fun t ht => (hXI t ht).2) (fun t ht => (hYJ t ht).2)
      fac (hjT a ha) (Ne.symm (hiT c hc)) hij
  let E := fun w t => (t ∈ D ∧ (f t = f x ∨ f t = f z)) ∧ (t ≠ y ∧ t ≠ z ∨ t = w)
  have hblocked (w : Fin G.n) (hw : w = y ∨ w = z)
      (path : Within G.graph (E w) x w) : False := by
    have hwT : w ∈ T := by
      rcases hw with e | e
      · rw [e]; exact hy
      · rw [e]; exact hz
    obtain ⟨Z, hZ, hZE⟩ := exposed_component_carrier G D T (E w) x w hx hwT path
      (fun _ h => h.1.1) (by
        intro t ht h
        rcases h.1.2 with e | e
        · have he : t = x ∨ t = y := by simpa [R] using (hFx t ht).1 e
          rcases he with he | he
          · exact Or.inl he
          · exact Or.inr (h.2.resolve_left (fun hn => hn.1 he))
        · exact Or.inr (h.2.resolve_left (fun hn => hn.2 ((hFz t ht).1 e))))
    have hXZ : Disjoint X Z :=
      exposed_colour_disjoint (fun t ht => (hXI t ht).2) (fun t ht => (hZE t ht).1.2)
        fax faz (Ne.symm (hiT x hx)) (Ne.symm (hiT z hz))
    have hYZ : Disjoint Y Z :=
      exposed_colour_disjoint (fun t ht => (hYJ t ht).2) (fun t ht => (hZE t ht).1.2)
        fcx fcz (Ne.symm (hjT x hx)) (Ne.symm (hjT z hz))
    rcases hw with e | e
    · rw [e] at hZ
      exact hly ⟨X, Y, Z, hX, hY, hZ, hXY, hXZ, hYZ⟩
    · rw [e] at hZ
      exact hlz ⟨X, Y, Z, hX, hY, hZ, hXY, hXZ, hYZ⟩
  have hM : M = insert R ({P,Q} : Finset (Finset (Fin G.n))) := by
    apply Finset.ext
    intro U
    simp only [M, Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc]
  have hm' := hm
  rw [hM] at hm'
  have hN (U : Finset (Fin G.n)) (hU : U ∈ ({P,Q} : Finset (Finset (Fin G.n)))) :
      x ∉ U := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with e | e <;> rw [e] <;> simp [P, Q, Ne.symm hax, Ne.symm hbx,
      Ne.symm hcx, Ne.symm hdx]
  obtain ⟨g, hg, he⟩ := exposed_move_pair G D T {P,Q} f x y z hTD hx hxy hxz hp hm' hN
    (fun t ht => (hFz t ht).1) hblocked
  have hnew : insert ({x,z} : Finset (Fin G.n)) ({P,Q} : Finset (Finset (Fin G.n))) =
      {P,Q,{x,z}} := by
    apply Finset.ext
    intro U
    simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc]
  rw [hnew] at he
  exact (hforb ⟨g, hg, he⟩).elim

end PaperFour.ExposedTripleFixedColourSwitch

#print axioms PaperFour.ExposedTripleFixedColourSwitch.exposed_triple_fixed_colour_switch
