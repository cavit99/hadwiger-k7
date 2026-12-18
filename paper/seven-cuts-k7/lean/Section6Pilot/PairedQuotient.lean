import Section6Pilot.PairedForest
import PaperFour.SideContract

/-! Contract the rooted bags in the first shore. Also contract any requested
subset of the very same forest, retaining all its other contacts. -/
namespace Section6Pilot.Paired
open C21 C21.Graph Finset Section6Pilot.Family
open scoped Classical
variable {G : Graph} {T A B : Finset (Fin G.n)} {t : I ≃ ↥T}
  {L : Fin G.n → Fin 3} {D : I → Finset (Fin G.n)}
  {l : I → Fin 3} {E : Finset Edge}

theorem Bags.extend (b : Bags G t A L D) {α : Type} (u : I → α) (a : α) :
    ∃ v : Fin G.n → α, (∀ i x, x ∈ D i → v x = u i) ∧
      ∀ x, (¬ ∃ i, x ∈ D i) → v x = a := by
  refine ⟨fun x => if h : ∃ i, x ∈ D i then u h.choose else a, ?_,
    fun _ h => dite_eq_right h⟩
  intro i x hx
  have h : ∃ j, x ∈ D j := ⟨i,hx⟩
  exact (dite_eq_left h).trans (congrArg u (b.unique _ _ _ h.choose_spec hx))

/-- An opposite-family support witness for the components of H and
the inequalities E minus H. -/
def Supports (E H : Finset Edge) (q : Finset (Finset I)) :=
  (∀ i j, Linked H i j → ∃ s ∈ q, i ∈ s ∧ j ∈ s) ∧
  ∀ e ∈ E \ H, ¬ ∃ s ∈ q, e.1 ∈ s ∧ e.2 ∈ s

theorem contractions (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (b : Bags G t A L D) (F : Forest G t l E)
    (touch : ∀ e ∈ E, Touch G D e.1 e.2)
    (H : Finset Edge) (sub : H ⊆ E)
    (ok : ∀ i j, Linked H i j → ¬ G.graph.Adj (t i) (t j)) :
    ∃ q ∈ family G t B, Supports E H q := by
  by_cases ne : E.Nonempty
  swap
  · have rev : G.Separated B A :=
      ⟨sep.1.symm, fun x hx y hy e => sep.2 y hy x hx e.symm⟩
    obtain ⟨q, ⟨g, hg, rfl⟩, _⟩ := exact_block t crit rev (fun x => (cut x).trans and_comm)
      hb ha {0} (singleton_nonempty _) (by simp)
    refine ⟨_, ⟨g,hg,rfl⟩, ?_, fun e h => (ne ⟨e,(mem_sdiff.mp h).1⟩).elim⟩
    intro i j h
    apply (same_block _ _ _).mpr
    have eq := h (fun k => decide (i = k)) (fun e he => (ne ⟨e,sub he⟩).elim)
    rw [(decide_eq_decide.mp eq).mp rfl]
  have big : ∃ k, ∃ z ∈ D k, z ≠ (t k).val := by
    obtain ⟨e,he⟩ := ne
    obtain ⟨x,hx,y,hy,a⟩ := touch e he
    by_cases h : x = (t e.1).val
    · by_cases k : y = (t e.2).val
      · rw [h,k] at a
        exact ((F.valid _ he).2.2 a).elim
      exact ⟨_,y,hy,k⟩
    exact ⟨_,x,hx,h⟩
  obtain ⟨k,z,hz,hne⟩ := big
  let W := {u : I → Bool // Flat H u}
  let c := fun (i : I) (u : W) => u.val i
  have cls (i j) : c i = c j ↔ Linked H i j :=
    ⟨fun eq u hu => congrFun eq ⟨u,hu⟩, fun h => funext fun u => h u.val u.property⟩
  obtain ⟨v, hv, _⟩ := b.extend c (fun _ => false)
  let X : Set (Fin G.n) := ↑(A ∪ T)
  let Y : Set (Fin G.n) := ↑(B ∪ T)
  have ht : ∀ x ∈ X ∩ Y, x ∈ T := by
    intro x hx
    rcases mem_union.mp hx.1 with h | h
    · exact (mem_union.mp hx.2).resolve_left (disjoint_left.mp sep.1 h)
    exact h
  have overlap : ∀ x ∈ X ∩ Y, ∀ y ∈ X ∩ Y, G.graph.Adj x y → v x ≠ v y := by
    intro x hx y hy a eq
    obtain ⟨i,hi⟩ := t.surjective ⟨x,ht x hx⟩
    obtain ⟨j,hj⟩ := t.surjective ⟨y,ht y hy⟩
    have ij : v (t i) = v (t j) := by rw [hi,hj]; exact eq
    rw [hv i _ (b.root i), hv j _ (b.root j)] at ij
    apply ok i j ((cls _ _).mp ij)
    rw [hi,hj]; exact a
  have const (i) : ∀ x ∈ D i, ∀ y ∈ D i, v x = v y :=
    fun x hx y hy => (hv _ _ hx).trans (hv _ _ hy).symm
  obtain ⟨g, mono, cross, proper⟩ := PaperFour.Labels.colour_labels G 6 crit (W → Bool)
    v X Y (D k) (fun x => b.inside k x) (b.connected k)
    ⟨_, hz, _, b.root k, hne⟩ (const k) overlap
  let w := fun i => g (t i)
  have pin (i x) (hx : x ∈ D i) : w i = g x :=
    mono (D i) (fun y => b.inside i y) (b.connected i) (const i) _ (b.root i) _ hx
  have contracted (i j) (h : (i,j) ∈ H) : w i = w j := by
    obtain ⟨x,hx,y,hy,a⟩ := touch (i,j) (sub h)
    have eq : v x = v y := (hv i x hx).trans (((cls i j).mpr
      (fun _ hu => hu (i,j) h)).trans (hv j y hy).symm)
    rw [pin i x hx, pin j y hy]
    have inside : ({x,y} : Set (Fin G.n)) ⊆ X := by
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact b.inside i _ hx
      rw [Set.mem_singleton_iff.mp hu]; exact b.inside j _ hy
    have lab : ∀ u ∈ ({x,y} : Set (Fin G.n)), v u = v y := by
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact eq
      rw [Set.mem_singleton_iff.mp hu]
    exact mono _ inside (PaperFour.SideContract.induce_pair_connected _ a)
      (fun u hu r hr => (lab u hu).trans (lab r hr).symm) x (by simp) y (by simp)
  refine ⟨blocks w, ⟨g,proper,rfl⟩, ?_, ?_⟩
  · intro i j h
    apply (same_block w i j).mpr
    have p := (linked_iff _ _ _).mp h
    clear h
    induction p with
    | rel a b hab => exact contracted a b hab
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jk => exact ih.trans jk
  · intro e he same
    obtain ⟨he, nh⟩ := mem_sdiff.mp he
    obtain ⟨u, _, flat, diff⟩ := F.bridge e he
    obtain ⟨x,hx,y,hy,a⟩ := touch _ he
    have neq : v x ≠ v y := by
      rw [hv _ _ hx, hv _ _ hy]
      intro eq
      apply diff
      apply (cls _ _).mp eq u
      intro d hd
      exact flat d (mem_erase.mpr ⟨fun h => nh (h ▸ hd), sub hd⟩)
    exact cross _ _ a neq ((pin _ _ hx).symm.trans
      (((same_block w _ _).mp same).trans (pin _ _ hy)))

#print axioms contractions
end Section6Pilot.Paired
