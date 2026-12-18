import PaperFour.DegreeOneCompletionSeedWithExceptionalPath

namespace PaperFour.DegreeOneProtectedSeedFromCompulsoryDoubleLink
open C21 C21.Graph Finset
open scoped Classical
private theorem carrier_interiors
    (G : Graph) (B T C : Finset (Fin G.n)) (a b : Fin G.n)
    (hC : C ⊆ B ∪ T) (hCT : C ∩ T = {a, b})
    (hne : a ≠ b) (hab : ¬ G.graph.Adj a b)
    (hconn : ∀ r ∈ C, ∀ s ∈ C,
      Within G.graph (fun z => z ∈ C) r s) :
    ∃ H : Finset (Fin G.n), H ⊆ C ∧ H ⊆ B ∧
      (∀ r ∈ H, ∀ s ∈ H, Within G.graph (fun z => z ∈ H) r s) ∧
      (∃ r ∈ H, G.graph.Adj r a) ∧ (∃ s ∈ H, G.graph.Adj s b) := by
  classical
  have ha : a ∈ C := by
    have h : a ∈ C ∩ T := by rw [hCT] <;> simp
    exact (Finset.mem_inter.mp h).1
  have hb : b ∈ C := by
    have h : b ∈ C ∩ T := by rw [hCT] <;> simp
    exact (Finset.mem_inter.mp h).1
  let R : Fin G.n → Prop := fun z => z ∈ C ∧ z ≠ a ∧ z ≠ b
  let Done : Prop := ∃ u v, R u ∧ G.graph.Adj a u ∧
    Within G.graph R u v ∧ G.graph.Adj v b
  let Active : Fin G.n → Prop := fun z =>
    ∃ u, R u ∧ G.graph.Adj a u ∧ Within G.graph R u z
  have advance (v z : Fin G.n) (e : G.graph.Adj v z) (hz : z ∈ C) :
      Done ∨ v = a ∨ Active v → Done ∨ z = a ∨ Active z := by
    intro h
    rcases h with hd | hva | hf
    · exact Or.inl hd
    · by_cases hza : z = a
      · exact Or.inr (Or.inl hza)
      · have hzb : z ≠ b := by
          intro heq
          apply hab
          simpa only [hva, heq] using e
        have hr : R z := ⟨hz, hza, hzb⟩
        exact Or.inr (Or.inr ⟨z, hr, by simpa only [hva] using e, .refl hr⟩)
    · obtain ⟨u, hu, eau, p⟩ := hf
      by_cases hza : z = a
      · exact Or.inr (Or.inl hza)
      · by_cases hzb : z = b
        · exact Or.inl ⟨u, v, hu, eau, p, by simpa only [hzb] using e⟩
        · exact Or.inr (Or.inr ⟨u, hu, eau, .step p e ⟨hz, hza, hzb⟩⟩)
  have travel {s z : Fin G.n} (w : Within G.graph (fun v => v ∈ C) s z) :
      s = a → Done ∨ z = a ∨ Active z := by
    induction w with
    | refl _ =>
        intro hs
        exact Or.inr (Or.inl hs)
    | step q e hz ih =>
        intro hs
        exact advance _ _ e hz (ih hs)
  have hd : Done := by
    rcases travel (hconn a ha b hb) rfl with hd | hba | hf
    · exact hd
    · exact (hne hba.symm).elim
    · obtain ⟨u, hu, eau, p⟩ := hf
      have hr : R b := p.finish
      exact (hr.2.2 rfl).elim
  obtain ⟨u, v, hu, eau, p, evb⟩ := hd
  let H := C.filter (fun z => Within G.graph R u z)
  have hH (z : Fin G.n) : z ∈ H ↔ Within G.graph R u z := by
    change z ∈ C.filter (fun w => Within G.graph R u w) ↔ Within G.graph R u z
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.finish.1, h⟩⟩
  have liftPath {s z : Fin G.n} (w : Within G.graph R s z) :
      Within G.graph R u s → Within G.graph (fun r => r ∈ H) s z := by
    induction w with
    | refl _ =>
        intro hs
        exact .refl ((hH _).2 hs)
    | step q e hz ih =>
        intro hs
        exact .step (ih hs) e ((hH _).2 (.step (hs.trans q) e hz))
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact ((hH z).1 hz).finish.1
  · intro z hz
    have hr : R z := ((hH z).1 hz).finish
    rcases Finset.mem_union.mp (hC hr.1) with hzB | hzT
    · exact hzB
    · have hzCT : z ∈ C ∩ T := Finset.mem_inter.mpr ⟨hr.1, hzT⟩
      rw [hCT] at hzCT
      have hends : z = a ∨ z = b := by simpa using hzCT
      exact (hends.elim hr.2.1 hr.2.2).elim
  · intro r hr s hs
    have wr := liftPath ((hH r).1 hr) (.refl hu)
    have ws := liftPath ((hH s).1 hs) (.refl hu)
    exact wr.reverse.trans ws
  · exact ⟨u, (hH u).2 (.refl hu), eau.symm⟩
  · exact ⟨v, (hH v).2 p, evb⟩

theorem degree_one_protected_seed_from_compulsory_double_link : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (E : List (Fin 7 × Fin 7)) (x y i : Fin 7), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ z, z ∈ T ↔ z ∉ A ∧ z ∉ B) → Function.Injective t → (∀ z, z ∈ T ↔ ∃ k, t k = z) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → ((x = 1 ∧ y = 6 ∧ E = [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]) ∨ (x = 6 ∧ y = 1 ∧ E = [(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)])) → i ∈ ({2,3,4} : Finset (Fin 7)) → (∀ a b, (a,b) ∈ E ↔ a < b ∧ ¬ G.graph.Adj (t a) (t b)) → let linked := fun (U : Finset (Fin G.n)) (a b c d : Fin 7) => ∃ X Y : Finset (Fin G.n), X ⊆ U ∪ T ∧ Y ⊆ U ∪ T ∧ Disjoint X Y ∧ X ∩ T = {t a,t b} ∧ Y ∩ T = {t c,t d} ∧ (∀ Z ∈ [X,Y], ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v); let q : Fin 7 × Fin 7 := if x < i then (x,i) else (i,x); let owns := fun (m : Finset (Fin 7 × Fin 7)) (f : Fin G.n → Fin 6) => (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧ (∀ a b, a < b → (f (t a) = f (t b) ↔ (a,b) ∈ m)); linked A x i y 5 → linked B x i 0 5 → (∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ f, owns {q,e} f) → ∃ f, owns {q} f ∧ Within G.graph (fun z => z ∈ A ∪ T ∧ (f z = f (t y) ∨ f z = f (t 5))) (t y) (t 5) := by
  classical
  intro G A B T t E x y i hcrit hsep hT ht henum hind hshape hi hmissing
  dsimp only
  intro hA hB hno
  obtain ⟨U, V, hU, hV, hUV, hUT, hVT, hUVconn⟩ := hA
  obtain ⟨X, Y, hX, hY, hXY, hXT, hYT, hXYconn⟩ := hB
  have hi' : i = 2 ∨ i = 3 ∨ i = 4 := by simpa using hi
  have hxi : (x < i ∧ (x,i) ∈ E) ∨ (i < x ∧ (i,x) ∈ E) := by
    rcases hshape with ⟨hx, _, hE⟩ | ⟨hx, _, hE⟩
    · rcases hi' with he | he | he <;> rw [hx, he, hE] <;> decide
    · rcases hi' with he | he | he <;> rw [hx, he, hE] <;> decide
  have h05 : ((0,5) : Fin 7 × Fin 7) ∈ E := by
    rcases hshape with ⟨_, _, hE⟩ | ⟨_, _, hE⟩ <;> rw [hE] <;> decide
  have hneX : t x ≠ t i := by
    intro he
    rcases hxi with ⟨hlt, _⟩ | ⟨hlt, _⟩
    · exact (ne_of_lt hlt) (ht he)
    · exact (ne_of_lt hlt) (ht he).symm
  have hnonX : ¬ G.graph.Adj (t x) (t i) := by
    rcases hxi with ⟨_, he⟩ | ⟨_, he⟩
    · exact ((hmissing x i).mp he).2
    · intro ha
      exact ((hmissing i x).mp he).2 ha.symm
  have hneY : t 0 ≠ t 5 := fun he => (by decide : (0 : Fin 7) ≠ 5) (ht he)
  have hnonY : ¬ G.graph.Adj (t 0) (t 5) := ((hmissing 0 5).mp h05).2
  obtain ⟨H, hHX, hHB, hHconn, hHx, hHi⟩ :=
    carrier_interiors G B T X (t x) (t i) hX hXT hneX hnonX
      (hXYconn X (by simp))
  obtain ⟨L, hLY, hLB, hLconn, hL0, hL5⟩ :=
    carrier_interiors G B T Y (t 0) (t 5) hY hYT hneY hnonY
      (hXYconn Y (by simp))
  have hHL : Disjoint H L := by
    refine Finset.disjoint_left.mpr ?_
    intro z hzH hzL
    exact Finset.disjoint_left.mp hXY (hHX hzH) (hLY hzL)
  have hHLconn : ∀ Z ∈ [H,L], ∀ u ∈ Z, ∀ v ∈ Z,
      Within G.graph (fun z => z ∈ Z) u v := by
    intro Z hZ
    have he : Z = H ∨ Z = L := by simpa using hZ
    rcases he with he | he
    · subst Z
      exact hHconn
    · subst Z
      exact hLconn
  let P : Fin 7 → Finset (Fin G.n) := fun k => {t k}
  have hP (k : Fin 7) : t k ∈ P k ∧ P k ⊆ insert (t k) B := by
    refine ⟨by simp [P], ?_⟩
    intro z hz
    have he : z = t k := by simpa [P] using hz
    simp [he]
  have hPdisj (j k : Fin 7) (hjk : j ≠ k) : Disjoint (P j) (P k) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hzj hzk
    have hj : z = t j := by simpa [P] using hzj
    have hk : z = t k := by simpa [P] using hzk
    exact hjk (ht (hj.symm.trans hk))
  have hPconn (k : Fin 7) (u) (hu : u ∈ P k) (v) (hv : v ∈ P k) :
      Within G.graph (fun z => z ∈ P k) u v := by
    have heu : u = t k := by simpa [P] using hu
    have hev : v = t k := by simpa [P] using hv
    rw [heu.trans hev.symm]
    exact .refl hv
  have hPaway (D : Finset (Fin G.n)) (hD : D ⊆ B) (k : Fin 7) :
      Disjoint (P k) D := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hzD
    have he : z = t k := by simpa [P] using hz
    have hkT : t k ∈ T := (henum (t k)).mpr ⟨k, rfl⟩
    have hzB : z ∈ B := hD hzD
    rw [he] at hzB
    exact ((hT (t k)).mp hkT).2 hzB
  have htch (D : Finset (Fin G.n)) (k : Fin 7)
      (h : ∃ u ∈ D, G.graph.Adj u (t k)) :
      ∃ u ∈ D, ∃ v ∈ P k, G.graph.Adj u v := by
    obtain ⟨u, hu, e⟩ := h
    exact ⟨u, hu, t k, (hP k).1, e⟩
  exact PaperFour.DegreeOneCompletionSeedWithExceptionalPath.degree_one_completion_seed_with_exceptional_path
    G A B T H L U V t P E x y i hcrit hsep hT ht henum hind hshape hi hmissing
    hU hV hUV hUT hVT hUVconn hP hPdisj hPconn hHB hLB hHL
    (fun k => ⟨hPaway H hHB k, hPaway L hLB k⟩) hHLconn
    (htch H x hHx) (htch H i hHi) (htch L 0 hL0) (htch L 5 hL5) hno

end PaperFour.DegreeOneProtectedSeedFromCompulsoryDoubleLink

#print axioms PaperFour.DegreeOneProtectedSeedFromCompulsoryDoubleLink.degree_one_protected_seed_from_compulsory_double_link
