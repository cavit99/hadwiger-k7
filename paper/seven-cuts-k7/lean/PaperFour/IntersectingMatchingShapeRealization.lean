import PaperFour.IntersectingMatchingShapes

namespace PaperFour.IntersectingMatchingShapeRealization
open C21 C21.Graph Finset
open scoped Classical
theorem intersecting_matching_shape_realization : ∀ (G : Graph) (T X Y : Finset (Fin G.n)) (r : Fin G.n), let stable := fun I : Finset (Fin G.n) => G.graph.IsIndepSet (↑I : Set (Fin G.n)); let Q := (T.powersetCard 3).filter stable; T.card = 7 → r ∈ T → X.card = 3 → Y.card = 3 → Disjoint X Y → X ∪ Y = T.erase r → (∀ Z ∈ [X,Y], ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → G.graph.Adj a b) → 3 ≤ Q.card → (∀ U ∈ Q, r ∈ U) → (∀ U ∈ Q, ∃ V ∈ Q, V ≠ U ∧ (U ∩ V).card = 2) → (∀ U ∈ Q, ∃ P W : Finset (Fin G.n), P.card = 2 ∧ W.card = 2 ∧ Disjoint P W ∧ P ∪ W = T \ U ∧ stable P ∧ stable W) → (∀ a b c d : Fin G.n, [a,b,c,d].Nodup → ({a,b,c,d} : Finset (Fin G.n)) ⊆ T.erase r → (∀ x ∈ ({a,b,c,d} : Finset (Fin G.n)), ¬ G.graph.Adj r x) → ¬ (¬ G.graph.Adj a b ∧ ¬ G.graph.Adj b c ∧ ¬ G.graph.Adj c d ∧ ¬ G.graph.Adj d a)) → ∃ (e : Fin 6 → Fin G.n) (F : SimpleGraph (Fin 6)) (L R : Finset (Fin 6)), Function.Injective e ∧ univ.image e = T.erase r ∧ L.image e = X ∧ R.image e = Y ∧ L.card = 3 ∧ R.card = 3 ∧ Disjoint L R ∧ L ∪ R = univ ∧ (∀ a b, F.Adj a b ↔ a ≠ b ∧ ¬ G.graph.Adj (e a) (e b)) ∧ (∀ a b, F.Adj a b → (a ∈ L ∧ b ∈ R) ∨ (a ∈ R ∧ b ∈ L)) ∧ (let S := (univ : Finset (Fin 6)).filter (fun a => ¬ G.graph.Adj r (e a)); ∃ p : Equiv.Perm (Fin 6), ∃ M ∈ ([[(0,1),(0,2),(0,3)],[(0,1),(1,2),(2,3)],[(0,1),(1,2),(2,3),(3,4)],[(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]] : List (List (Fin 6 × Fin 6))), ∀ a b, (p a ∈ S ∧ p b ∈ S ∧ F.Adj (p a) (p b)) ↔ (a,b) ∈ M ∨ (b,a) ∈ M) := by
  intro G T X Y r stable Q hT hr hX hY hXY hcover hcl hthree hrQ hshare hsplit hnoSquare
  have hsize : (T.erase r).card = 6 := by
    rw [Finset.card_erase_of_mem hr, hT]
  let g : Fin 6 ≃ ↥(T.erase r) :=
    (Fintype.equivFinOfCardEq
      (show Fintype.card ↥(T.erase r) = 6 by simpa only [Fintype.card_coe] using hsize)).symm
  let e : Fin 6 → Fin G.n := fun a => (g a).val
  have he : Function.Injective e := fun _ _ h => g.injective (Subtype.ext h)
  have hem (a : Fin 6) : e a ∈ T.erase r := (g a).property
  have her (a : Fin 6) : e a ≠ r := (Finset.mem_erase.mp (hem a)).1
  have het (a : Fin 6) : e a ∈ T := (Finset.mem_erase.mp (hem a)).2
  have hpre {v : Fin G.n} (hv : v ∈ T.erase r) : ∃ a, e a = v :=
    ⟨g.symm ⟨v,hv⟩, congrArg Subtype.val (g.apply_symm_apply ⟨v,hv⟩)⟩
  have heimage : univ.image e = T.erase r := by
    ext v
    constructor
    · intro hv
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hv
      rw [← ha]
      exact hem a
    · intro hv
      obtain ⟨a, ha⟩ := hpre hv
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
  let L := (univ : Finset (Fin 6)).filter (fun a => e a ∈ X)
  let R := (univ : Finset (Fin 6)).filter (fun a => e a ∈ Y)
  have hL (a : Fin 6) : a ∈ L ↔ e a ∈ X := by simp [L]
  have hR (a : Fin 6) : a ∈ R ↔ e a ∈ Y := by simp [R]
  have himage (Z : Finset (Fin G.n)) (hZ : Z ⊆ T.erase r) :
      ((univ : Finset (Fin 6)).filter (fun a => e a ∈ Z)).image e = Z := by
    ext v
    constructor
    · intro hv
      obtain ⟨a, ha, hav⟩ := Finset.mem_image.mp hv
      rw [← hav]
      exact (Finset.mem_filter.mp ha).2
    · intro hv
      obtain ⟨a, ha⟩ := hpre (hZ hv)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ha.symm ▸ hv⟩, ha⟩
  have hLX : L.image e = X := himage X (by
    intro v hv
    rw [← hcover]
    exact Finset.mem_union.mpr (Or.inl hv))
  have hRY : R.image e = Y := himage Y (by
    intro v hv
    rw [← hcover]
    exact Finset.mem_union.mpr (Or.inr hv))
  have hLc : L.card = 3 := by
    rw [← hX, ← hLX, Finset.card_image_of_injective L he]
  have hRc : R.card = 3 := by
    rw [← hY, ← hRY, Finset.card_image_of_injective R he]
  have hdLR : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact Finset.disjoint_left.mp hXY ((hL a).mp ha) ((hR a).mp hb)
  have hshore (a : Fin 6) : a ∈ L ∨ a ∈ R := by
    have ha := hem a
    rw [← hcover] at ha
    exact (Finset.mem_union.mp ha).elim
      (fun h => Or.inl ((hL a).mpr h)) (fun h => Or.inr ((hR a).mpr h))
  have hLR : L ∪ R = univ := by
    ext a
    exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_union.mpr (hshore a)⟩
  let F : SimpleGraph (Fin 6) :=
    { Adj := fun a b => a ≠ b ∧ ¬ G.graph.Adj (e a) (e b)
      symm := by
        constructor
        intro a b h
        exact ⟨Ne.symm h.1, fun h' => h.2 h'.symm⟩
      loopless := by
        constructor
        intro a h
        exact h.1 rfl }
  have hF (a b : Fin 6) : F.Adj a b ↔ a ≠ b ∧ ¬ G.graph.Adj (e a) (e b) :=
    Iff.rfl
  have hbip (a b : Fin 6) (h : F.Adj a b) :
      (a ∈ L ∧ b ∈ R) ∨ (a ∈ R ∧ b ∈ L) := by
    obtain ⟨hab, hn⟩ := (hF a b).mp h
    have heab : e a ≠ e b := fun h' => hab (he h')
    rcases hshore a with ha | ha <;> rcases hshore b with hb | hb
    · exact (hn (hcl X (by simp) _ ((hL a).mp ha) _ ((hL b).mp hb) heab)).elim
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr ⟨ha,hb⟩
    · exact (hn (hcl Y (by simp) _ ((hR a).mp ha) _ ((hR b).mp hb) heab)).elim
  let S := (univ : Finset (Fin 6)).filter (fun a => ¬ G.graph.Adj r (e a))
  let D := fun a b => a ∈ S ∧ b ∈ S ∧ F.Adj a b
  let U := fun a b => ({r,e a,e b} : Finset (Fin G.n))
  have hS (a : Fin 6) : a ∈ S ↔ ¬ G.graph.Adj r (e a) := by simp [S]
  have hQ (V : Finset (Fin G.n)) :
      V ∈ Q ↔ (V ⊆ T ∧ V.card = 3) ∧ stable V := by
    change V ∈ (T.powersetCard 3).filter stable ↔ _
    rw [Finset.mem_filter, Finset.mem_powersetCard]
  have hInd {V : Finset (Fin G.n)} (h : stable V) {x y : Fin G.n}
      (hx : x ∈ V) (hy : y ∈ V) (hne : x ≠ y) : ¬ G.graph.Adj x y := by
    change (↑V : Set (Fin G.n)).Pairwise (fun u v => ¬ G.graph.Adj u v) at h
    exact h (show x ∈ (↑V : Set (Fin G.n)) from hx)
      (show y ∈ (↑V : Set (Fin G.n)) from hy) hne
  have hactive {V : Finset (Fin G.n)} (hV : V ∈ Q) {a b : Fin 6}
      (ha : e a ∈ V) (hb : e b ∈ V) (hab : a ≠ b) : D a b := by
    have hi := ((hQ V).mp hV).2
    exact ⟨(hS a).mpr (hInd hi (hrQ V hV) ha (Ne.symm (her a))),
      (hS b).mpr (hInd hi (hrQ V hV) hb (Ne.symm (her b))),
      (hF a b).mpr ⟨hab, hInd hi ha hb (fun h => hab (he h))⟩⟩
  have htriple {a b : Fin 6} (h : D a b) : U a b ∈ Q := by
    obtain ⟨ha, hb, hf⟩ := h
    obtain ⟨hab, hnab⟩ := (hF a b).mp hf
    have hna := (hS a).mp ha
    have hnb := (hS b).mp hb
    have hnar : ¬ G.graph.Adj (e a) r := fun h' => hna h'.symm
    have hnbr : ¬ G.graph.Adj (e b) r := fun h' => hnb h'.symm
    have hnba : ¬ G.graph.Adj (e b) (e a) := fun h' => hnab h'.symm
    have h0 : r ∉ ({e a,e b} : Finset (Fin G.n)) := by
      simp [Ne.symm (her a), Ne.symm (her b)]
    have h1 : e a ∉ ({e b} : Finset (Fin G.n)) := by
      simpa only [Finset.mem_singleton] using (show e a ≠ e b from fun h' => hab (he h'))
    refine (hQ (U a b)).mpr ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxr | hxa | hxb
      · exact hxr.symm ▸ hr
      · exact hxa.symm ▸ het a
      · exact hxb.symm ▸ het b
    · simp only [U, Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
        Finset.card_singleton]
    · change (↑(U a b) : Set (Fin G.n)).Pairwise (fun x y => ¬ G.graph.Adj x y)
      intro x hx y hy hxy
      change x ∈ U a b at hx
      change y ∈ U a b at hy
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hxr | hxa | hxb <;> rcases hy with hyr | hya | hyb <;>
        subst x <;> subst y
      all_goals
        first
        | exact (hxy rfl).elim
        | assumption
  let E := (univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2 ∧ D p.1 p.2)
  have hcount : 3 ≤ E.card := by
    have hsub : Q ⊆ E.image (fun p => U p.1 p.2) := by
      intro V hV
      have hrV := hrQ V hV
      have hv := ((hQ V).mp hV).1
      have hv2 : (V.erase r).card = 2 := by rw [Finset.card_erase_of_mem hrV, hv.2]
      obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hv2
      have hx : x ∈ V.erase r := by rw [hpair] <;> simp
      have hy : y ∈ V.erase r := by rw [hpair] <;> simp
      obtain ⟨a, ha⟩ := hpre (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hx).1, hv.1 (Finset.mem_erase.mp hx).2⟩)
      obtain ⟨b, hb⟩ := hpre (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hy).1, hv.1 (Finset.mem_erase.mp hy).2⟩)
      have hab : a ≠ b := fun h => hxy (ha.symm.trans ((congrArg e h).trans hb))
      have huv : U a b = V := by
        change insert r (insert (e a) {e b}) = V
        rw [ha, hb, ← hpair, Finset.insert_erase hrV]
      have hd : D a b := hactive hV (ha.symm ▸ (Finset.mem_erase.mp hx).2)
        (hb.symm ▸ (Finset.mem_erase.mp hy).2) hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact Finset.mem_image.mpr
          ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hd⟩, huv⟩
      · have hswap : U b a = U a b := by
          ext v
          simp only [U, Finset.mem_insert, Finset.mem_singleton]
          tauto
        exact Finset.mem_image.mpr ⟨(b,a), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hgt, hd.2.1, hd.1, hd.2.2.symm⟩, hswap.trans huv⟩
    exact hthree.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have hmeet (a b : Fin 6) (hab : D a b) :
      ∃ c, c ≠ a ∧ c ≠ b ∧ (D a c ∨ D b c) := by
    obtain ⟨V, hV, _, hcap⟩ := hshare (U a b) (htriple hab)
    have hv := ((hQ V).mp hV).1
    have hrU : r ∈ U a b := by simp [U]
    have hrI : r ∈ U a b ∩ V := Finset.mem_inter.mpr ⟨hrU, hrQ V hV⟩
    have hpos : 0 < ((U a b ∩ V).erase r).card := by
      rw [Finset.card_erase_of_mem hrI, hcap] <;> decide
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    obtain ⟨hxr, hxI⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxU, hxV⟩ := Finset.mem_inter.mp hxI
    have hzex : ∃ z ∈ V, z ∉ U a b := by
      by_contra h
      have hi : U a b ∩ V = V := by
        ext z
        simp only [Finset.mem_inter]
        refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
        by_contra hn
        exact h ⟨z, hz, hn⟩
      rw [hi, hv.2] at hcap
      exact (by decide : (3 : ℕ) ≠ 2) hcap
    obtain ⟨z, hzV, hzU⟩ := hzex
    have hzr : z ≠ r := fun h => hzU (h.symm ▸ hrU)
    obtain ⟨c, hc⟩ := hpre (Finset.mem_erase.mpr ⟨hzr, hv.1 hzV⟩)
    have hca : c ≠ a := by
      intro h
      apply hzU
      rw [← hc, h]
      simp [U]
    have hcb : c ≠ b := by
      intro h
      apply hzU
      rw [← hc, h]
      simp [U]
    have hcV : e c ∈ V := hc.symm ▸ hzV
    have hx' : x = e a ∨ x = e b := by simpa [U, hxr] using hxU
    refine ⟨c, hca, hcb, ?_⟩
    rcases hx' with hxa | hxb
    · exact Or.inl (hactive hV (hxa ▸ hxV) hcV (Ne.symm hca))
    · exact Or.inr (hactive hV (hxb ▸ hxV) hcV (Ne.symm hcb))
  have hextend (a b : Fin 6) (hab : D a b) :
      ∃ c d i j, [a,b,c,d,i,j].Nodup ∧ F.Adj c d ∧ F.Adj i j := by
    obtain ⟨P, W, hp, hw, hpw, hrem, hisP, hisW⟩ := hsplit (U a b) (htriple hab)
    have hout {v : Fin G.n} (hv : v ∈ P ∨ v ∈ W) : v ∈ T ∧ v ∉ U a b := by
      apply Finset.mem_sdiff.mp
      rw [← hrem]
      exact Finset.mem_union.mpr hv
    have hpre' {v : Fin G.n} (hv : v ∈ P ∨ v ∈ W) : ∃ i, e i = v := by
      refine hpre (Finset.mem_erase.mpr ⟨?_, (hout hv).1⟩)
      intro h
      apply (hout hv).2
      rw [h]
      simp [U]
    obtain ⟨x, y, hxy, hp'⟩ := Finset.card_eq_two.mp hp
    obtain ⟨z, w, hzw, hw'⟩ := Finset.card_eq_two.mp hw
    have hx : x ∈ P := by rw [hp'] <;> simp
    have hy : y ∈ P := by rw [hp'] <;> simp
    have hz : z ∈ W := by rw [hw'] <;> simp
    have hwmem : w ∈ W := by rw [hw'] <;> simp
    obtain ⟨c, hc⟩ := hpre' (Or.inl hx)
    obtain ⟨d, hd⟩ := hpre' (Or.inl hy)
    obtain ⟨i, hi⟩ := hpre' (Or.inr hz)
    obtain ⟨j, hj⟩ := hpre' (Or.inr hwmem)
    have hcP : e c ∈ P := hc.symm ▸ hx
    have hdP : e d ∈ P := hd.symm ▸ hy
    have hiW : e i ∈ W := hi.symm ▸ hz
    have hjW : e j ∈ W := hj.symm ▸ hwmem
    have hcd' : e c ≠ e d := fun h => hxy (hc.symm.trans (h.trans hd))
    have hij' : e i ≠ e j := fun h => hzw (hi.symm.trans (h.trans hj))
    have hcd : c ≠ d := fun h => hcd' (congrArg e h)
    have hij : i ≠ j := fun h => hij' (congrArg e h)
    have hne {k : Fin 6} (hk : e k ∈ P ∨ e k ∈ W) : a ≠ k ∧ b ≠ k := by
      constructor <;> intro h <;> apply (hout hk).2 <;> rw [← h] <;> simp [U]
    have hcross {k l : Fin 6} (hk : e k ∈ P) (hl : e l ∈ W) : k ≠ l := by
      intro h
      exact Finset.disjoint_left.mp hpw hk (h.symm ▸ hl)
    obtain ⟨hac, hbc⟩ := hne (Or.inl hcP)
    obtain ⟨had, hbd⟩ := hne (Or.inl hdP)
    obtain ⟨hai, hbi⟩ := hne (Or.inr hiW)
    obtain ⟨haj, hbj⟩ := hne (Or.inr hjW)
    have hab' := ((hF a b).mp hab.2.2).1
    refine ⟨c,d,i,j, ?_, (hF c d).mpr ⟨hcd, hInd hisP hcP hdP hcd'⟩,
      (hF i j).mpr ⟨hij, hInd hisW hiW hjW hij'⟩⟩
    simp [List.nodup_cons, List.mem_cons, hab', hac, had, hai, haj, hbc, hbd, hbi, hbj,
      hcd, hij, hcross hcP hiW, hcross hcP hjW, hcross hdP hiW, hcross hdP hjW]
  have hsquare (a b c d : Fin 6) (hn : [a,b,c,d].Nodup)
      (hab : D a b) (hbc : D b c) (hcd : D c d) : ¬ D d a := by
    intro hda
    have hn' : [e a,e b,e c,e d].Nodup := by
      change (List.map e [a,b,c,d]).Nodup
      first
      | exact List.Nodup.map he hn
      | exact hn.map he
      | simpa only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, he.eq_iff] using hn
    have hm {v : Fin G.n} (hv : v ∈ ({e a,e b,e c,e d} : Finset (Fin G.n))) :
        v = e a ∨ v = e b ∨ v = e c ∨ v = e d := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hv
    apply hnoSquare (e a) (e b) (e c) (e d) hn'
    · intro v hv
      rcases hm hv with h | h | h | h
      · exact h.symm ▸ hem a
      · exact h.symm ▸ hem b
      · exact h.symm ▸ hem c
      · exact h.symm ▸ hem d
    · intro v hv
      rcases hm hv with h | h | h | h
      · exact h.symm ▸ (hS a).mp hab.1
      · exact h.symm ▸ (hS b).mp hbc.1
      · exact h.symm ▸ (hS c).mp hcd.1
      · exact h.symm ▸ (hS d).mp hda.1
    · exact ⟨((hF a b).mp hab.2.2).2, ((hF b c).mp hbc.2.2).2,
        ((hF c d).mp hcd.2.2).2, ((hF d a).mp hda.2.2).2⟩
  refine ⟨e,F,L,R,he,heimage,hLX,hRY,hLc,hRc,hdLR,hLR,hF,hbip,?_⟩
  refine PaperFour.IntersectingMatchingShapes.intersecting_matching_shapes
    F L R S hLc hRc hdLR hLR hbip ?_ hmeet hextend hsquare
  refine hcount.trans (Finset.card_le_card ?_)
  intro p hp
  simpa only [E, D, Finset.mem_filter, Finset.mem_univ, true_and] using hp

end PaperFour.IntersectingMatchingShapeRealization

#print axioms PaperFour.IntersectingMatchingShapeRealization.intersecting_matching_shape_realization
