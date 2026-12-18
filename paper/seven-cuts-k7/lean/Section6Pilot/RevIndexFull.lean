import Section6Pilot.RevIndex

/-! Full indexed bridge for `RevBridge.rev_enhanced`, exposing both the
complete ordinary hand (including `ord_det_1` and `ord_dbl`) and the complete
stable-end `EndOptions` (c1, c2, c3b). -/
namespace Section6Pilot.RevIndex
open C21 C21.Graph Finset Family IndexBasic RevBridge
open scoped Classical
variable {G : Graph} {A B T : Finset (Fin G.n)} {e : V ≃ ↥T}

def single (e : V ≃ ↥T) (A : Finset (Fin G.n)) (Y : Finset V) :=
  Own G e A {side e Y}

def triple (e : V ≃ ↥T) (A : Finset (Fin G.n)) (X P Z : Finset V) :=
  Own G e A {side e X, side e P, side e Z}

def matchesSingle (w : Word) (Y : Finset V) : Prop :=
  ∀ i j : V, i ≠ j → (IndexBasic.read w i = IndexBasic.read w j ↔ i ∈ Y ∧ j ∈ Y)

def matchesTriple (w : Word) (X P Z : Finset V) : Prop :=
  ∀ i j : V, i ≠ j → (IndexBasic.read w i = IndexBasic.read w j ↔
    (i ∈ X ∧ j ∈ X) ∨ (i ∈ P ∧ j ∈ P) ∨ (i ∈ Z ∧ j ∈ Z))

private theorem eq_blocks' {f g : V → C}
    (eq : ∀ i j, f i = f j ↔ g i = g j) : blocks f = blocks g := by
  have sub : ∀ a b : V → C, (∀ i j, a i = a j ↔ b i = b j) →
      blocks a ⊆ blocks b := by
    intro a b h s hs
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hs
    obtain ⟨j, _, rfl⟩ := mem_image.mp hc
    refine mem_image.mpr ⟨_, mem_image_of_mem b (mem_univ j), ?_⟩
    ext i
    simp [h]
  exact Subset.antisymm (sub _ _ eq) (sub _ _ fun i j => (eq i j).symm)

theorem lookupSingle {ws : List Word} {i : Nat} (hi : i < (decode ws).length)
    (w : Word) (hw : ws[i]? = some w) (Y : Finset V) (ok : matchesSingle w Y) :
    (decode ws)[i] ∈ family G e A ↔ single e A Y := by
  have h : (decode ws)[i] = blocks (IndexBasic.read w) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi]
    simp [decode, hw]
  rw [h, single, own_iff]
  have rel (i j : V) (ne : i ≠ j) :
      IndexBasic.read w i = IndexBasic.read w j ↔
      ∃ J ∈ ({side e Y} : Finset _), pt e i ∈ J ∧ pt e j ∈ J := by
    simp [ok i j ne, mem_side]
  constructor
  · rintro ⟨f, hf, he⟩
    refine ⟨f, hf, ?_⟩
    intro x hx y hy ne
    obtain ⟨i, hi'⟩ := e.surjective ⟨x, hx⟩
    obtain ⟨j, hj'⟩ := e.surjective ⟨y, hy⟩
    have xi : pt e i = x := congrArg Subtype.val hi'
    have yj : pt e j = y := congrArg Subtype.val hj'
    rw [← xi, ← yj] at ne ⊢
    have eq := same_block (fun k => f (e k)) i j
    rw [he, same_block] at eq
    exact eq.symm.trans (rel i j (fun a => ne (congrArg _ a)))
  · rintro ⟨f, hf, he⟩
    refine ⟨f, hf, eq_blocks' ?_⟩
    intro i j
    by_cases ne : i = j
    · simp [ne]
    exact (he _ (e i).property _ (e j).property ((inj e).ne ne)).trans (rel i j ne).symm

theorem lookupTriple {ws : List Word} {i : Nat} (hi : i < (decode ws).length)
    (w : Word) (hw : ws[i]? = some w) (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    (decode ws)[i] ∈ family G e A ↔ triple e A X P Z := by
  have h : (decode ws)[i] = blocks (IndexBasic.read w) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi]
    simp [decode, hw]
  rw [h, triple, own_iff]
  have rel (i j : V) (ne : i ≠ j) :
      IndexBasic.read w i = IndexBasic.read w j ↔
      ∃ J ∈ ({side e X, side e P, side e Z} : Finset _), pt e i ∈ J ∧ pt e j ∈ J := by
    simp [ok i j ne, mem_side]
  constructor
  · rintro ⟨f, hf, he⟩
    refine ⟨f, hf, ?_⟩
    intro x hx y hy ne
    obtain ⟨i, hi'⟩ := e.surjective ⟨x, hx⟩
    obtain ⟨j, hj'⟩ := e.surjective ⟨y, hy⟩
    have xi : pt e i = x := congrArg Subtype.val hi'
    have yj : pt e j = y := congrArg Subtype.val hj'
    rw [← xi, ← yj] at ne ⊢
    have eq := same_block (fun k => f (e k)) i j
    rw [he, same_block] at eq
    exact eq.symm.trans (rel i j (fun a => ne (congrArg _ a)))
  · rintro ⟨f, hf, he⟩
    refine ⟨f, hf, eq_blocks' ?_⟩
    intro i j
    by_cases ne : i = j
    · simp [ne]
    exact (he _ (e i).property _ (e j).property ((inj e).ne ne)).trans (rel i j ne).symm

def ordFull (e : V ≃ ↥T) (A : Finset (Fin G.n)) (X Y : Finset V) (z t : V) : Prop :=
  both e A X (Y.erase t) ∧
  (∀ d ∈ X, both e A (X.erase d) (Y.erase t) ∧ both e A (X.erase d) Y) ∧
  (triple e A X (Y.erase t) {z, t} → single e A Y)

def endC1 (e : V ≃ ↥T) (B : Finset (Fin G.n)) (X Y : Finset V) (z t : V) : Prop :=
  both e B X (insert z (Y.erase t))

def endC2 (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (X Y : Finset V) (z t d : V) : Prop :=
  both e A (X.erase d) (Y.erase t) ∧
  both e A (X.erase d) Y ∧
  ∃ q ∈ family G e B, insert z (Y.erase t) ∈ q ∧ (∃ s ∈ q, X.erase d ⊆ s) ∧
    ∀ s ∈ q, ¬ ((s ∩ insert z (Y.erase t)).Nonempty ∧ (s ∩ {t}).Nonempty)

def endC3b (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (X Y : Finset V) (z t : V) : Prop :=
  (∀ d ∈ X, both e A (X.erase d) (Y.erase t) ∧ both e A (X.erase d) Y) ∧
  single e A (Y.erase t) ∧
  single e A Y ∧
  ∃ q ∈ family G e B, insert z (Y.erase t) ∈ q ∧
    ∀ s ∈ q, ¬ ((s ∩ insert z (Y.erase t)).Nonempty ∧ (s ∩ {t}).Nonempty)

def endFull (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (X Y : Finset V) (z t : V) : Prop :=
  both e A X (Y.erase t) ∧
  (endC1 e B X Y z t ∨ (∃ d ∈ X, endC2 e A B X Y z t d) ∨ endC3b e A B X Y z t)

theorem splitFull {m : Nat} (agree : Realizes G e m)
    (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (X Y : Finset V) (z : V)
    (cover : X ∪ Y ∪ {z} = univ) (cx : X.card = 3) (cy : Y.card = 3)
    (dis : Disjoint X Y) (hz : z ∉ X ∪ Y)
    (start : both e A X Y) :
    (∀ t ∈ Y, both e A X (Y.erase t)) ∨
    ∃ t ∈ Y,
      (Census.bit m z t = true ∧
        (∀ u ∈ Y.erase t, Census.bit m z u ≠ true) ∧ endFull e A B X Y z t) ∨
      (Census.bit m z t ≠ true ∧ ordFull e A X Y z t) := by
  have part : T = side e X ∪ side e Y ∪ {pt e z} := by
    unfold side
    rw [← image_union, ← image_singleton (f := pt e), ← image_union, cover]
    ext x
    constructor
    · intro hx
      obtain ⟨i, h⟩ := e.surjective ⟨x, hx⟩
      exact mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val h⟩
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact (e i).property
  have dj : Disjoint (side e X) (side e Y) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact disjoint_left.mp dis hi (mem_side.mp hy)
  have nz : pt e z ∉ side e X ∪ side e Y := by simpa [mem_side] using hz
  rcases rev_enhanced crit conn sep cut ha hb part
      ((card_image_of_injective _ (inj e)).trans cx)
      ((card_image_of_injective _ (inj e)).trans cy) dj nz alpha start with all | ⟨x, hx, hand⟩
  · left
    intro t ht
    unfold both
    rw [← erase_side]
    exact all _ (mem_side.mpr ht)
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
  obtain ⟨st, branch⟩ := hand
  have st' : both e A X (Y.erase t) := by unfold both; rw [← erase_side]; exact st
  rcases branch with ⟨stable, edge, opts⟩ | ⟨_, nonadj, detach, dbl⟩
  · refine .inr ⟨t, ht, .inl ⟨(agree z t).mpr edge, ?_, st', ?_⟩⟩
    · intro u hu adj
      have hu' : pt e u ∈ (side e Y).erase (pt e t) := by
        rw [erase_side]; exact mem_side.mpr hu
      have a := (agree z u).mp adj
      exact stable (mem_insert_self _ _) (mem_insert_of_mem hu') a.ne a
    · obtain ⟨b, hb_own, hW, hzt, alt⟩ := opts
      obtain ⟨g, hg, heq⟩ := (Trade.own_iff e b).mp hb_own
      let q := blocks (fun i => b (pt e i))
      have hq : q ∈ family G e B :=
        ⟨g, hg, congrArg blocks (funext fun i => heq _ (e i).property)⟩
      let W' := insert z (Y.erase t)
      have hW_side : side e W' = insert (pt e z) ((side e Y).erase (pt e t)) := by
        rw [erase_side]; simp [W', side, image_insert]
      have hW_iff (i : V) : b (pt e i) = b (pt e z) ↔ i ∈ W' := by
        rw [hW (pt e i) (e i).property, ← hW_side, mem_side]
      have hW_mem : W' ∈ q := by
        refine mem_image.mpr ⟨b (pt e z), mem_image_of_mem _ (mem_univ z), ?_⟩
        ext i
        simp [hW_iff]
      have hsep : ∀ s ∈ q, ¬ ((s ∩ W').Nonempty ∧ (s ∩ {t}).Nonempty) := by
        intro s hs ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        obtain ⟨c, _, rfl⟩ := mem_image.mp hs
        have huc : b (pt e u) = c := (mem_filter.mp (mem_inter.mp hu).1).2
        have hvc : b (pt e v) = c := (mem_filter.mp (mem_inter.mp hv).1).2
        have huv : v = t := mem_singleton.mp (mem_inter.mp hv).2
        have huz : b (pt e u) = b (pt e z) := (hW_iff u).mpr (mem_inter.mp hu).2
        exact hzt (huz.symm.trans (huc.trans (hvc.symm.trans (congrArg (fun k => b (pt e k)) huv))))
      have detLift (d : V) (hdet : Detach G e A (side e X) (side e Y) (pt e t) (pt e d)) :
          both e A (X.erase d) (Y.erase t) ∧ both e A (X.erase d) Y := by
        refine ⟨?_, ?_⟩
        · unfold both; rw [← erase_side, ← erase_side]; exact hdet.1
        · unfold both; rw [← erase_side]; exact hdet.2
      rcases alt with ⟨hm, hnt⟩ | ⟨d', hd', hdet, hpair⟩ | ⟨hall, hr1, hr2⟩
      · left
        refine ⟨b, hb_own, ?_⟩
        intro a ha' c hc' ne
        obtain ⟨i, hi'⟩ := e.surjective ⟨a, ha'⟩
        obtain ⟨j, hj'⟩ := e.surjective ⟨c, hc'⟩
        have ai : pt e i = a := congrArg Subtype.val hi'
        have cj : pt e j = c := congrArg Subtype.val hj'
        subst ai; subst cj
        have hgoal : (∃ J ∈ ({side e X, side e W'} : Finset _), pt e i ∈ J ∧ pt e j ∈ J) ↔
            (i ∈ X ∧ j ∈ X) ∨ (i ∈ W' ∧ j ∈ W') := by
          simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, mem_side]
        rw [hgoal]
        have cases (k : V) : k ∈ X ∨ k ∈ W' ∨ k = t := by
          have hk : k ∈ X ∪ Y ∪ {z} := cover.symm ▸ mem_univ k
          simp only [mem_union, mem_singleton] at hk
          rcases hk with (hx | hy) | rfl
          · exact .inl hx
          · by_cases hkt : k = t
            · exact .inr (.inr hkt)
            · exact .inr (.inl (mem_insert_of_mem (mem_erase.mpr ⟨hkt, hy⟩)))
          · exact .inr (.inl (mem_insert_self _ _))
        have disXW (k : V) : k ∈ X → k ∉ W' := by
          intro hk hkw
          rcases mem_insert.mp hkw with rfl | hky
          · exact hz (mem_union_left _ hk)
          · exact disjoint_left.mp dis hk (mem_erase.mp hky).2
        have ntX : t ∉ X := fun h => disjoint_left.mp dis h ht
        have ntW : t ∉ W' := by
          intro h
          rcases mem_insert.mp h with htz | hty
          · exact hz (mem_union_right _ (htz ▸ ht))
          · exact (mem_erase.mp hty).1 rfl
        constructor
        · intro beq
          rcases cases i with hiX | hiW | rfl <;> rcases cases j with hjX | hjW | rfl
          · exact .inl ⟨hiX, hjX⟩
          · exact ((disXW i hiX) ((hW_iff i).mp (beq.trans ((hW_iff j).mpr hjW)))).elim
          · exact (hnt _ (mem_side.mpr hiX) beq).elim
          · exact ((disXW j hjX) ((hW_iff j).mp (beq.symm.trans ((hW_iff i).mpr hiW)))).elim
          · exact .inr ⟨hiW, hjW⟩
          · exact (hzt (((hW_iff i).mpr hiW).symm.trans beq)).elim
          · exact (hnt _ (mem_side.mpr hjX) beq.symm).elim
          · exact (hzt (((hW_iff j).mpr hjW).symm.trans beq.symm)).elim
          · exact (ne rfl).elim
        · rintro (⟨hiX, hjX⟩ | ⟨hiW, hjW⟩)
          · exact hm _ (mem_side.mpr hiX) _ (mem_side.mpr hjX)
          · exact ((hW_iff i).mpr hiW).trans ((hW_iff j).mpr hjW).symm
      · right; left
        obtain ⟨d, hd, rfl⟩ := mem_image.mp hd'
        have hdet' := detLift d hdet
        have hne : (X.erase d).Nonempty := card_pos.mp (by rw [card_erase_of_mem hd, cx]; decide)
        obtain ⟨u0, hu0⟩ := hne
        refine ⟨d, hd, hdet'.1, hdet'.2, q, hq, hW_mem, ⟨_, mem_image.mpr
          ⟨b (pt e u0), mem_image_of_mem _ (mem_univ u0), rfl⟩, ?_⟩, hsep⟩
        intro u hu
        refine mem_filter.mpr ⟨mem_univ _, hpair (pt e u) (by rw [erase_side]; exact mem_side.mpr hu)
          (pt e u0) (by rw [erase_side]; exact mem_side.mpr hu0)⟩
      · right; right
        refine ⟨fun d hd => detLift d (hall _ (mem_side.mpr hd)), ?_, hr2, q, hq, hW_mem, hsep⟩
        unfold single
        rw [← erase_side]
        exact hr1
  · refine .inr ⟨t, ht, .inr ⟨fun h => nonadj ((agree _ _).mp h), st', ?_, ?_⟩⟩
    · intro d hd
      have hdet := detach _ (mem_side.mpr hd)
      refine ⟨?_, ?_⟩
      · unfold both; rw [← erase_side, ← erase_side]; exact hdet.1
      · unfold both; rw [← erase_side]; exact hdet.2
    · intro htr
      apply dbl
      unfold triple at htr
      have hzt_side : side e {z, t} = {pt e z, pt e t} := by simp [side, image_insert, image_singleton]
      rw [erase_side, ← hzt_side]
      exact htr

#print axioms lookupSingle
#print axioms lookupTriple
#print axioms splitFull
end Section6Pilot.RevIndex
