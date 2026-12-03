module

public import Paper2.CylinderRotation

/-! Marked visits and the translated three-ring handoff. -/

@[expose] public section

namespace Paper2.CylinderContact

open SimpleGraph Set
open CylinderRotation

variable {V : Type} {G : SimpleGraph V} {t n : ℕ}

def firstRail (ht : 3 ≤ t) : Fin t := ⟨0, by omega⟩

theorem next_firstRail (ht : 3 ≤ t) : nextRail (firstRail ht) = ⟨1, by omega⟩ := by
  apply Fin.ext
  change 1 % t = 1
  exact Nat.mod_eq_of_lt (by omega)

def markIndex (b : Fin 2) (a : Fin 3) : Fin 8 :=
  ⟨1 + b.val * 3 + a.val, by have := b.isLt; have := a.isLt; omega⟩

private theorem mark_injective : Function.Injective (fun p : Fin 2 × Fin 3 => markIndex p.1 p.2) := by
  rintro ⟨b, a⟩ ⟨c, d⟩ he
  have hv := congrArg Fin.val he
  change 1 + b.val * 3 + a.val = 1 + c.val * 3 + d.val at hv
  have := a.isLt
  have := d.isLt
  have hb : b.val = c.val := by omega
  have ha : a.val = d.val := by omega
  exact Prod.ext (Fin.ext hb) (Fin.ext ha)

/-- Each of the two moving bags visits its three prescribed contacts in
dedicated, disjointly routed rings. The labels finish at the same adjacent
rails where they started. -/
theorem marked_routes (ht : 3 ≤ t) (M : MinorModel (ringGrid n t) G) (apex : Fin 3 → V)
    (sees : ∀ (i : Fin n) (j : Fin 3), ∃ k, ∃ x ∈ M.bag (cell i k), G.Adj (apex j) x)
    (rings : Fin 8 → Fin n)
    (space : ∀ i : Fin 7, (rings i.castSucc).val + 2 * (t - 1) ≤ (rings i.succ).val) :
    ∃ P : TwoRoutes (rings 0) (rings (Fin.last 7)) (firstRail ht) (firstRail ht),
      ∀ (a : Fin 3) (b : Fin 2), ∃ k, ∃ x ∈ M.bag (cell (rings (markIndex b a)) k),
        G.Adj (apex a) x ∧ cell (rings (markIndex b a)) k ∈
          (if b = 0 then walkVertices P.first else walkVertices P.second) := by
  classical
  choose contact vertex hbag hadj using fun (b : Fin 2) (a : Fin 3) => sees (rings (markIndex b a)) a
  choose prev hprev using nextRail_surjective (by omega : 0 < t)
  let position (i : Fin 8) : Fin t :=
    if h : ∃ p : Fin 2 × Fin 3, markIndex p.1 p.2 = i then
      if h.choose.1 = 0 then contact h.choose.1 h.choose.2 else prev (contact h.choose.1 h.choose.2)
    else firstRail ht
  have atZero : position 0 = firstRail ht := by
    unfold position
    apply dite_eq_right
    rintro ⟨p, hp⟩
    have hv := congrArg Fin.val hp
    change 1 + p.1.val * 3 + p.2.val = 0 at hv
    omega
  have atEnd : position (Fin.last 7) = firstRail ht := by
    unfold position
    apply dite_eq_right
    rintro ⟨p, hp⟩
    have hv := congrArg Fin.val hp
    change 1 + p.1.val * 3 + p.2.val = 7 at hv
    have := p.1.isLt
    have := p.2.isLt
    omega
  have atMark (b : Fin 2) (a : Fin 3) : position (markIndex b a) =
      if b = 0 then contact b a else prev (contact b a) := by
    let h : ∃ p : Fin 2 × Fin 3, markIndex p.1 p.2 = markIndex b a := ⟨(b, a), rfl⟩
    have hp : h.choose = (b, a) := mark_injective h.choose_spec
    unfold position
    rw [dite_eq_left h, hp]
  obtain ⟨P, hP⟩ := schedule_two ht rings position space
  have hex : ∃ Q : TwoRoutes (rings 0) (rings (Fin.last 7)) (position 0) (position (Fin.last 7)),
      ∀ (a : Fin 3) (b : Fin 2), ∃ k, ∃ x ∈ M.bag (cell (rings (markIndex b a)) k),
        G.Adj (apex a) x ∧ cell (rings (markIndex b a)) k ∈
          (if b = 0 then walkVertices Q.first else walkVertices Q.second) := by
    refine ⟨P, ?_⟩
    intro a b
    refine ⟨contact b a, vertex b a, hbag b a, hadj b a, ?_⟩
    by_cases h : b = 0
    · rw [ite_eq_left h]
      have hb := (hP (markIndex b a)).1
      rwa [atMark, ite_eq_left h] at hb
    · rw [ite_eq_right h]
      have hb := (hP (markIndex b a)).2
      rwa [atMark, ite_eq_right h, hprev] at hb
  rwa [atZero, atEnd] at hex

private def translate {a : Fin n} (ha : a.val + 2 < n) (x : CylinderCoordinate 3 t) :
    CylinderCoordinate n t :=
  toLex (⟨a.val + (ofLex x).1.val, by have := (ofLex x).1.isLt; omega⟩, (ofLex x).2)

private theorem translate_injective {a : Fin n} (ha : a.val + 2 < n) :
    Function.Injective (translate (t := t) ha) := by
  intro x y he
  have h := congrArg ofLex he
  apply ofLex.injective
  refine Prod.ext (Fin.ext ?_) (congrArg (fun (z : Fin n × Fin t) => z.2) h)
  have he' := congrArg (fun (z : Fin n × Fin t) => z.1.val) h
  change a.val + (ofLex x).1.val = a.val + (ofLex y).1.val at he'
  omega

private def translateHom {a : Fin n} (ha : a.val + 2 < n) :
    ringGrid 3 t →g ringGrid n t :=
  ⟨translate ha, by
    intro x y h
    rcases h with ⟨h, hxy⟩ | ⟨h, hxy⟩
    · exact Or.inl ⟨Fin.ext (congrArg (fun (b : Fin 3) => a.val + b.val) h), hxy⟩
    · exact Or.inr ⟨h, hxy.elim
        (fun h => Or.inl (by change a.val + (ofLex x).1.val + 1 = a.val + (ofLex y).1.val; omega))
        (fun h => Or.inr (by change a.val + (ofLex y).1.val + 1 = a.val + (ofLex x).1.val; omega))⟩⟩

/-- Translate the explicit four-bag handoff into any three-ring window. -/
theorem localized_handoff (ht : 3 ≤ t) (a : Fin n) (ha : a.val + 2 < n) :
    ∃ M : MinorModel (clique 4) (ringGrid n t),
      (∀ i, M.bag i ⊆ {x | a.val ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ a.val + 2}) ∧
      cell a (firstRail ht) ∈ M.bag 0 ∧ cell a (nextRail (firstRail ht)) ∈ M.bag 1 ∧
      cell ⟨a.val + 2, ha⟩ (firstRail ht) ∈ M.bag 2 ∧
      cell ⟨a.val + 2, ha⟩ (nextRail (firstRail ht)) ∈ M.bag 3 := by
  obtain ⟨M, h₀, h₁, h₂, h₃⟩ := CylinderHandoff.four_bag_handoff ht
  let f : ringGrid 3 t →g ringGrid n t := translateHom ha
  let N := MinorModel.ofHom f (translate_injective ha)
  have root (i : Fin 4) (x : CylinderCoordinate 3 t) (h : x ∈ M.bag i) : f x ∈ (M.comp N).bag i :=
    ⟨x, h, rfl⟩
  refine ⟨M.comp N, ?_, root 0 _ h₀, ?_, root 2 _ h₂, ?_⟩
  · rintro i x ⟨v, hv, rfl⟩
    have := (ofLex v).1.isLt
    change a.val ≤ a.val + (ofLex v).1.val ∧ a.val + (ofLex v).1.val ≤ a.val + 2
    omega
  · rw [next_firstRail ht]
    exact root 1 _ h₁
  · rw [next_firstRail ht]
    exact root 3 _ h₃

end Paper2.CylinderContact
