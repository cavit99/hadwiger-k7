import PaperFour.Bundle

namespace PaperFour.TwoBoundary
open C21 C21.Graph Finset
open scoped Classical
theorem pair_component_adj {G : Graph} {T : Finset (Fin G.n)} {u v : Fin G.n}
    (huv : u ≠ v)
    (hcomp : ∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) :
    G.graph.Adj u v := by
  have hW : Within G.graph (fun z => z ∉ T) u v := (hcomp v).mpr (Or.inr rfl)
  have hpred : ∃ y, Within G.graph (fun z => z ∉ T) u y ∧ G.graph.Adj y v ∧ v ∉ T := by
    induction hW with
    | refl _ => exact absurd rfl huv
    | step q adj hz _ih => exact ⟨_, q, adj, hz⟩
  rcases hpred with ⟨y, hy, hadj, _⟩
  rcases (hcomp y).mp hy with hyu | hyv
  · rw [hyu] at hadj
    exact hadj
  · rw [hyv] at hadj
    exact absurd rfl hadj.ne
theorem pair_boundary_eq (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n)
    (hK : KConnected 7 G) (hcard : T.card = 7) (hcut : Cut G T)
    (hu : u ∉ T)
    (hcomp : ∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) :
    G.boundary ({u, v} : Finset (Fin G.n)) = T := by
  obtain ⟨A, hA, hbnd⟩ :=
    PaperFour.Cuts.full_boundary G T hcut
      (fun S hS => PaperFour.Bundle.cut_minimal G T hK hcard S hS) u hu
  have hAeq : A = ({u, v} : Finset (Fin G.n)) := by
    ext x
    rw [hA, hcomp, Finset.mem_insert, Finset.mem_singleton]
  rw [hAeq] at hbnd
  exact hbnd
theorem two_vertex_boundary : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n),
    KConnected 7 G → T.card = 7 → PaperFour.Cut G T →
    u ≠ v → u ∉ T → v ∉ T →
    (∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) →
    G.graph.Adj u v ∧
    (∀ t ∈ T, G.graph.Adj u t ∨ G.graph.Adj v t) ∧
    (∀ x ∈ ({u,v} : Finset (Fin G.n)), G.neighbours x ⊆ insert u (insert v T) ∧
      (T \ G.neighbours x).card ≤ 1) := by
  intro G T u v hK hcard hcut huv hu hv hcomp
  have hadjuv : G.graph.Adj u v := pair_component_adj huv hcomp
  have hbound : G.boundary ({u, v} : Finset (Fin G.n)) = T :=
    pair_boundary_eq G T u v hK hcard hcut hu hcomp
  have hdeg : ∀ y : Fin G.n, 7 ≤ (G.neighbours y).card := by
    intro y
    rw [C21.Graph.card_neighbours G y]
    exact C21.Graph.degree_of_connected hK y
  have hmiss : ∀ (x y : Fin G.n), y ∉ T → G.neighbours x ⊆ insert y T →
      (T \ G.neighbours x).card ≤ 1 := by
    intro x y hy hsub
    have hsdiff := card_sdiff_add_card_eq_card hsub
    rw [card_insert_of_notMem hy, hcard] at hsdiff
    have hle : (insert y T \ G.neighbours x).card + 7 ≤
        (insert y T \ G.neighbours x).card + (G.neighbours x).card :=
      Nat.add_le_add_left (hdeg x) _
    rw [hsdiff] at hle
    rw [← Nat.add_comm 1 7] at hle
    have hdiffle : (insert y T \ G.neighbours x).card ≤ 1 :=
      Nat.le_of_add_le_add_right hle
    have hTs : T \ G.neighbours x ⊆ insert y T \ G.neighbours x := by
      intro t ht
      rw [mem_sdiff] at ht ⊢
      exact ⟨mem_insert_of_mem ht.1, ht.2⟩
    exact (card_le_card hTs).trans hdiffle
  refine ⟨hadjuv, ?_, ?_⟩
  · intro t ht
    have htmem : t ∈ G.boundary ({u, v} : Finset (Fin G.n)) := by
      rw [hbound]
      exact ht
    rcases PaperFour.Bundle.boundary_mem_iff.mp htmem with ⟨_, a, ha, hadj⟩
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with hau | hav
    · rw [hau] at hadj
      exact Or.inl hadj
    · rw [hav] at hadj
      exact Or.inr hadj
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hxu | hxv
    · rw [hxu]
      have hsub : G.neighbours u ⊆ insert v T := by
        intro w hw
        have hadj : G.graph.Adj u w := (C21.Graph.mem_neighbours G u w).mp hw
        by_cases hwT : w ∈ T
        · exact mem_insert_of_mem hwT
        · have hwithin : Within G.graph (fun z => z ∉ T) u w :=
            Within.step (Within.refl hu) hadj hwT
          rcases (hcomp w).mp hwithin with hwu | hwv
          · rw [hwu] at hadj
            exact absurd hadj (G.graph.loopless.irrefl u)
          · rw [hwv]
            exact mem_insert_self v T
      exact ⟨subset_trans hsub (subset_insert u (insert v T)), hmiss u v hv hsub⟩
    · rw [hxv]
      have hsub : G.neighbours v ⊆ insert u T := by
        intro w hw
        have hadj : G.graph.Adj v w := (C21.Graph.mem_neighbours G v w).mp hw
        by_cases hwT : w ∈ T
        · exact mem_insert_of_mem hwT
        · have hwithin : Within G.graph (fun z => z ∉ T) u w :=
            Within.step ((hcomp v).mpr (Or.inr rfl)) hadj hwT
          rcases (hcomp w).mp hwithin with hwu | hwv
          · rw [hwu]
            exact mem_insert_self u T
          · rw [hwv] at hadj
            exact absurd hadj (G.graph.loopless.irrefl v)
      exact ⟨subset_trans hsub (insert_subset_insert u (subset_insert v T)), hmiss v u hu hsub⟩

end PaperFour.TwoBoundary

#print axioms PaperFour.TwoBoundary.two_vertex_boundary
