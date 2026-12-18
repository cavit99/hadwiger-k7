import PaperFour
import C21.EdgeContraction

namespace PaperFour.Lift
open C21 C21.Graph Finset
open scoped Classical
theorem contraction_connected : ∀ (G : Graph) (x y : Fin G.n) (e : G.graph.Adj x y),
    9 ≤ G.n → KConnected 7 G → PaperFour.SevenCutConclusion G →
    (∀ v, G.graph.Adj v x → G.graph.Adj v y → G.deg v ≠ 7) →
    KConnected 7 (edgeContraction e) := by
  intro G x y e hn hc hseven hdeg
  let F := makeFold G e.ne
  refine ⟨?_, ?_⟩
  · have hord : (edgeContraction e).n + 1 = G.n := F.order
    have h9 : 9 ≤ (edgeContraction e).n + 1 := by
      rw [hord]
      exact hn
    exact Nat.succ_le_iff.mp (Nat.le_of_succ_le_succ h9)
  · intro A B hA hB hsep
    let H := edgeContraction e
    let U : Finset (Fin G.n) := Finset.univ.filter (fun z => F.q z ∈ A)
    let V : Finset (Fin G.n) := Finset.univ.filter (fun z => F.q z ∈ B)
    have pre_mem : ∀ (C : Finset (Fin H.n)) (z : Fin G.n),
        z ∈ Finset.univ.filter (fun w => F.q w ∈ C) ↔ F.q z ∈ C := by
      intro C z
      constructor
      · intro hz
        exact (Finset.mem_filter.mp hz).2
      · intro hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
    have hU : U.Nonempty := by
      obtain ⟨i, hi⟩ := hA
      exact ⟨F.rep i, (pre_mem A (F.rep i)).mpr ((F.section_q i).symm ▸ hi)⟩
    have hV : V.Nonempty := by
      obtain ⟨i, hi⟩ := hB
      exact ⟨F.rep i, (pre_mem B (F.rep i)).mpr ((F.section_q i).symm ▸ hi)⟩
    have sepG : G.Separated U V := by
      refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
      · intro z hzU hzV
        exact Finset.disjoint_left.mp hsep.1 ((pre_mem A z).mp hzU) ((pre_mem B z).mp hzV)
      · intro a ha b hb adj
        have qa := (pre_mem A a).mp ha
        have qb := (pre_mem B b).mp hb
        exact hsep.2 (F.q a) qa (F.q b) qb
          ⟨(fun h => Finset.disjoint_left.mp hsep.1 (h ▸ qa) qb), a, b, rfl, rfl, adj⟩
    have sub : ∀ z ∈ G.boundary U, F.q z ∈ H.boundary A := by
      intro z hz
      obtain ⟨hzU, a, ha, adj⟩ := (mem_vertexBoundary G.graph U z).mp hz
      have qa := (pre_mem A a).mp ha
      have qz : F.q z ∉ A := fun h => hzU ((pre_mem A z).mpr h)
      exact (mem_vertexBoundary H.graph A (F.q z)).mpr
        ⟨qz, F.q a, qa, (fun h => qz (h ▸ qa)), a, z, rfl, rfl, adj⟩
    have hcardU : 7 ≤ (G.boundary U).card := hc.2 U V hU hV sepG
    by_contra hlt
    have hsmall : (H.boundary A).card ≤ 6 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
    have both : x ∈ G.boundary U ∧ y ∈ G.boundary U := by
      by_contra hnot
      have inj : Set.InjOn F.q (G.boundary U) := by
        intro a ha b hb hq
        rcases F.same hq with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact (hnot ⟨ha, hb⟩).elim
        · exact (hnot ⟨hb, ha⟩).elim
      have hle : (G.boundary U).card ≤ (H.boundary A).card := by
        refine Finset.card_le_card_of_injOn F.q ?_ inj
        intro z hz
        simp only [Finset.mem_coe] at hz ⊢
        exact sub z hz
      exact Nat.not_le.mpr (Nat.succ_le_iff.mp hcardU) (Nat.le_trans hle hsmall)
    have hx : x ∈ G.boundary U := both.1
    have hy : y ∈ G.boundary U := both.2
    have injE : Set.InjOn F.q ((G.boundary U).erase x) := by
      intro a ha b hb hq
      rcases F.same hq with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact absurd rfl (Finset.mem_erase.mp ha).1
      · exact absurd rfl (Finset.mem_erase.mp hb).1
    have mapsE : ∀ z ∈ (G.boundary U).erase x, F.q z ∈ H.boundary A :=
      fun z hz => sub z (Finset.mem_erase.mp hz).2
    have hcardE : ((G.boundary U).erase x).card ≤ (H.boundary A).card := by
      refine Finset.card_le_card_of_injOn F.q ?_ injE
      intro z hz
      simp only [Finset.mem_coe] at hz ⊢
      exact mapsE z hz
    have hcardEq : (G.boundary U).card = ((G.boundary U).erase x).card + 1 :=
      (Finset.card_erase_add_one hx).symm
    have hseven_card : (G.boundary U).card = 7 := by
      refine Nat.le_antisymm ?_ hcardU
      rw [hcardEq]
      exact Nat.succ_le_succ (Nat.le_trans hcardE hsmall)
    have hCut : Cut G (G.boundary U) := by
      refine ⟨U, hU, ?_, subset_rfl, ?_⟩
      · exact Finset.disjoint_left.mpr (fun z hzU hzT =>
          ((mem_vertexBoundary G.graph U z).mp hzT).1 hzU)
      · obtain ⟨i, hi⟩ := hB
        refine ⟨F.rep i, ?_, ?_⟩
        · intro hz
          exact Finset.disjoint_left.mp hsep.1
            (F.section_q i ▸ (pre_mem A (F.rep i)).mp hz) hi
        · intro hz
          obtain ⟨_, a, ha, adj⟩ := (mem_vertexBoundary G.graph U (F.rep i)).mp hz
          exact sepG.2 a ha (F.rep i)
            ((pre_mem B (F.rep i)).mpr ((F.section_q i).symm ▸ hi)) adj
    obtain ⟨v, hv⟩ := hseven (G.boundary U) hseven_card hCut
    have ax : G.graph.Adj v x := (mem_neighbours G v x).mp (hv.symm ▸ hx)
    have ay : G.graph.Adj v y := (mem_neighbours G v y).mp (hv.symm ▸ hy)
    have hdegv : G.deg v = 7 := by
      rw [← card_neighbours, hv]
      exact hseven_card
    exact hdeg v ax ay hdegv

end PaperFour.Lift

#print axioms PaperFour.Lift.contraction_connected
