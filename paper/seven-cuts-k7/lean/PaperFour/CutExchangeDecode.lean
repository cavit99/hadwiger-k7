import PaperFour.WalkTransfer
import PaperFour.WalkExhaustive

namespace PaperFour.CutExchangeDecode
open C21 C21.Graph Finset
open scoped Classical
private theorem decode_support_disjoint (q e : Fin 7 × Fin 7) :
    Disjoint ({q.1, q.2} : Finset (Fin 7)) {e.1, e.2} ↔
      q.1 ≠ e.1 ∧ q.1 ≠ e.2 ∧ q.2 ≠ e.1 ∧ q.2 ≠ e.2 := by
  constructor
  · intro h
    have hd (i : Fin 7) (hq : i ∈ ({q.1, q.2} : Finset (Fin 7)))
        (he : i ∈ ({e.1, e.2} : Finset (Fin 7))) : False :=
      Finset.disjoint_left.mp h hq he
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h'
      exact hd q.1 (by simp) (by simp [h'])
    · intro h'
      exact hd q.1 (by simp) (by simp [h'])
    · intro h'
      exact hd q.2 (by simp) (by simp [h'])
    · intro h'
      exact hd q.2 (by simp) (by simp [h'])
  · rintro ⟨h11, h12, h21, h22⟩
    apply Finset.disjoint_left.mpr
    intro i hq he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq he
    rcases hq with hq | hq <;> rcases he with he | he
    · exact h11 (hq.symm.trans he)
    · exact h12 (hq.symm.trans he)
    · exact h21 (hq.symm.trans he)
    · exact h22 (hq.symm.trans he)

private theorem decode_endpoints (q e p : Fin 7 × Fin 7) :
    [q.1, q.2, e.1, e.2, p.1, p.2].Nodup ↔
      q.1 ≠ q.2 ∧ e.1 ≠ e.2 ∧ p.1 ≠ p.2 ∧
        Disjoint ({q.1, q.2} : Finset (Fin 7)) {e.1, e.2} ∧
        Disjoint ({q.1, q.2} : Finset (Fin 7)) {p.1, p.2} ∧
        Disjoint ({e.1, e.2} : Finset (Fin 7)) {p.1, p.2} := by
  simp [List.nodup_cons, not_or, decode_support_disjoint] <;> tauto

private theorem decode_list_disjoint (x : List (Fin 7 × Fin 7))
    (hlen : x.length = 3) (hn : (x.flatMap (fun e => [e.1, e.2])).Nodup) :
    ∀ e ∈ x.toFinset, ∀ p ∈ x.toFinset, e ≠ p →
      Disjoint ({e.1, e.2} : Finset (Fin 7)) {p.1, p.2} := by
  rcases x with _ | ⟨q, x⟩
  · simp at hlen
  rcases x with _ | ⟨r, x⟩
  · simp at hlen
  rcases x with _ | ⟨s, x⟩
  · simp at hlen
  cases x with
  | cons a x =>
      simp only [List.length_cons] at hlen
      omega
  | nil =>
      have hends : [q.1, q.2, r.1, r.2, s.1, s.2].Nodup := hn
      obtain ⟨_, _, _, hqr, hqs, hrs⟩ := (decode_endpoints q r s).mp hends
      intro e he p hp hne
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he hp
      rcases he with he | he | he <;> rcases hp with hp | hp | hp <;>
        subst e <;> subst p <;>
        first
        | exact (hne rfl).elim
        | exact hqr
        | exact hqs
        | exact hrs
        | exact hqr.symm
        | exact hqs.symm
        | exact hrs.symm

theorem cut_exchange_decode : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (E : List (Fin 7 × Fin 7)) (w : List (List (Fin 7 × Fin 7))), (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → w ≠ [] → (w.zip w.tail).all (fun p => (p.1.filter (fun e => p.2.contains e)).length == 2) = true → w.all (fun x => decide (x.length = 3 ∧ (x.flatMap (fun e => [e.1,e.2])).Nodup) && x.all (fun e => E.contains e)) = true → E.all (fun q => E.all (fun e => E.all (fun p => !decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup || w.any (fun x => x.contains q && x.contains e && x.contains p)))) = true → let S := (w.map List.toFinset).toFinset; S.Nonempty ∧ (∀ m : Finset (Fin 7 × Fin 7), m ∈ S ↔ m.card = 3 ∧ (∀ e ∈ m, e.1 < e.2 ∧ ¬ G.graph.Adj (t e.1) (t e.2)) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint ({e.1,e.2} : Finset (Fin 7)) {p.1,p.2})) ∧ (∀ L : SimpleGraph (Finset (Fin 7 × Fin 7)), (∀ m ∈ S, ∀ n ∈ S, L.Adj m n ↔ m ≠ n ∧ (m ∩ n).card = 2) → ∀ m ∈ S, ∀ n ∈ S, Within L (fun s => s ∈ S) m n) := by
  classical
  intro G t E w hE hw hover hvalid hex
  dsimp only
  obtain ⟨hne, hmem, hconn⟩ :=
    PaperFour.WalkTransfer.walk_transfer w E hw hover hvalid
  refine ⟨hne, ?_, hconn⟩
  intro m
  constructor
  · intro hm
    obtain ⟨hc, hedges⟩ := hmem m hm
    refine ⟨hc, fun e he => (hE e.1 e.2).mp (hedges e he), ?_⟩
    have hmList : m ∈ w.map List.toFinset := List.mem_toFinset.mp hm
    obtain ⟨x, hx, hxm⟩ := List.mem_map.mp hmList
    have hxCheck := List.all_eq_true.mp hvalid x hx
    have hxShape : x.length = 3 ∧ (x.flatMap (fun e => [e.1, e.2])).Nodup := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hxCheck
      exact hxCheck.1
    rw [← hxm]
    exact decode_list_disjoint x hxShape.1 hxShape.2
  · rintro ⟨hc, horient, hdisj⟩
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < m.card)
    have hcq : (m.erase q).card = 2 := by
      simp [Finset.card_erase_of_mem hq, hc]
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (m.erase q).card)
    have hce : ((m.erase q).erase e).card = 1 := by
      simp [Finset.card_erase_of_mem he, hcq]
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < ((m.erase q).erase e).card)
    have hcp : (((m.erase q).erase e).erase p).card = 0 := by
      simp [Finset.card_erase_of_mem hp, hce]
    have hz := Finset.card_eq_zero.mp hcp
    have hmTriple : m = {q, e, p} := by
      calc
        m = insert q (m.erase q) := (Finset.insert_erase hq).symm
        _ = insert q (insert e ((m.erase q).erase e)) := by
          rw [Finset.insert_erase he]
        _ = insert q (insert e (insert p (((m.erase q).erase e).erase p))) := by
          rw [Finset.insert_erase hp]
        _ = {q, e, p} := by simp [hz]
    obtain ⟨heq, hem⟩ := Finset.mem_erase.mp he
    obtain ⟨hpe, hp'⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpq, hpm⟩ := Finset.mem_erase.mp hp'
    have hqo := horient q hq
    have heo := horient e hem
    have hpo := horient p hpm
    have hends : [q.1, q.2, e.1, e.2, p.1, p.2].Nodup :=
      (decode_endpoints q e p).mpr
        ⟨ne_of_lt hqo.1, ne_of_lt heo.1, ne_of_lt hpo.1,
          hdisj q hq e hem heq.symm, hdisj q hq p hpm hpq.symm,
          hdisj e hem p hpm hpe.symm⟩
    rw [hmTriple]
    exact PaperFour.WalkExhaustive.walk_exhaustive w E hvalid hex
      q ((hE q.1 q.2).mpr hqo) e ((hE e.1 e.2).mpr heo)
      p ((hE p.1 p.2).mpr hpo) hends

end PaperFour.CutExchangeDecode

#print axioms PaperFour.CutExchangeDecode.cut_exchange_decode
