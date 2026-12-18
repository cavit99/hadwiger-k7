import PaperFour.PairMatching

namespace PaperFour.IsolatedTriplePerfectRemainder
open C21 C21.Graph Finset
open scoped Classical
theorem isolated_triple_perfect_remainder : ∀ (G : Graph) (T U : Finset (Fin G.n)), T.card = 7 → U ⊆ T → U.card = 3 → let W := T \ U; (∃ b : Fin G.n → Bool, ∀ x ∈ W, ∀ y ∈ W, G.graph.Adj x y → b x ≠ b y) → (∀ I ⊆ W, I.card = 3 → ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n))) → ∀ P ⊆ W, P.card = 2 → G.graph.IsIndepSet (↑P : Set (Fin G.n)) → ∃ p q z t : Fin G.n, [p,q,z,t].Nodup ∧ P = {p,q} ∧ W \ P = {z,t} ∧ G.graph.Adj p z ∧ G.graph.Adj q t := by
  classical
  intro G T U hT hUT hU W hc hno P hPW hPc hPi
  obtain ⟨color, hcolor⟩ := hc
  let S (i : Bool) := W.filter (fun v => color v = i)
  have hS (i : Bool) (v : Fin G.n) : v ∈ S i ↔ v ∈ W ∧ color v = i := by
    simp [S]
  have hWc : W.card = 4 := by
    change (T \ U).card = 4
    rw [Finset.card_sdiff_of_subset hUT, hT, hU]
  have hdisj : Disjoint (S false) (S true) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hw
    have hf := ((hS false v).mp hv).2
    have ht := ((hS true v).mp hw).2
    simp [hf] at ht
  have hcover : S false ∪ S true = W := by
    ext v
    simp only [Finset.mem_union, hS]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      cases e : color v <;> simp [e, hv]
  have hSi (i : Bool) : G.graph.IsIndepSet (↑(S i) : Set (Fin G.n)) := by
    intro x hx y hy hne hxy
    have hx' := (hS i x).mp hx
    have hy' := (hS i y).mp hy
    exact hcolor x hx'.1 y hy'.1 hxy (hx'.2.trans hy'.2.symm)
  have hSb (i : Bool) : (S i).card ≤ 2 := by
    by_contra h
    have hle : 3 ≤ (S i).card := by omega
    obtain ⟨I, hIS, hIc⟩ := Finset.exists_subset_card_eq hle
    have hIW : I ⊆ W := fun v hv => ((hS i v).mp (hIS hv)).1
    apply hno I hIW hIc
    intro x hx y hy hne hxy
    exact hSi i (hIS hx) (hIS hy) hne hxy
  have hsum : (S false).card + (S true).card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hcover, hWc]
  have hfc : (S false).card = 2 := by
    have hf := hSb false
    have ht := hSb true
    omega
  have htc : (S true).card = 2 := by omega
  have contact (i : Bool) (hi : (S i).card = 2) (x : Fin G.n)
      (hxW : x ∈ W) (hxS : x ∉ S i) : ∃ y ∈ S i, G.graph.Adj x y := by
    by_contra hn
    have hsub : insert x (S i) ⊆ W := by
      intro v hv
      rcases Finset.mem_insert.mp hv with e | hv
      · exact e.symm ▸ hxW
      · exact ((hS i v).mp hv).1
    have hcard : (insert x (S i)).card = 3 := by
      rw [Finset.card_insert_of_notMem hxS, hi]
    apply hno (insert x (S i)) hsub hcard
    intro v hv w hw hne hadj
    change v ∈ insert x (S i) at hv
    change w ∈ insert x (S i) at hw
    rcases Finset.mem_insert.mp hv with ev | hv <;>
      rcases Finset.mem_insert.mp hw with ew | hw
    · exact hne (ev.trans ew.symm)
    · subst v
      exact hn ⟨w, hw, hadj⟩
    · subst w
      exact hn ⟨v, hv, hadj.symm⟩
    · exact hSi i hv hw hne hadj
  have hfcontact : ∀ x ∈ S false, ∃ y ∈ S true, G.graph.Adj x y := by
    intro x hx
    exact contact true htc x ((hS false x).mp hx).1 (Finset.disjoint_left.mp hdisj hx)
  have htcontact : ∀ y ∈ S true, ∃ x ∈ S false, G.graph.Adj x y := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := contact false hfc y ((hS true y).mp hy).1
      (Finset.disjoint_left.mp hdisj.symm hy)
    exact ⟨x, hx, hyx.symm⟩
  obtain ⟨a, b, c, d, hf, ht, hab, hcd, hac, hbd⟩ :=
    PaperFour.PairMatching.perfect_two_matching G (S false) (S true)
      hfc htc hfcontact htcontact
  have had : a ≠ d := by
    intro e
    have ha : a ∈ S false := by rw [hf]; simp
    have hd : d ∈ S true := by rw [ht]; simp
    exact (Finset.disjoint_left.mp hdisj) ha (e.symm ▸ hd)
  have hbc : b ≠ c := by
    intro e
    have hb : b ∈ S false := by rw [hf]; simp
    have hc' : c ∈ S true := by rw [ht]; simp
    exact (Finset.disjoint_left.mp hdisj) hb (e.symm ▸ hc')
  have hm : Disjoint ({a,c} : Finset (Fin G.n)) {b,d} := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact hab (hv.symm.trans hw)
    · exact had (hv.symm.trans hw)
    · exact hbc (hw.symm.trans hv)
    · exact hcd (hv.symm.trans hw)
  have hcover' : W = ({a,c} : Finset (Fin G.n)) ∪ {b,d} := by
    rw [← hcover, hf, ht]
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have pairCard (x y : Fin G.n) (h : x ≠ y) : ({x,y} : Finset (Fin G.n)).card = 2 := by
    have h' : x ∉ ({y} : Finset (Fin G.n)) := by simpa using h
    rw [Finset.card_insert_of_notMem h', Finset.card_singleton]
  have orient (x y u v : Fin G.n) (hxy : G.graph.Adj x y) (huv : G.graph.Adj u v)
      (hcov : W = ({x,y} : Finset (Fin G.n)) ∪ {u,v}) :
      ∃ p z : Fin G.n, ({p,z} : Finset (Fin G.n)) = {x,y} ∧
        p ∈ P ∧ z ∉ P ∧ G.graph.Adj p z := by
    by_cases hx : x ∈ P
    · exact ⟨x, y, rfl, hx, fun hy => hPi hx hy hxy.ne hxy, hxy⟩
    by_cases hy : y ∈ P
    · refine ⟨y, x, ?_, hy, hx, hxy.symm⟩
      ext w
      simp [or_comm]
    have hsub : P ⊆ ({u,v} : Finset (Fin G.n)) := by
      intro w hw
      have hwW := hPW hw
      rw [hcov] at hwW
      rcases Finset.mem_union.mp hwW with h | h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with e | e
        · exact (hx (e ▸ hw)).elim
        · exact (hy (e ▸ hw)).elim
      · exact h
    have heq : P = ({u,v} : Finset (Fin G.n)) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hPc, pairCard u v huv.ne])
    have hu : u ∈ P := by rw [heq]; simp
    have hv : v ∈ P := by rw [heq]; simp
    exact (hPi hu hv huv.ne huv).elim
  obtain ⟨p, z, hpz, hp, hz, epz⟩ := orient a c b d hac hbd hcover'
  obtain ⟨q, t, hqt, hq, htP, eqt⟩ :=
    orient b d a c hbd hac (by rw [hcover', Finset.union_comm])
  have hm' : Disjoint ({p,z} : Finset (Fin G.n)) {q,t} := by
    rw [hpz, hqt]
    exact hm
  have cross (x y : Fin G.n) (hx : x ∈ ({p,z} : Finset (Fin G.n)))
      (hy : y ∈ ({q,t} : Finset (Fin G.n))) : x ≠ y := by
    intro e
    exact (Finset.disjoint_left.mp hm') hx (e.symm ▸ hy)
  have hpq := cross p q (by simp) (by simp)
  have hpt := cross p t (by simp) (by simp)
  have hzq := cross z q (by simp) (by simp)
  have hzt := cross z t (by simp) (by simp)
  have hPpair : P = {p,q} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with e | e
      · exact e.symm ▸ hp
      · exact e.symm ▸ hq
    · rw [hPc, pairCard p q hpq]
  have hWpair : W = ({p,z} : Finset (Fin G.n)) ∪ {q,t} := by
    rw [hpz, hqt]
    exact hcover'
  refine ⟨p, q, z, t, ?_, hPpair, ?_, epz, eqt⟩
  · simp [List.nodup_cons, hpq, epz.ne, hpt, hzq.symm, eqt.ne, hzt]
  · ext v
    rw [Finset.mem_sdiff, hWpair]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(e | e) | (e | e), hn⟩
      · exact (hn (e.symm ▸ hp)).elim
      · exact Or.inl e
      · exact (hn (e.symm ▸ hq)).elim
      · exact Or.inr e
    · rintro (e | e)
      · subst v
        exact ⟨Or.inl (Or.inr rfl), hz⟩
      · subst v
        exact ⟨Or.inr (Or.inr rfl), htP⟩

end PaperFour.IsolatedTriplePerfectRemainder

#print axioms PaperFour.IsolatedTriplePerfectRemainder.isolated_triple_perfect_remainder
