import PaperFour

namespace PaperFour.IntersectingTransferUniqueMiss
open C21 C21.Graph Finset
open scoped Classical
theorem intersecting_transfer_unique_miss : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v c z t : Fin G.n), [u,v,c,z,t].Nodup → ({u,v,c,z,t} : Finset (Fin G.n)) ⊆ T → G.graph.IsIndepSet (↑({u,v,c} : Finset (Fin G.n)) : Set (Fin G.n)) → ¬ G.graph.Adj t z → ¬ G.graph.Adj t v → ¬ G.graph.Adj t c → (∃ h ∈ ({u,v,c} : Finset (Fin G.n)), ¬ G.graph.Adj z h) → (∀ I ⊆ T, I.card = 4 → ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n))) → (∀ r a b d e : Fin G.n, [r,a,b,d,e].Nodup → ({r,a,b,d,e} : Finset (Fin G.n)) ⊆ T → (∀ x ∈ ({a,b,d,e} : Finset (Fin G.n)), ¬ G.graph.Adj r x) → ¬ (¬ G.graph.Adj a b ∧ ¬ G.graph.Adj b d ∧ ¬ G.graph.Adj d e ∧ ¬ G.graph.Adj e a)) → ∃ h ∈ ({u,v,c} : Finset (Fin G.n)), ∀ w ∈ ({u,v,c} : Finset (Fin G.n)), ¬ G.graph.Adj z w ↔ w = h := by
  classical
  intro G T u v c z t hn hsub hi htz htv htc hmiss hfour hsquare
  have hd : (u ≠ v ∧ u ≠ c ∧ u ≠ z ∧ u ≠ t) ∧
      (v ≠ c ∧ v ≠ z ∧ v ≠ t) ∧ (c ≠ z ∧ c ≠ t) ∧ z ≠ t := by
    simpa [List.nodup_cons, ne_comm, and_assoc, and_left_comm, and_comm] using hn
  rcases hd with ⟨⟨huv, huc, huz, hut⟩, ⟨hvc, hvz, hvt⟩, ⟨hcz, hct⟩, hzt⟩
  have huT : u ∈ T := hsub (by simp)
  have hvT : v ∈ T := hsub (by simp)
  have hcT : c ∈ T := hsub (by simp)
  have hzT : z ∈ T := hsub (by simp)
  have htT : t ∈ T := hsub (by simp)
  have huI : u ∈ (↑({u,v,c} : Finset (Fin G.n)) : Set (Fin G.n)) := by simp
  have hvI : v ∈ (↑({u,v,c} : Finset (Fin G.n)) : Set (Fin G.n)) := by simp
  have hcI : c ∈ (↑({u,v,c} : Finset (Fin G.n)) : Set (Fin G.n)) := by simp
  have huv0 : ¬ G.graph.Adj u v := hi huI hvI huv
  have huc0 : ¬ G.graph.Adj u c := hi huI hcI huc
  have hvc0 : ¬ G.graph.Adj v c := hi hvI hcI hvc
  have rev {a b : Fin G.n} (h : ¬ G.graph.Adj a b) : ¬ G.graph.Adj b a :=
    fun e => h e.symm
  have noVC (hzv : ¬ G.graph.Adj z v) (hzc : ¬ G.graph.Adj z c) : False := by
    refine hfour ({v,c,z,t} : Finset (Fin G.n)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx | hx <;> subst x <;> assumption
    · have hv' : v ∉ ({c,z,t} : Finset (Fin G.n)) := by simp [hvc, hvz, hvt]
      have hc' : c ∉ ({z,t} : Finset (Fin G.n)) := by simp [hcz, hct]
      have hz' : z ∉ ({t} : Finset (Fin G.n)) := by simp [hzt]
      simp only [Finset.card_insert_of_notMem hv', Finset.card_insert_of_notMem hc',
        Finset.card_insert_of_notMem hz', Finset.card_singleton]
    · have hpair (a b : Fin G.n) (ha : a ∈ ({v,c,z,t} : Finset (Fin G.n)))
          (hb : b ∈ ({v,c,z,t} : Finset (Fin G.n))) (hab : a ≠ b) :
          ¬ G.graph.Adj a b := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha | ha | ha | ha <;>
          rcases hb with hb | hb | hb | hb <;> subst a <;> subst b
        all_goals first | exact (hab rfl).elim | assumption | exact rev (by assumption)
      first
      | exact fun a ha b hb hab => hpair a b ha hb hab
      | exact fun a b ha hb hab => hpair a b ha hb hab
  have noUV (hzu : ¬ G.graph.Adj z u) (hzv : ¬ G.graph.Adj z v) : False := by
    refine hsquare v u z t c ?_ ?_ ?_ ⟨rev hzu, rev htz, htc, rev huc0⟩
    · simp [List.nodup_cons, huv.symm, hvz, hvt, hvc, huz, hut, huc, hzt,
        hcz.symm, hct.symm]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx | hx | hx <;> subst x <;> assumption
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx | hx <;> subst x
      · exact rev huv0
      · exact rev hzv
      · exact rev htv
      · exact hvc0
  have noUC (hzu : ¬ G.graph.Adj z u) (hzc : ¬ G.graph.Adj z c) : False := by
    refine hsquare c u z t v ?_ ?_ ?_ ⟨rev hzu, rev htz, htv, rev huv0⟩
    · simp [List.nodup_cons, huc.symm, hcz, hct, hvc.symm, huz, hut, huv, hzt,
        hvz.symm, hvt.symm]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx | hx | hx <;> subst x <;> assumption
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx | hx <;> subst x
      · exact rev huc0
      · exact rev hzc
      · exact rev htc
      · exact rev hvc0
  obtain ⟨h, hh, hzh⟩ := hmiss
  refine ⟨h, hh, fun w hw => ⟨?_, ?_⟩⟩
  · intro hzw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh hw
    rcases hh with hh | hh | hh <;> rcases hw with hw | hw | hw <;> subst h <;> subst w
    all_goals
      first
      | rfl
      | exact (noUV hzh hzw).elim
      | exact (noUV hzw hzh).elim
      | exact (noUC hzh hzw).elim
      | exact (noUC hzw hzh).elim
      | exact (noVC hzh hzw).elim
      | exact (noVC hzw hzh).elim
  · intro he
    rw [he]
    exact hzh

end PaperFour.IntersectingTransferUniqueMiss

#print axioms PaperFour.IntersectingTransferUniqueMiss.intersecting_transfer_unique_miss
