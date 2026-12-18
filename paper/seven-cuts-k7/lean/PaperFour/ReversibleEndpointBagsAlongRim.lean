import PaperFour.WalkNodup

namespace PaperFour.ReversibleEndpointBagsAlongRim
open C21 C21.Graph Finset
open scoped Classical
private theorem rim_connected_insert {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {u v : V}
    (hu : u ∈ A) (e : G.Adj u v)
    (hc : ∀ a ∈ A, ∀ b ∈ A, Within G (fun w => w ∈ A) a b) :
    ∀ a ∈ insert v A, ∀ b ∈ insert v A,
      Within G (fun w => w ∈ insert v A) a b := by
  have hsub : ∀ w, w ∈ A → w ∈ insert v A := by
    intro w hw
    exact Finset.mem_insert_of_mem hw
  have hroot : ∀ w ∈ insert v A, Within G (fun z => z ∈ insert v A) u w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hwv | hwA
    · rw [hwv]
      exact Within.step (Within.refl (hsub u hu)) e (Finset.mem_insert_self _ _)
    · exact Within.mono hsub (hc u hu w hwA)
  intro a ha b hb
  exact Within.trans (Within.reverse (hroot a ha)) (hroot b hb)

private theorem rim_walk_contact {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x t : V} {N K : Finset V} (l : G.Walk x t) :
    (∀ v ∈ l.support, v ∈ N) → t ∈ K →
    ∀ F : Finset V, F ⊆ N → x ∈ F → Disjoint F K →
      (∀ a ∈ F, ∀ b ∈ F, Within G (fun v => v ∈ F) a b) →
      ∃ F' : Finset V, F ⊆ F' ∧ F' ⊆ N ∧ Disjoint F' K ∧
        (∀ a ∈ F', ∀ b ∈ F', Within G (fun v => v ∈ F') a b) ∧
        ∃ a ∈ F', ∃ b ∈ K, G.Adj a b := by
  induction l with
  | nil =>
      intro _hl ht F _hFN hx hdisj _hc
      exact False.elim (Finset.disjoint_left.mp hdisj hx ht)
  | @cons a b c e p ih =>
      intro hl ht F hFN ha hdisj hc
      by_cases hbK : b ∈ K
      · refine ⟨F, ?_, hFN, hdisj, hc, a, ha, b, hbK, e⟩
        intro v hv
        exact hv
      · have hpN : ∀ v ∈ p.support, v ∈ N := by
          intro v hv
          apply hl v
          change v ∈ a :: p.support
          exact List.mem_cons.mpr (Or.inr hv)
        have hbSupport : b ∈ p.support := by
          first
          | exact p.start_mem_support
          | cases p <;> simp [SimpleGraph.Walk.support]
        have hinsN : insert b F ⊆ N := by
          intro v hv
          rcases Finset.mem_insert.mp hv with hvb | hvF
          · rw [hvb]
            exact hpN b hbSupport
          · exact hFN hvF
        have hinsK : Disjoint (insert b F) K := by
          apply Finset.disjoint_left.mpr
          intro v hv hvK
          rcases Finset.mem_insert.mp hv with hvb | hvF
          · rw [hvb] at hvK
            exact hbK hvK
          · exact Finset.disjoint_left.mp hdisj hvF hvK
        obtain ⟨F', hsub, hF'N, hF'K, hc', he⟩ :=
          ih hpN ht (insert b F) hinsN (Finset.mem_insert_self _ _)
            hinsK (rim_connected_insert ha e hc)
        refine ⟨F', ?_, hF'N, hF'K, hc', he⟩
        intro v hv
        exact hsub (Finset.mem_insert_of_mem hv)
theorem reversible_endpoint_bags_along_rim : ∀ (G : Graph) (T N F K : Finset (Fin G.n)) (y t : Fin G.n) (l : G.graph.Walk y t), let conn := fun (J : Finset (Fin G.n)) => ∀ a ∈ J, ∀ b ∈ J, Within G.graph (fun v => v ∈ J) a b; y ≠ t → N ∩ T = {y,t} → l.support.toFinset ⊆ N → F ∪ K ⊆ N → y ∈ F → t ∈ K → Disjoint F K → conn F → conn K → ∃ F' : Finset (Fin G.n), F ⊆ F' ∧ F' ⊆ N ∧ Disjoint F' K ∧ conn F' ∧ F' ∩ T = {y} ∧ K ∩ T = {t} ∧ ∃ a ∈ F', ∃ b ∈ K, G.graph.Adj a b := by
  intro G T N F K y t l
  dsimp only
  intro _hyt hNT hl hUnion hy ht hdisj hc _hcK
  have hFN : F ⊆ N := by
    intro v hv
    exact hUnion (Finset.mem_union.mpr (Or.inl hv))
  have hKN : K ⊆ N := by
    intro v hv
    exact hUnion (Finset.mem_union.mpr (Or.inr hv))
  have hls : ∀ v ∈ l.support, v ∈ N := by
    intro v hv
    exact hl (List.mem_toFinset.mpr hv)
  obtain ⟨F', hsub, hF'N, hF'K, hc', he⟩ :=
    rim_walk_contact l hls ht F hFN hy hdisj hc
  have hyF' : y ∈ F' := hsub hy
  have hpair : ∀ {v : Fin G.n}, v ∈ N → v ∈ T → v = y ∨ v = t := by
    intro v hvN hvT
    have hv : v ∈ N ∩ T := Finset.mem_inter.mpr ⟨hvN, hvT⟩
    rw [hNT] at hv
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hv
  have hyT : y ∈ T := by
    have hyNT : y ∈ N ∩ T := by rw [hNT]; simp
    exact (Finset.mem_inter.mp hyNT).2
  have htT : t ∈ T := by
    have htNT : t ∈ N ∩ T := by rw [hNT]; simp
    exact (Finset.mem_inter.mp htNT).2
  have hF'T : F' ∩ T = {y} := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hvF', hvT⟩
      rcases hpair (hF'N hvF') hvT with hvy | hvt
      · exact hvy
      · rw [hvt] at hvF'
        exact False.elim (Finset.disjoint_left.mp hF'K hvF' ht)
    · intro hvy
      rw [hvy]
      exact ⟨hyF', hyT⟩
  have hKT : K ∩ T = {t} := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hvK, hvT⟩
      rcases hpair (hKN hvK) hvT with hvy | hvt
      · rw [hvy] at hvK
        exact False.elim (Finset.disjoint_left.mp hF'K hyF' hvK)
      · exact hvt
    · intro hvt
      rw [hvt]
      exact ⟨ht, htT⟩
  exact ⟨F', hsub, hF'N, hF'K, hc', hF'T, hKT, he⟩

end PaperFour.ReversibleEndpointBagsAlongRim

#print axioms PaperFour.ReversibleEndpointBagsAlongRim.reversible_endpoint_bags_along_rim
