import PaperFour.WalkNodup

namespace PaperFour.IntervalComponentPathTrace
open C21 C21.Graph Finset
open scoped Classical
private theorem trace_walk_start_mem {V : Type*} {G : SimpleGraph V}
    {x y : V} (p : G.Walk x y) : x ∈ p.support := by
  cases p <;> simp [SimpleGraph.Walk.support]

private theorem trace_walk_suffix {V : Type*} {G : SimpleGraph V}
    {B : V → Prop} {x y : V} (p : G.Walk x y) :
    p.support.Nodup → (∀ z ∈ p.support, z ≠ x → B z) →
    ∀ a ∈ p.support, B a → Within G B a y := by
  induction p with
  | @nil u =>
      intro _ _ a ha hBa
      have he : a = u := by simpa [SimpleGraph.Walk.support] using ha
      subst a
      exact .refl hBa
  | @cons u v w e p ih =>
      intro hn hB a ha hBa
      change (u :: p.support).Nodup at hn
      change a ∈ u :: p.support at ha
      obtain ⟨hu, hp⟩ := List.nodup_cons.mp hn
      have ht : ∀ z ∈ p.support, B z := by
        intro z hz
        apply hB z (List.mem_cons_of_mem u hz)
        intro he
        exact hu (by simpa only [he] using hz)
      have ht' : ∀ z ∈ p.support, z ≠ v → B z := fun z hz _ => ht z hz
      rcases List.mem_cons.mp ha with he | ha'
      · rw [he] at hBa ⊢
        have hv := trace_walk_start_mem p
        have huv : Within G B u v := .step (.refl hBa) e (ht v hv)
        exact huv.trans (ih hp ht' v hv (ht v hv))
      · exact ih hp ht' a ha' hBa

theorem interval_component_path_trace : ∀ (G : Graph) (H F K : Finset (Fin G.n)) (s q : Fin G.n) (l : G.graph.Walk s q), l.IsPath → l.support.toFinset ⊆ H → F ⊆ H → (∀ v ∈ F, ¬ Within G.graph (fun w => w ∈ H.erase v) s q) → K ⊆ H \ F → (∀ a ∈ K, ∀ b ∈ K, Within G.graph (fun w => w ∈ K) a b) → (∀ a ∈ K, ∀ b ∈ H \ F, G.graph.Adj a b → b ∈ K) → ∀ a ∈ K ∩ l.support.toFinset, ∀ b ∈ K ∩ l.support.toFinset, Within G.graph (fun w => w ∈ K ∩ l.support.toFinset) a b := by
  intro G H F K s q l hl hH _ hmandatory hK hconn hclosed
  suffices aux : ∀ {x y : Fin G.n} (p : G.graph.Walk x y),
      p.IsPath → p.support.toFinset ⊆ H →
      (∀ f ∈ F, f ∈ p.support → ¬ Within G.graph (fun z => z ∈ H.erase f) x y) →
      ∀ a ∈ K ∩ p.support.toFinset, ∀ b ∈ K ∩ p.support.toFinset,
        Within G.graph (fun z => z ∈ K ∩ p.support.toFinset) a b by
    exact aux l hl hH (fun f hf _ => hmandatory f hf)
  intro x y p
  induction p with
  | @nil u =>
      intro _ _ _ a ha b hb
      have ha' : a = u := by
        simpa [SimpleGraph.Walk.support] using List.mem_toFinset.mp (Finset.mem_inter.mp ha).2
      have hb' : b = u := by
        simpa [SimpleGraph.Walk.support] using List.mem_toFinset.mp (Finset.mem_inter.mp hb).2
      rw [show b = a from hb'.trans ha'.symm]
      exact .refl ha
  | @cons u v w e p ih =>
      intro hp hHp hm
      have hn : (u :: p.support).Nodup := hp.support_nodup
      obtain ⟨huNot, hpN⟩ := List.nodup_cons.mp hn
      have hp' : p.IsPath := by
        obtain ⟨ht, _⟩ := hp
        refine ⟨?_, hpN⟩
        have he : (SimpleGraph.Walk.cons e p).edges.Nodup := by
          first
          | exact ht.edges_nodup
          | exact ht
          | cases ht <;> assumption
        have het : p.edges.Nodup := by
          first
          | exact (List.nodup_cons.mp he).2
          | rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at he
            exact he.2
        first
        | exact het
        | exact ⟨het⟩
      have liftMem (z : Fin G.n) (hz : z ∈ p.support.toFinset) :
          z ∈ (SimpleGraph.Walk.cons e p).support.toFinset :=
        List.mem_toFinset.mpr (List.mem_cons_of_mem u (List.mem_toFinset.mp hz))
      have hHp' : p.support.toFinset ⊆ H := fun z hz => hHp (liftMem z hz)
      have huMem : u ∈ (SimpleGraph.Walk.cons e p).support.toFinset :=
        List.mem_toFinset.mpr (trace_walk_start_mem (SimpleGraph.Walk.cons e p))
      have hvMem : v ∈ p.support.toFinset := List.mem_toFinset.mpr (trace_walk_start_mem p)
      have huH : u ∈ H := hHp huMem
      have hvH : v ∈ H := hHp' hvMem
      have hm' : ∀ f ∈ F, f ∈ p.support →
          ¬ Within G.graph (fun z => z ∈ H.erase f) v w := by
        intro f hf hfp hr
        have huf : u ≠ f := by
          intro he
          apply huNot
          rw [he]
          exact hfp
        have hvE : v ∈ H.erase f := by
          first
          | exact hr.start
          | induction hr <;> assumption
        have huv : Within G.graph (fun z => z ∈ H.erase f) u v :=
          .step (.refl (Finset.mem_erase.mpr ⟨huf, huH⟩)) e hvE
        exact hm f hf (List.mem_cons_of_mem u hfp) (huv.trans hr)
      have liftTrace (z : Fin G.n) (hz : z ∈ K ∩ p.support.toFinset) :
          z ∈ K ∩ (SimpleGraph.Walk.cons e p).support.toFinset :=
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, liftMem z (Finset.mem_inter.mp hz).2⟩
      have tailTrace (a : Fin G.n) (ha : a ∈ K ∩ p.support.toFinset)
          (b : Fin G.n) (hb : b ∈ K ∩ p.support.toFinset) :
          Within G.graph (fun z => z ∈ K ∩ (SimpleGraph.Walk.cons e p).support.toFinset) a b :=
        (ih hp' hHp' hm' a ha b hb).mono liftTrace
      have fromHead (huK : u ∈ K) (b : Fin G.n) (hb : b ∈ K ∩ p.support.toFinset) :
          Within G.graph (fun z => z ∈ K ∩ (SimpleGraph.Walk.cons e p).support.toFinset) u b := by
        by_cases hvK : v ∈ K
        · have hv : v ∈ K ∩ p.support.toFinset := Finset.mem_inter.mpr ⟨hvK, hvMem⟩
          have huv :
              Within G.graph (fun z => z ∈ K ∩ (SimpleGraph.Walk.cons e p).support.toFinset) u v :=
            .step (.refl (Finset.mem_inter.mpr ⟨huK, huMem⟩)) e (liftTrace v hv)
          exact huv.trans (tailTrace v hv b hb)
        · exfalso
          have hvF : v ∈ F := by
            by_contra hvF
            exact hvK (hclosed u huK v (Finset.mem_sdiff.mpr ⟨hvH, hvF⟩) e)
          obtain ⟨hbK, hbMem⟩ := Finset.mem_inter.mp hb
          have hKE : ∀ z ∈ K, z ∈ H.erase v := by
            intro z hz
            obtain ⟨hzH, hzF⟩ := Finset.mem_sdiff.mp (hK hz)
            refine Finset.mem_erase.mpr ⟨?_, hzH⟩
            intro he
            rw [he] at hzF
            exact hzF hvF
          have bypass : Within G.graph (fun z => z ∈ H.erase v) u b :=
            (hconn u huK b hbK).mono hKE
          have suffix : Within G.graph (fun z => z ∈ H.erase v) b w := by
            refine trace_walk_suffix p hpN ?_ b (List.mem_toFinset.mp hbMem) (hKE b hbK)
            intro z hz hne
            exact Finset.mem_erase.mpr ⟨hne, hHp' (List.mem_toFinset.mpr hz)⟩
          exact hm v hvF (List.mem_cons_of_mem u (trace_walk_start_mem p))
            (bypass.trans suffix)
      intro a ha b hb
      obtain ⟨haK, haMem⟩ := Finset.mem_inter.mp ha
      obtain ⟨hbK, hbMem⟩ := Finset.mem_inter.mp hb
      have haList : a ∈ u :: p.support := List.mem_toFinset.mp haMem
      have hbList : b ∈ u :: p.support := List.mem_toFinset.mp hbMem
      rcases List.mem_cons.mp haList with hau | hat
      · rw [hau]
        rcases List.mem_cons.mp hbList with hbu | hbt
        · rw [hbu]
          exact .refl (Finset.mem_inter.mpr ⟨hau ▸ haK, huMem⟩)
        · exact fromHead (hau ▸ haK) b (Finset.mem_inter.mpr ⟨hbK, List.mem_toFinset.mpr hbt⟩)
      · have haTail : a ∈ K ∩ p.support.toFinset :=
          Finset.mem_inter.mpr ⟨haK, List.mem_toFinset.mpr hat⟩
        rcases List.mem_cons.mp hbList with hbu | hbt
        · rw [hbu]
          exact (fromHead (hbu ▸ hbK) a haTail).reverse
        · exact tailTrace a haTail b (Finset.mem_inter.mpr ⟨hbK, List.mem_toFinset.mpr hbt⟩)

end PaperFour.IntervalComponentPathTrace

#print axioms PaperFour.IntervalComponentPathTrace.interval_component_path_trace
