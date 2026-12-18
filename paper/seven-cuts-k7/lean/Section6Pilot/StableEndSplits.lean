import Section6Pilot.StableEndReroute
import PaperFour.ReversibleResidualBinaryPaintCommutes
import PaperFour.StableIntervalEveryFreshPartition

namespace Section6Pilot.StableEnd
open C21 C21.Graph Finset
open scoped Classical
variable {G : Graph} {A B T U R : Finset (Fin G.n)} {p q z t : Fin G.n}
  {f e : Fin G.n → Fin 6}

/-- Realize a pattern with fresh colours in both modes, using the
same colour names on U, not merely the same partition. -/
def Both (G : Graph) (D U : Finset (Fin G.n)) (p q z t : Fin G.n) (r : Fin G.n → Fin 6) :=
  ∃ a d, Good G D a ∧ Good G D d ∧
    a p = 1 ∧ a q = 1 ∧ a z = 2 ∧ a t = 3 ∧
    d p = 1 ∧ d q = 1 ∧ d z = 2 ∧ d t = 1 ∧
    (∀ u ∈ U, a u ∉ ({1,2,3} : Finset (Fin 6)) ∧ d u = a u) ∧
    (∀ u ∈ U, ∀ v ∈ U, a u = a v ↔ r u = r v)

def single (d : Fin G.n) := fun u => if u = d then (5 : Fin 6) else 0

def Result (G : Graph) (A B T U : Finset (Fin G.n)) (p q z t : Fin G.n) :=
  ∃ b, ExactEnd G B T U p q z t b ∧
    (((∀ u ∈ U, ∀ v ∈ U, b u = b v) ∧ ∀ u ∈ U, b u ≠ b t) ∨
     (∃ d ∈ U, Both G (A ∪ T) U p q z t (single d) ∧
       ∀ u ∈ U.erase d, ∀ v ∈ U.erase d, b u = b v) ∨
     (∀ r, Both G (A ∪ T) U p q z t r))

theorem pairResult (h : Frame G A B T U p q z t f e)
    {b : Fin G.n → Fin 6} (hb : ExactEnd G B T U p q z t b)
    {u v : Fin G.n} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) (he : b u = b v)
    (hs : ∀ d ∈ U, d ≠ u → d ≠ v → Both G (A ∪ T) U p q z t (single d)) :
    Result G A B T U p q z t := by
  have sub : ({u,v} : Finset (Fin G.n)) ⊆ U := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hu
    · exact hv
  have hc : (U \ {u,v}).card = 1 := by
    rw [card_sdiff_of_subset sub,h.card]
    simp [huv]
  obtain ⟨d,hd⟩ := card_eq_one.mp hc
  have dm : d ∈ U \ {u,v} := by rw [hd]; simp
  obtain ⟨hdu,hdn⟩ := mem_sdiff.mp dm
  simp only [mem_insert,mem_singleton,not_or] at hdn
  refine ⟨b,hb,Or.inr (Or.inl ⟨d,hdu,hs d hdu hdn.1 hdn.2,?_⟩)⟩
  have pair (x) (hx : x ∈ U.erase d) : b x = b v := by
    obtain ⟨hn,hx'⟩ := mem_erase.mp hx
    have hmem : x ∈ ({u,v} : Finset (Fin G.n)) := by
      by_contra hh
      have hm := mem_sdiff.mpr ⟨hx',hh⟩
      rw [hd,mem_singleton] at hm
      exact hn hm
    simp only [mem_insert,mem_singleton] at hmem
    rcases hmem with rfl|rfl
    · exact he
    · rfl
  exact fun x hx y hy => (pair x hx).trans (pair y hy).symm

theorem singles (h : Frame G A B T U p q z t f e)
    (hr : R ∩ T = {p,q}) (hR : R ⊆ A ∪ T)
    (hcol : ∀ r ∈ R, f r = 1 ∨ f r = 4) (d : Fin G.n)
    (hc : ∀ x ∈ U, ∀ y ∈ U, cells G ((A ∪ T) \ (R ∪ {z,t})) x =
      cells G ((A ∪ T) \ (R ∪ {z,t})) y → single d x = single d y) :
    Both G (A ∪ T) U p q z t (single d) := by
  have hRD : R ∪ {z,t} ⊆ A ∪ T := union_subset hR
    (fun _ ha => h.sub.2 (mem_insert_of_mem (mem_insert_of_mem ha)))
  obtain ⟨a,c,ha,hc',hu,hw,_⟩ :=
    PaperFour.ReversibleResidualBinaryPaintCommutes.reversible_residual_binary_paint_commutes
      G (A ∪ T) U R {z,t} e f (single d) (outside h hr) hRD h.back h.orig h.rev
      (by
        intro w hm
        rcases mem_union.mp hm with hm|hm
        · rcases hcol w hm with h|h <;> simp [h]
        simp only [mem_insert,mem_singleton] at hm
        rcases hm with rfl|rfl <;> simp [h.fz,h.ft])
      (by
        intro u hu
        refine ⟨h.zero u hu,?_⟩
        unfold single
        split <;> simp) hc
  have fixed (w) (hm : w ∈ ({p,q,z,t} : Finset (Fin G.n))) :
      a w = f w ∧ c w = e w := by
    apply hw w (h.sub.2 hm) <;> simp only [mem_insert,mem_singleton] at hm <;>
      rcases hm with rfl|rfl|rfl|rfl <;> simp [h.fp,h.fq,h.fz,h.ft]
  obtain ⟨ap,cp⟩ := fixed p (by simp)
  obtain ⟨aq,cq⟩ := fixed q (by simp)
  obtain ⟨az,cz⟩ := fixed z (by simp)
  obtain ⟨at',ct⟩ := fixed t (by simp)
  refine ⟨a,c,ha,hc',ap.trans h.fp,aq.trans h.fq,az.trans h.fz,at'.trans h.ft,
    cp.trans h.ep,cq.trans h.eq',cz.trans h.ez,ct.trans h.et,?_,?_⟩
  · intro u hum
    rw [(hu u hum).1,(hu u hum).2]
    unfold single
    split <;> simp
  · intro u hum v hvm
    rw [(hu u hum).1,(hu v hvm).1]

set_option maxHeartbeats 1000000 in
theorem separated (h : Frame G A B T U p q z t f e)
    (hr : R ∩ T = {p,q}) (hR : R ⊆ A ∪ T) (rc : Conn G R)
    (hcol : ∀ r ∈ R, f r = 1 ∨ f r = 4)
    (h5 : Within G.graph (fun w => w ∈ A ∪ T ∧ (f w = 1 ∨ f w = 5)) p q)
    (hi : Set.InjOn (cells G ((A ∪ T) \ (R ∪ {z,t}))) (↑U : Set (Fin G.n))) :
    Result G A B T U p q z t ∨ (∀ r, Both G (A ∪ T) U p q z t r) := by
  classical
  let D := A ∪ T
  let Q : Finset (Fin G.n) := {z,t}
  let S := shield G D z t f
  let H := D \ (Q ∪ U.biUnion S)
  by_cases hs : ∀ X ⊆ H, p ∈ X → q ∈ X → Conn G X →
      ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ Within G.graph (fun w => w ∈ D \ (Q ∪ X)) u v
  · right
    intro r
    let R5 := D.filter (fun w => f w = 1 ∨ f w = 5)
    have hQD : Q ⊆ D := fun _ ha => h.sub.2 (mem_insert_of_mem (mem_insert_of_mem ha))
    have hpq : p ≠ q := by intro he; have := h.nd; simp [he] at this
    have hpr : p ∈ R := (mem_inter.mp (show p ∈ R ∩ T by rw [hr]; simp)).1
    have hqr : q ∈ R := (mem_inter.mp (show q ∈ R ∩ T by rw [hr]; simp)).1
    have hS : ∀ u ∈ U, u ∈ S u ∧ S u ⊆ D \ Q ∧
        (∀ w ∈ S u, (f w = 0 ∨ f w = 2 ∨ f w = 3) ∧
          Within G.graph (fun a => a ∈ S u) u w) := by
      intro u hu
      have hm : u ∈ D \ Q := mem_sdiff.mpr ⟨h.sub.1 hu,fun hn =>
        disjoint_left.mp h.dis hu (mem_insert_of_mem (mem_insert_of_mem hn))⟩
      have huS : u ∈ S u := mem_filter.mpr ⟨hm,.refl ⟨hm,Or.inl (h.zero u hu)⟩⟩
      refine ⟨huS,filter_subset _ _,?_⟩
      intro w hw
      have path := (mem_filter.mp hw).2
      refine ⟨path.finish.2,?_⟩
      clear hw
      induction path with
      | refl _ => exact .refl huS
      | step j e' hj ih => exact ih.step e' (mem_filter.mpr ⟨hj.1,j.step e' hj⟩)
    have hn : (U.image (cells G (D \ (Q ∪ R)))).card = 3 := by
      rw [union_comm Q R]
      exact (card_image_iff.mpr hi).trans h.card
    obtain ⟨a,ha,hfix,hpart,rev⟩ :=
      PaperFour.StableIntervalEveryFreshPartition.stable_interval_every_fresh_partition
        G D U Q R R5 S p q z t f hpq h.sub.1 h.card
        (union_subset (union_subset hQD hR) (filter_subset _ _)) (by simp [Q]) (by simp [Q])
        h.orig h.zero h.fp h.fq h.fz (by
          intro w hw
          simp only [Q,mem_insert,mem_singleton] at hw
          rcases hw with rfl|rfl <;> simp [h.fz,h.ft])
        hcol (fun _ hm => (mem_filter.mp hm).2) (rc p hpr q hqr)
        (h5.mono fun _ hm => mem_filter.mpr hm) hS hn hs r
    obtain ⟨c,hc,cp,cq,cz,ct,cu⟩ := rev ⟨e,h.back,h.ep,h.eq',h.et,h.rev⟩
    refine ⟨a,c,ha,hc,(hfix p (h.sub.2 (by simp)) 1 (by simp)).mpr h.fp,
      (hfix q (h.sub.2 (by simp)) 1 (by simp)).mpr h.fq,
      (hfix z (h.sub.2 (by simp)) 2 (by simp)).mpr h.fz,
      (hfix t (h.sub.2 (by simp)) 3 (by simp)).mpr h.ft,cp,cq,cz,ct,?_,hpart⟩
    intro u hu
    refine ⟨?_,cu u hu⟩
    intro hm
    have he := (hfix u (h.sub.1 hu) _ hm).mp rfl
    rw [← he,h.zero u hu] at hm
    simp at hm
  · left
    push Not at hs
    obtain ⟨X,hX,hp,hq,hc,u,hu,v,hv,huv,hpath⟩ := hs
    obtain ⟨b,hb,he⟩ := reroute h hr hR hcol hi X hX hp hq hc u hu v hv huv hpath
    exact pairResult h hb hu hv huv he (fun d _ _ _ => singles h hr hR hcol d
      (fun x hx y hy he => congrArg (single d) (hi hx hy he)))

#print axioms separated
end Section6Pilot.StableEnd
