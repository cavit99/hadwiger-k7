import SevenColour.Kempe

namespace SevenColour.Kempe
open C21 C21.Graph Finset

/-- Six named bags. Vertices of the seventh colour are unavailable. -/
structure Realization (G : Graph) (r : Fin 6 ↪ Fin G.n) (c : Fin G.n → Option (Fin 6))
    (H : SimpleGraph (Fin 6)) extends Model H G.graph where
  rooted : ∀ i, bag i (r i)
  live : ∀ i x, bag i x → c x ≠ none

def Forces (H : SimpleGraph (Fin 6)) : Prop :=
  ∀ (G : Graph) (r : Fin 6 ↪ Fin G.n) (c : Fin G.n → Option (Fin 6)),
    Web G r c → Nonempty (Realization G r c H)

variable {G : Graph} {u : Fin G.n} {T : Finset (Fin G.n)} {r : Fin 6 ↪ Fin G.n}

theorem add_centre (M : Model (⊤ : SimpleGraph (Fin 6)) G.graph)
    (away : ∀ i, ¬ M.bag i u)
    (touch : ∀ i, ∃ x, M.bag i x ∧ G.graph.Adj u x) : IsMinor K7 G.graph := by
  let B : Option (Fin 6) → Fin G.n → Prop
    | none => fun x => x = u
    | some i => M.bag i
  have full : IsMinor (⊤ : SimpleGraph (Option (Fin 6))) G.graph := by
    refine ⟨{bag := B, inhabited := ?_, exclusive := ?_, connected := ?_, contact := ?_}⟩
    · rintro (_ | i)
      · exact ⟨u,rfl⟩
      exact M.inhabited i
    · rintro (_ | i) (_ | j) x a b
      · rfl
      · exact (away j ((show x = u from a) ▸ (show M.bag j x from b))).elim
      · exact (away i ((show x = u from b) ▸ (show M.bag i x from a))).elim
      exact congrArg some (M.exclusive a b)
    · rintro (_ | i) x y a b
      · change x = u at a
        change y = u at b
        subst x; subst y
        exact .refl rfl
      exact M.connected a b
    · rintro (_ | i) (_ | j) e
      · exact (e.ne rfl).elim
      · obtain ⟨x,m,a⟩ := touch j
        exact ⟨u,x,rfl,m,a⟩
      · obtain ⟨x,m,a⟩ := touch i
        exact ⟨x,u,m,rfl,a.symm⟩
      exact M.contact (show (⊤ : SimpleGraph (Fin 6)).Adj i j from
        fun eq => e.ne (congrArg some eq))
  let f : Fin 7 ≃ Option (Fin 6) := Fintype.equivOfCardEq (by simp)
  exact IsMinor.trans ⟨Model.ofInjectiveHom f f.injective (fun e => f.injective.ne e.ne)⟩ full

/-- The certificate supplies an owner for every neighbour. Only the
pairs not already joined between owners require a two-colour argument. -/
theorem exclude (crit : CriticalAt 7 G) (free : ¬ IsMinor K7 G.graph)
    (sub : T ⊆ G.neighbours u) (ind : Independent G T) (ne : T.Nonempty)
    (labels : ∀ x, x ∈ G.neighbours u \ T ↔ ∃ i, r i = x)
    (owner : Fin G.n → Fin 6) (fixed : ∀ i, owner (r i) = i)
    (assigned : ∀ x ∈ T, G.graph.Adj x (r (owner x)))
    (H : SimpleGraph (Fin 6)) (km : Forces H)
    (cover : ∀ i j, i ≠ j → H.Adj i j ∨
      ∃ a ∈ G.neighbours u, ∃ b ∈ G.neighbours u, owner a = i ∧ owner b = j ∧ G.graph.Adj a b) :
    False := by
  obtain ⟨c,web,cu,ct⟩ := six_roots crit sub ind ne labels
  obtain ⟨M⟩ := km G r c web
  let B (i : Fin 6) (x : Fin G.n) := M.bag i x ∨ (x ∈ T ∧ owner x = i)
  have base (i) : B i (r i) := Or.inl (M.rooted i)
  have belongs (x) (m : x ∈ G.neighbours u) : B (owner x) x := by
    by_cases xt : x ∈ T
    · exact Or.inr ⟨xt,rfl⟩
    obtain ⟨i,rfl⟩ := (labels x).mp (mem_sdiff.mpr ⟨m,xt⟩)
    rw [fixed]
    exact base i
  have reach (i x) (m : B i x) : Within G.graph (B i) x (r i) := by
    rcases m with old | ⟨xt,eq⟩
    · exact (M.connected old (M.rooted i)).mono fun _ h => Or.inl h
    subst i
    exact (Within.refl (B := B (owner x)) (Or.inr ⟨xt,rfl⟩)).step (assigned x xt) (base _)
  apply free
  refine add_centre (u := u) {
    bag := B, inhabited := fun i => ⟨r i,base i⟩
    exclusive := ?_, connected := ?_, contact := ?_ } ?_ ?_
  · rintro i j x (a | ⟨m,a⟩) (b | ⟨n,b⟩)
    · exact M.exclusive a b
    · exact (M.live i x a (ct x n)).elim
    · exact (M.live j x b (ct x m)).elim
    exact a.symm.trans b
  · intro i x y a b
    exact (reach i x a).trans (reach i y b).reverse
  · intro i j e
    rcases cover i j e.ne with h | ⟨a,ma,b,mb,ea,eb,edge⟩
    · obtain ⟨a,b,ha,hb,edge⟩ := M.contact h
      exact ⟨a,b,Or.inl ha,Or.inl hb,edge⟩
    exact ⟨a,b,ea ▸ belongs a ma,eb ▸ belongs b mb,edge⟩
  · rintro i (a | ⟨m,_⟩)
    · exact M.live i u a cu
    exact G.graph.loopless _ ((mem_neighbours _ _ _).mp (sub m))
  exact fun i => ⟨r i,base i,(mem_neighbours _ _ _).mp
    (mem_sdiff.mp ((labels _).mpr ⟨i,rfl⟩)).1⟩

#print axioms exclude
end SevenColour.Kempe
