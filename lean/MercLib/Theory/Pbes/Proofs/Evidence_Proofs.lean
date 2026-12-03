module

public import MercLib.Theory.Pbes.Evidence

@[expose] public section

/-!
# Proofs: evidence generation for PBESs

Machine-generated; may be freely edited or regenerated (see AGENTS.md). The headline theorems are
stated in `Challenges/Pbes.lean` (human-vetted).
-/

namespace MercLib.Evidence

variable {A : Type*}

@[simp] private theorem trueE_kind (B : Bes A) : B.trueE.kind = B.kind := rfl

/-! ## Extending a proof graph of the core with the evidence variables `Z⁺` -/

/-- The vertices of `G` other than the evidence variables and every `Z⁺`, with the edges of `G`
between the former and an edge from each of the former to every `Z⁺`. -/
private def extend (B : Bes A) (G : Graph A) : Graph A where
  V := {a | (a ∈ G.V ∧ B.kind a = .core) ∨ B.kind a = .pos}
  E a b := (G.E a b ∧ B.kind a = .core ∧ B.kind b = .core) ∨
    (a ∈ G.V ∧ B.kind a = .core ∧ B.kind b = .pos)
  edge_mem a b h := by
    rcases h with ⟨h, ha, hb⟩ | ⟨h, ha, hb⟩
    · exact ⟨Or.inl ⟨(G.edge_mem a b h).1, ha⟩, Or.inl ⟨(G.edge_mem a b h).2, hb⟩⟩
    · exact ⟨Or.inl ⟨h, ha⟩, Or.inr hb⟩

/-- A `Z⁺` vertex of `extend B G` has no successors, so an infinite path only uses edges of `G`. -/
private theorem extend_path (B : Bes A) (G : Graph A) (p : ℕ → A)
    (hp : (extend B G).IsPath p) : G.IsPath p := by
  intro n
  rcases hp n with ⟨h, -, -⟩ | ⟨-, -, hb⟩
  · exact h
  · exfalso
    rcases hp (n + 1) with ⟨-, ha, -⟩ | ⟨-, ha, -⟩ <;> simp [hb] at ha

private theorem extend_mem (B : Bes A) (G : Graph A) (a : A) (ha : a ∈ G.V)
    (hk : B.kind a = .core) : a ∈ (extend B G).V :=
  Or.inl ⟨ha, hk⟩

private theorem extend_edge (B : Bes A) (G : Graph A) (a b : A) (h : G.E a b)
    (ha : B.kind a = .core) (hb : B.kind b = .core) : (extend B G).E a b :=
  Or.inl ⟨h, ha, hb⟩

/-- The environment of the core at a vertex `a` of `G` is that of `extend B G`, read through `env`,
whenever `env` keeps every instantiation, makes the `Z⁻` false and is true on the `Z⁺` that
`extend B G` points to. -/
private theorem extend_rhs (B : Bes A) (G : Graph A) (X : Bes A) (hB : B.Encoded)
    (hG : IsProofGraph B.core G) (hrank : ∀ a, X.rank a = B.rank a)
    (env : A → (A → Prop) → A → Prop)
    (hX : ∀ a η, X.rhs a η = B.rhs a (env a η))
    (henv : ∀ a ∈ G.V, B.kind a = .core → ∀ b, B.coreEnv (G.E a) b →
      env a ((extend B G).E a) b) :
    IsProofGraph X (extend B G) := by
  refine ⟨fun a ha => ?_, fun p hp => ?_⟩
  · rw [hX]
    rcases ha with ⟨ha, hk⟩ | hk
    · exact B.mono a _ _ (henv a ha hk) (hG.1 a ha)
    · exact hB.1 a _ hk
  · simp only [hrank]
    exact hG.2 p (extend_path B G p hp)

/-! ## Lemmas 1 and 2 -/

theorem corePreserves (B : Bes A) : CorePreserves B := by
  intro hB a ha
  constructor
  · rintro ⟨P, hP, haP⟩
    refine ⟨P, ⟨fun x hx => B.mono x _ _ (fun b hb => ?_) (hP.1 x hx), hP.2⟩, haP⟩
    unfold Bes.coreEnv
    cases hkb : B.kind b <;> rw [hkb]
    · exact hb
    · trivial
    · exact hB.2 b _ hkb (hP.1 b (P.edge_mem x b hb).2)
  · rintro ⟨G, hG, haG⟩
    refine ⟨extend B G, ?_, extend_mem B G a haG ha⟩
    refine extend_rhs B G B hB hG (fun _ => rfl) (fun _ η => η) (fun _ _ => rfl) ?_
    intro x hx hk b hb
    unfold Bes.coreEnv at hb
    cases hkb : B.kind b <;> rw [hkb] at hb
    · exact extend_edge B G x b hb hk hkb
    · exact Or.inr ⟨hx, hk, hkb⟩
    · exact hb.elim

theorem truePreserves (B : Bes A) : TruePreserves B := by
  intro hB a ha
  constructor
  · rintro ⟨G, hG, haG⟩
    refine ⟨extend B G, ?_, extend_mem B G a haG ha⟩
    refine extend_rhs B G B.trueE hB hG (fun _ => rfl) (fun _ η b => B.kind b ≠ .neg ∧ η b)
      (fun _ _ => rfl) ?_
    intro x hx hk b hb
    unfold Bes.coreEnv at hb
    cases hkb : B.kind b <;> rw [hkb] at hb
    · exact ⟨by simp_all, extend_edge B G x b hb hk hkb⟩
    · exact ⟨by simp_all, Or.inr ⟨hx, hk, hkb⟩⟩
    · exact hb.elim
  · rintro ⟨P, hP, haP⟩
    refine ⟨P, ⟨fun x hx => B.mono x _ _ (fun b hb => ?_) (hP.1 x hx), hP.2⟩, haP⟩
    unfold Bes.coreEnv
    cases hkb : B.kind b <;> rw [hkb]
    · exact hb.2
    · trivial
    · exact hb.1 hkb

/-! ## Proposition 1 -/

theorem combineExtends (B : Bes A) : CombineExtends B := by
  intro hB G hG
  refine ⟨extend B G, ?_, fun a ha hk => extend_mem B G a ha hk,
    fun a b h ha hb => extend_edge B G a b h ha hb⟩
  refine extend_rhs B G (combine B.trueE G) hB hG (fun _ => rfl)
    (fun a η b => B.kind b ≠ .neg ∧
      (if B.kind b = .core then (a ∈ G.V → G.E a b ∧ η b) else η b))
    (fun _ _ => rfl) ?_
  intro x hx hk b hb
  unfold Bes.coreEnv at hb
  cases hkb : B.kind b <;> rw [hkb] at hb
  · exact ⟨by simp_all, by rw [ite_eq_left rfl]; exact fun _ => ⟨hb, extend_edge B G x b hb hk hkb⟩⟩
  · exact ⟨by simp_all, by rw [ite_eq_right (by decide)]; exact Or.inr ⟨hx, hk, hkb⟩⟩
  · exact hb.elim

theorem guidedExtends (B : Bes A) : GuidedExtends B := by
  intro hB G hG
  refine ⟨extend B G, ?_, fun a ha hk => extend_mem B G a ha hk,
    fun a b h ha hb => extend_edge B G a b h ha hb⟩
  refine extend_rhs B G (guided B.trueE G) hB hG (fun _ => rfl)
    (fun a η b => B.kind b ≠ .neg ∧ (if B.kind b = .core then G.E a b ∧ η b else η b))
    (fun _ _ => rfl) ?_
  intro x hx hk b hb
  unfold Bes.coreEnv at hb
  cases hkb : B.kind b <;> rw [hkb] at hb
  · exact ⟨by simp_all, by rw [ite_eq_left rfl]; exact ⟨hb, extend_edge B G x b hb hk hkb⟩⟩
  · exact ⟨by simp_all, by rw [ite_eq_right (by decide)]; exact Or.inr ⟨hx, hk, hkb⟩⟩
  · exact hb.elim

/-! ## Theorem 2 -/

/-- `µX = X` over the single instantiation `X`. -/
private def muLoop : Bes Unit where
  kind _ := .core
  rhs _ η := η ()
  rank _ := 1
  mono _ _ _ h hη := h () hη

private def noEdges (V : Set Unit) : Graph Unit where
  V := V
  E _ _ := False
  edge_mem _ _ h := h.elim

theorem combineUnsound : CombineUnsound := by
  refine ⟨muLoop, noEdges ∅, noEdges Set.univ, ⟨fun _ _ h => ?_, fun _ _ h => ?_⟩, ?_, ?_, ?_⟩
  · simp [muLoop] at h
  · simp [muLoop] at h
  · exact ⟨fun _ h => h.elim, fun p hp => (hp 0).elim⟩
  · refine ⟨fun _ _ => ?_, fun p hp => (hp 0).elim⟩
    show muLoop.kind () ≠ .neg ∧ (if muLoop.kind () = .core then _ else _)
    simp [muLoop, noEdges]
  · intro h
    exact h.1 () trivial

theorem combineSound (B : Bes A) : CombineSound B := by
  intro hB G P hP hcore
  refine ⟨fun x hx => ?_, hP.2⟩
  cases hk : B.kind x
  · refine B.mono x _ _ (fun b hb => ?_) (hP.1 x hx)
    have hxG := hcore x hx hk
    obtain ⟨-, hb⟩ := hb
    simp only [trueE_kind] at hb
    by_cases hkb : B.kind b = .core
    · simp only [hkb, ↓reduceIte] at hb
      exact (hb hxG).2
    · simpa [hkb] using hb
  · exact hB.1 x _ hk
  · exact (hB.2 x _ hk (hP.1 x hx)).elim

theorem guidedSound (B : Bes A) : GuidedSound B := by
  intro G P hP
  refine ⟨fun x hx => B.mono x _ _ (fun b hb => ?_) (hP.1 x hx), hP.2⟩
  obtain ⟨-, hb⟩ := hb
  simp only [trueE_kind] at hb
  by_cases hkb : B.kind b = .core
  · simp only [hkb, ↓reduceIte] at hb
    exact hb.2
  · simpa [hkb] using hb

/-! ## Consistency -/

theorem consistent (B : Bes A) : Consistent B := by
  intro P R a hP hR haP haR
  have step : ∀ x, x ∈ P.V → x ∈ R.V → ∃ y, P.E x y ∧ R.E x y := by
    intro x hxP hxR
    by_contra h
    push Not at h
    exact hR.1 x hxR (B.mono x _ _ h (hP.1 x hxP))
  have next : ∀ x : {x // x ∈ P.V ∧ x ∈ R.V}, ∃ y : {x // x ∈ P.V ∧ x ∈ R.V},
      P.E x y ∧ R.E x y := fun x => by
    obtain ⟨y, h1, h2⟩ := step x.1 x.2.1 x.2.2
    exact ⟨⟨y, (P.edge_mem _ _ h1).2, (R.edge_mem _ _ h2).2⟩, h1, h2⟩
  choose f hf using next
  let q : ℕ → {x // x ∈ P.V ∧ x ∈ R.V} := fun n => Nat.rec ⟨a, haP, haR⟩ (fun _ x => f x) n
  have hpP : P.IsPath (fun n => (q n).1) := fun n => (hf (q n)).1
  have hpR : R.IsPath (fun n => (q n).1) := fun n => (hf (q n)).2
  obtain ⟨n, hn, hn2⟩ := hP.2 _ hpP
  obtain ⟨m, hm, hm2⟩ := hR.2 _ hpR
  have : n = m := le_antisymm (hn.2 m hm.1) (hm.2 n hn.1)
  omega

end MercLib.Evidence
