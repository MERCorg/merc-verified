module

public import MercLib.Theory.Rewriting.ConfigTree
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonBase_Proofs
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonNode_Proofs

/-! Machine-generated; may be freely edited or regenerated (see AGENTS.md).

Facts about terms with variables, substitution, `replace` and rewriting, for
`MercLib.Theory.Rewriting.ConfigTree` ([Bouwman2023], Sections 2 and 6). Everything here is private;
the proofs of the rewrite procedures `import all` this module. -/

namespace MercLib.Sabre

open SetAutomaton

variable {F V ι : Type} [DecidableEq F] {ar : F → ℕ}

/-! ## Helpers on argument lists -/

omit [DecidableEq F] in
private theorem atArgs_zero (ts : List (Pat F)) (q : Position) : Pat.atArgs ts 0 q = none := by
  cases ts <;> simp [Pat.atArgs]

omit [DecidableEq F] in
private theorem atArgs_succ : ∀ (ts : List (Pat F)) (j : ℕ) (q : Position),
    Pat.atArgs ts (j + 1) q = ts[j]?.bind (·.at q)
  | [], _, _ => by simp [Pat.atArgs]
  | _ :: _, 0, _ => by simp [Pat.atArgs]
  | _ :: ts, j + 1, q => by simpa [Pat.atArgs] using atArgs_succ ts j q

omit [DecidableEq F] in
private theorem at_app_cons (f : F) (ts : List (Pat F)) (i : ℕ) (q : Position) :
    (Pat.app f ts).at (i :: q) = Pat.atArgs ts i q := by
  simp [Pat.at]

omit [DecidableEq F] in
private theorem replaceArgs_zero (ts : List (Pat F)) (p : Position) (u : Pat F) :
    replaceArgs ts 0 p u = ts := by
  cases ts <;> simp [replaceArgs]

omit [DecidableEq F] in
private theorem length_replaceArgs : ∀ (ts : List (Pat F)) (i : ℕ) (p : Position) (u : Pat F),
    (replaceArgs ts i p u).length = ts.length
  | [], _, _, _ => by simp [replaceArgs]
  | _ :: _, 0, _, _ => by simp [replaceArgs]
  | _ :: _, 1, _, _ => by simp [replaceArgs]
  | _ :: ts, i + 2, p, u => by simpa [replaceArgs] using length_replaceArgs ts (i + 1) p u

omit [DecidableEq F] in
private theorem getElem?_replaceArgs : ∀ (ts : List (Pat F)) (j k : ℕ) (p : Position) (u : Pat F),
    (replaceArgs ts (j + 1) p u)[k]? = if k = j then ts[k]?.map (replace · p u) else ts[k]?
  | [], _, _, _, _ => by simp [replaceArgs]
  | _ :: _, 0, 0, _, _ => by simp [replaceArgs]
  | _ :: _, 0, _ + 1, _, _ => by simp [replaceArgs]
  | _ :: _, _ + 1, 0, _, _ => by simp [replaceArgs]
  | _ :: ts, j + 1, k + 1, p, u => by
    simpa [replaceArgs] using getElem?_replaceArgs ts j k p u

omit [DecidableEq F] in
private theorem mem_replaceArgs : ∀ (ts : List (Pat F)) (i : ℕ) (p : Position) (u w : Pat F),
    w ∈ replaceArgs ts i p u → w ∈ ts ∨ ∃ v ∈ ts, w = replace v p u
  | [], _, _, _, _, h => by simp [replaceArgs] at h
  | _ :: _, 0, _, _, _, h => by simp only [replaceArgs] at h; exact Or.inl h
  | _ :: _, 1, _, _, _, h => by
    simp only [replaceArgs, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    · exact Or.inl (List.mem_cons_of_mem _ h)
  | _ :: ts, i + 2, p, u, w, h => by
    simp only [replaceArgs, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl List.mem_cons_self
    · rcases mem_replaceArgs ts (i + 1) p u w h with h | ⟨v, hv, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, rfl⟩

omit [DecidableEq F] in
private theorem wfArgs_iff : ∀ (ts : List (Pat F)), Pat.WFArgs ar ts ↔ ∀ t ∈ ts, t.WF ar
  | [] => by simp [Pat.WFArgs]
  | _ :: ts => by simp [Pat.WFArgs, wfArgs_iff ts]

omit [DecidableEq F] in
private theorem closedArgs_iff : ∀ (ts : List (Pat F)), Pat.ClosedArgs ts ↔ ∀ t ∈ ts, t.Closed
  | [] => by simp [Pat.ClosedArgs]
  | _ :: ts => by simp [Pat.ClosedArgs, closedArgs_iff ts]

omit [DecidableEq F] in
/-- The general form of `at_replace_prefix`. -/
private theorem at_replace_prefix_gen (u : Pat F) (r : Position) :
    ∀ (q : Position) (t : Pat F), (replace t (q ++ r) u).at q = (t.at q).map (replace · r u)
  | [], t => by simp [Pat.at]
  | i :: q, .omega => by simp [replace, Pat.at]
  | i :: q, .app f ts => by
    simp only [List.cons_append, replace, at_app_cons]
    rcases i with _ | j
    · simp [replaceArgs_zero, atArgs_zero]
    · rw [atArgs_succ, atArgs_succ, getElem?_replaceArgs]
      cases ts[j]? <;> simp [at_replace_prefix_gen u r q]

omit [DecidableEq F] in
private theorem at_replace_incomparable (u : Pat F) :
    ∀ (p x : Position) (t : Pat F), ¬ p <+: x → ¬ x <+: p → (replace t p u).at x = t.at x
  | [], _, _, h, _ => absurd List.nil_prefix h
  | _ :: _, [], _, _, h => absurd List.nil_prefix h
  | _ :: _, _ :: _, .omega, _, _ => by simp [replace]
  | i :: p, k :: x, .app f ts, h₁, h₂ => by
    simp only [replace, at_app_cons]
    rcases i with _ | j
    · simp [replaceArgs_zero]
    rcases k with _ | k
    · simp [atArgs_zero]
    rw [atArgs_succ, atArgs_succ, getElem?_replaceArgs]
    by_cases hk : k = j
    · subst hk
      simp only [List.cons_prefix_cons, true_and] at h₁ h₂
      cases ts[k]? <;> simp [at_replace_incomparable u p x _ h₁ h₂]
    · simp [hk]

omit [DecidableEq F] in
private theorem hd_replace_ne_nil {v u : Pat F} {r : Position} (hr : r ≠ []) :
    (replace v r u).hd = v.hd := by
  obtain ⟨i, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  cases v <;> simp [replace, Pat.hd]



/-! ## Helpers on terms with variables -/

omit [DecidableEq F] in
/-- Induction on terms with variables, with the hypothesis for every argument. -/
private theorem tm_ind {P : Tm F V → Prop} (hv : ∀ x, P (.var x))
    (ha : ∀ f args, (∀ t ∈ args, P t) → P (.app f args)) : ∀ t, P t
  | .var x => hv x
  | .app f args => ha f args fun t _ => tm_ind hv ha t

omit [DecidableEq F] in
private theorem substArgs_eq (σ : V → Pat F) :
    ∀ ts : List (Tm F V), Tm.substArgs σ ts = ts.map (Tm.subst σ)
  | [] => by simp [Tm.substArgs]
  | _ :: ts => by simp [Tm.substArgs, substArgs_eq σ ts]

omit [DecidableEq F] in
private theorem toPatArgs_eq : ∀ ts : List (Tm F V), Tm.toPatArgs ts = ts.map Tm.toPat
  | [] => by simp [Tm.toPatArgs]
  | _ :: ts => by simp [Tm.toPatArgs, toPatArgs_eq ts]

omit [DecidableEq F] in
private theorem varsArgs_eq : ∀ ts : List (Tm F V), Tm.varsArgs ts = ts.flatMap Tm.vars
  | [] => by simp [Tm.varsArgs]
  | _ :: ts => by simp [Tm.varsArgs, varsArgs_eq ts]

omit [DecidableEq F] in
private theorem tm_wfArgs_iff : ∀ ts : List (Tm F V), Tm.WFArgs ar ts ↔ ∀ t ∈ ts, t.WF ar
  | [] => by simp [Tm.WFArgs]
  | _ :: ts => by simp [Tm.WFArgs, tm_wfArgs_iff ts]

omit [DecidableEq F] in
private theorem subst_app (σ : V → Pat F) (f : F) (args : List (Tm F V)) :
    (Tm.app f args).subst σ = .app f (args.map (Tm.subst σ)) := by
  simp [Tm.subst, substArgs_eq]

omit [DecidableEq F] in
private theorem toPat_app (f : F) (args : List (Tm F V)) :
    (Tm.app f args).toPat = .app f (args.map Tm.toPat) := by
  simp [Tm.toPat, toPatArgs_eq]

omit [DecidableEq F] in
private theorem vars_app (f : F) (args : List (Tm F V)) :
    (Tm.app f args).vars = args.flatMap Tm.vars := by
  simp [Tm.vars, varsArgs_eq]

omit [DecidableEq F] in
private theorem mem_varPosArgs : ∀ (ts : List (Tm F V)) (k : ℕ) (a : V × Position),
    a ∈ Tm.varPosArgs ts k ↔
      ∃ j, ∃ h : j < ts.length, ∃ q, a.2 = (k + j) :: q ∧ (a.1, q) ∈ (ts[j]).varPos
  | [], _, _ => by simp [Tm.varPosArgs]
  | t :: ts, k, a => by
    rw [Tm.varPosArgs, List.mem_append, mem_varPosArgs ts (k + 1) a]
    constructor
    · rintro (h | ⟨j, hj, q, h1, h2⟩)
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
        exact ⟨0, by simp, b.2, by simp, by simpa using hb⟩
      · exact ⟨j + 1, by simpa using hj, q, by rw [h1]; congr 1; omega, by simpa using h2⟩
    · rintro ⟨j, hj, q, h1, h2⟩
      rcases j with _ | j
      · left
        exact List.mem_map.2 ⟨(a.1, q), by simpa using h2, by
          obtain ⟨a1, a2⟩ := a; simp_all⟩
      · right
        exact ⟨j, by simpa using hj, q, by rw [h1]; congr 1; omega, by simpa using h2⟩

omit [DecidableEq F] in
private theorem mem_varPos_app (f : F) (args : List (Tm F V)) (a : V × Position) :
    a ∈ (Tm.app f args).varPos ↔
      ∃ j, ∃ h : j < args.length, ∃ q, a.2 = (j + 1) :: q ∧ (a.1, q) ∈ (args[j]).varPos := by
  rw [Tm.varPos, mem_varPosArgs]
  simp only [Nat.add_comm 1]

/-! ## `replace` -/

omit [DecidableEq F] in
/-- `t[u]_p` has the head symbols of `t` at every position that is not below or equal to `p`. -/
private theorem headAt_replace_of_not_prefix {t u : Pat F} {p x : Position} (h : ¬ p <+: x) :
    headAt (replace t p u) x = headAt t x := by
  by_cases hx : x <+: p
  · obtain ⟨r, rfl⟩ := hx
    have hr : r ≠ [] := by rintro rfl; exact h (by simp)
    unfold headAt
    rw [at_replace_prefix_gen]
    cases t.at x <;> simp [hd_replace_ne_nil hr]
  · unfold headAt
    rw [at_replace_incomparable u p x t h hx]

omit [DecidableEq F] in
/-- `t[u]_p` agrees with `t` at positions incomparable with `p`. -/
private theorem at_replace_of_incomparable {t u : Pat F} {p x : Position} (h₁ : ¬ p <+: x)
    (h₂ : ¬ x <+: p) : (replace t p u).at x = t.at x :=
  at_replace_incomparable u p x t h₁ h₂

omit [DecidableEq F] in
/-- Below `p`, `t[u]_p` is `u`. -/
private theorem at_replace_append {t u : Pat F} {p : Position} (hp : p ∈ t.dom) (y : Position) :
    (replace t p u).at (p ++ y) = u.at y := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((Pat.mem_dom_iff t p).1 hp)
  have := at_replace_prefix_gen u [] p t
  rw [List.append_nil] at this
  rw [Pat.at_append, this, hv]
  simp [replace]

omit [DecidableEq F] in
/-- Above `p`, `t[u]_p` replaces in the subterm. -/
private theorem at_replace_prefix {t u v : Pat F} {q r : Position} (hq : t.at q = some v) :
    (replace t (q ++ r) u).at q = some (replace v r u) := by
  rw [at_replace_prefix_gen, hq]; rfl

omit [DecidableEq F] in
/-- `replace` preserves closedness. -/
private theorem replace_closed {t u : Pat F} {p : Position} (ht : t.Closed) (hu : u.Closed) :
    (replace t p u).Closed := by
  induction p generalizing t with
  | nil => simpa [replace] using hu
  | cons i p ih =>
    cases t with
    | omega => exact ht.elim
    | app f ts =>
      simp only [replace, Pat.Closed, closedArgs_iff] at ht ⊢
      intro w hw
      rcases mem_replaceArgs ts i p u w hw with hw | ⟨v, hv, rfl⟩
      · exact ht w hw
      · exact ih (ht v hv)

omit [DecidableEq F] in
/-- `replace` preserves the arities. -/
private theorem replace_wf {t u : Pat F} {p : Position} (ht : t.WF ar) (hu : u.WF ar) :
    (replace t p u).WF ar := by
  induction p generalizing t with
  | nil => simpa [replace] using hu
  | cons i p ih =>
    cases t with
    | omega => simp [replace, Pat.WF]
    | app f ts =>
      simp only [replace, Pat.WF, wfArgs_iff, length_replaceArgs] at ht ⊢
      refine ⟨ht.1, fun w hw => ?_⟩
      rcases mem_replaceArgs ts i p u w hw with hw | ⟨v, hv, rfl⟩
      · exact ht.2 w hw
      · exact ih (ht.2 v hv)

/-! ## Substitution and matching -/


omit [DecidableEq F] in
private theorem at_varPos_subst (l : Tm F V) (σ : V → Pat F) :
    ∀ a ∈ l.varPos, (l.subst σ).at a.2 = some (σ a.1) := by
  induction l using tm_ind with
  | hv x => intro a ha; simp [Tm.varPos] at ha; subst ha; simp [Tm.subst, Pat.at]
  | ha f args ih =>
    intro a ha
    obtain ⟨j, hj, q, h1, h2⟩ := (mem_varPos_app f args a).1 ha
    rw [h1, subst_app, at_app_cons, atArgs_succ, List.getElem?_map, List.getElem?_eq_getElem hj]
    simpa using ih _ (List.getElem_mem hj) _ h2

omit [DecidableEq F] in
private theorem varPos_map_fst (l : Tm F V) : l.varPos.map Prod.fst = l.vars := by
  induction l using tm_ind with
  | hv x => simp [Tm.varPos, Tm.vars]
  | ha f args ih =>
    rw [Tm.varPos, Tm.vars]
    suffices ∀ k, (Tm.varPosArgs args k).map Prod.fst = Tm.varsArgs args from this 1
    induction args with
    | nil => simp [Tm.varPosArgs, Tm.varsArgs]
    | cons t ts ih' =>
      intro k
      simp only [Tm.varPosArgs, Tm.varsArgs, List.map_append, List.map_map]
      rw [ih' (fun t ht => ih t (List.mem_cons_of_mem _ ht)), ← ih t List.mem_cons_self]
      rfl

omit [DecidableEq F] in
/-- An instance has the head symbols of the pattern. -/
private theorem toPat_matches_subst (l : Tm F V) (σ : V → Pat F) :
    l.toPat.Matches (l.subst σ) [] := by
  have key : ∀ (r : Position) (l : Tm F V) (l' : Pat F), l.toPat.at r = some l' → l' ≠ .omega →
      ((l.subst σ).at r).bind Pat.hd = l'.hd := by
    intro r
    induction r with
    | nil =>
      intro l l' h hne
      cases l with
      | var x => simp [Tm.toPat, Pat.at] at h; exact absurd h.symm hne
      | app f args =>
        simp only [toPat_app, Pat.at, Option.some.injEq] at h
        subst h
        simp [subst_app, Pat.at, Pat.hd]
    | cons i r ih =>
      intro l l' h hne
      cases l with
      | var x => simp [Tm.toPat, Pat.at] at h
      | app f args =>
        rw [toPat_app, at_app_cons] at h
        rw [subst_app, at_app_cons]
        rcases i with _ | j
        · simp [atArgs_zero] at h
        rw [atArgs_succ, List.getElem?_map] at h
        rw [atArgs_succ, List.getElem?_map]
        cases hj : args[j]? with
        | none => simp [hj] at h
        | some a =>
          simp only [hj, Option.map_some, Option.bind_some] at h ⊢
          exact ih a l' h hne
  intro r _ l' h hne
  simpa using key r l l' h hne

omit [DecidableEq F] in
/-- An instance is consistent with `π(ℓ)`. -/
private theorem consistent_subst (l : Tm F V) (σ : V → Pat F) : Consistent l (l.subst σ) := by
  intro a ha b hb hab
  rw [at_varPos_subst l σ a ha, at_varPos_subst l σ b hb, hab]

omit [DecidableEq F] in
/-- A linear term is consistent with every term. -/
private theorem consistent_of_linear {l : Tm F V} (hl : l.Linear) (u : Pat F) : Consistent l u := by
  intro a ha b hb hab
  have hn : (l.varPos.map Prod.fst).Nodup := by rw [varPos_map_fst]; exact hl
  rw [List.inj_on_of_nodup_map hn ha hb hab]

omit [DecidableEq F] in
/-- `ℓσ` only depends on `σ` on the variables of `ℓ`. -/
private theorem subst_congr {l : Tm F V} {σ τ : V → Pat F} (h : ∀ x ∈ l.vars, σ x = τ x) :
    l.subst σ = l.subst τ := by
  induction l using tm_ind with
  | hv x => simpa [Tm.subst, Tm.vars] using h
  | ha f args ih =>
    rw [subst_app, subst_app, Pat.app.injEq, List.map_inj_left]
    refine ⟨rfl, fun t ht => ?_⟩
    exact ih t ht fun x hx => h x (by rw [vars_app]; exact List.mem_flatMap.2 ⟨t, ht, hx⟩)

omit [DecidableEq F] in
/-- `ℓσ = ℓτ` determines `σ` on the variables of `ℓ`. -/
private theorem subst_inj {l : Tm F V} {σ τ : V → Pat F} (h : l.subst σ = l.subst τ) :
    ∀ x ∈ l.vars, σ x = τ x := by
  induction l using tm_ind with
  | hv x => simpa [Tm.subst, Tm.vars] using h
  | ha f args ih =>
    rw [subst_app, subst_app, Pat.app.injEq, List.map_inj_left] at h
    intro x hx
    rw [vars_app] at hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
    exact ih t ht (h.2 t ht) x hx

omit [DecidableEq F] in
/-- A closed instance substitutes closed terms for the variables. -/
private theorem closed_of_subst_closed {l : Tm F V} {σ : V → Pat F} (h : (l.subst σ).Closed) :
    ∀ x ∈ l.vars, (σ x).Closed := by
  induction l using tm_ind with
  | hv x => simpa [Tm.subst, Tm.vars] using h
  | ha f args ih =>
    rw [subst_app, Pat.Closed, closedArgs_iff] at h
    intro x hx
    rw [vars_app] at hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
    exact ih t ht (h _ (List.mem_map_of_mem ht)) x hx

omit [DecidableEq F] in
/-- An instance that respects the arities substitutes such terms for the variables. -/
private theorem wf_of_subst_wf {l : Tm F V} {σ : V → Pat F} (h : (l.subst σ).WF ar) :
    ∀ x ∈ l.vars, (σ x).WF ar := by
  induction l using tm_ind with
  | hv x => simpa [Tm.subst, Tm.vars] using h
  | ha f args ih =>
    rw [subst_app, Pat.WF, wfArgs_iff] at h
    intro x hx
    rw [vars_app] at hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
    exact ih t ht (h.2 _ (List.mem_map_of_mem ht)) x hx

omit [DecidableEq F] in
/-- Substituting closed terms gives a closed term. -/
private theorem subst_closed {r : Tm F V} {σ : V → Pat F} (h : ∀ x ∈ r.vars, (σ x).Closed) :
    (r.subst σ).Closed := by
  induction r using tm_ind with
  | hv x => simpa [Tm.subst, Tm.vars] using h
  | ha f args ih =>
    rw [subst_app, Pat.Closed, closedArgs_iff]
    intro w hw
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw
    exact ih t ht fun x hx => h x (by rw [vars_app]; exact List.mem_flatMap.2 ⟨t, ht, hx⟩)

omit [DecidableEq F] in
/-- Substituting terms that respect the arities into such a term gives such a term. -/
private theorem subst_wf {r : Tm F V} {σ : V → Pat F} (hr : r.WF ar)
    (h : ∀ x ∈ r.vars, (σ x).WF ar) : (r.subst σ).WF ar := by
  induction r using tm_ind with
  | hv x => simpa [Tm.subst, Tm.vars] using h
  | ha f args ih =>
    rw [Tm.WF, tm_wfArgs_iff] at hr
    rw [subst_app, Pat.WF, wfArgs_iff, List.length_map]
    refine ⟨hr.1, fun w hw => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw
    exact ih t ht (hr.2 t ht)
      fun x hx => h x (by rw [vars_app]; exact List.mem_flatMap.2 ⟨t, ht, hx⟩)


omit [DecidableEq F] in
private theorem matches_root {f : F} {ls : List (Pat F)} {u : Pat F}
    (h : (Pat.app f ls).Matches u []) : u.hd = some f := by
  have := h [] (by simp [Pat.mem_dom_iff, Pat.at]) (.app f ls) (by simp [Pat.at]) (by simp)
  simpa [Pat.at, Pat.hd] using this

omit [DecidableEq F] in
private theorem matches_arg {f g : F} {ls bs : List (Pat F)} (h : (Pat.app f ls).Matches (.app g bs) [])
    {j : ℕ} (hl : j < ls.length) (hb : j < bs.length) : (ls[j]).Matches (bs[j]) [] := by
  intro r _ l' hr hne
  have e : (Pat.app f ls).at ((j + 1) :: r) = some l' := by
    rw [at_app_cons, atArgs_succ, List.getElem?_eq_getElem hl]; simpa using hr
  have := h ((j + 1) :: r) (by rw [Pat.mem_dom_iff, e]; rfl) l' e hne
  rw [List.nil_append, at_app_cons, atArgs_succ, List.getElem?_eq_getElem hb] at this
  simpa using this

omit [DecidableEq F] in
/-- The shape of a well-formed term that pre-matches `app f args`. -/
private theorem matches_shape {f : F} {args : List (Tm F V)} {u : Pat F}
    (hl : (Tm.app f args).WF ar) (hu : u.WF ar) (h : (Tm.app f args).toPat.Matches u []) :
    ∃ bs, u = .app f bs ∧ bs.length = args.length := by
  rw [toPat_app] at h
  obtain ⟨bs, rfl, hb⟩ := Pat.shape hu (matches_root h)
  exact ⟨bs, rfl, hb.trans hl.1.symm⟩

omit [DecidableEq F] in
/-- A pre-match of a term that respects the arities has every variable position. -/
private theorem at_varPos_isSome (l : Tm F V) :
    ∀ u : Pat F, l.WF ar → u.WF ar → l.toPat.Matches u [] → ∀ a ∈ l.varPos, (u.at a.2).isSome := by
  induction l using tm_ind with
  | hv x => intro u _ _ _ a ha; simp [Tm.varPos] at ha; subst ha; simp [Pat.at]
  | ha f args ih =>
    intro u hl hu h a ha
    obtain ⟨bs, rfl, hb⟩ := matches_shape hl hu h
    obtain ⟨j, hj, q, h1, h2⟩ := (mem_varPos_app f args a).1 ha
    have hjb : j < bs.length := hb ▸ hj
    rw [h1, at_app_cons, atArgs_succ, List.getElem?_eq_getElem hjb]
    rw [Tm.WF, tm_wfArgs_iff] at hl
    rw [Pat.WF, wfArgs_iff] at hu
    rw [toPat_app] at h
    have hm := matches_arg h (by simpa using hj) hjb
    simp only [List.getElem_map] at hm
    simpa using ih _ (List.getElem_mem hj) _ (hl.2 _ (List.getElem_mem hj))
      (hu.2 _ (List.getElem_mem hjb)) hm _ h2

omit [DecidableEq F] in
/-- A pre-match of a term that respects the arities, with `σ` at every variable position, is the
instance by `σ`. -/
private theorem subst_eq_of_varPos (l : Tm F V) (σ : V → Pat F) :
    ∀ u : Pat F, l.WF ar → u.WF ar → l.toPat.Matches u [] →
      (∀ a ∈ l.varPos, u.at a.2 = some (σ a.1)) → l.subst σ = u := by
  induction l using tm_ind with
  | hv x =>
    intro u _ _ _ h
    simpa [Tm.subst, Pat.at] using (h (x, []) (by simp [Tm.varPos])).symm
  | ha f args ih =>
    intro u hl hu h hv
    obtain ⟨bs, rfl, hb⟩ := matches_shape hl hu h
    rw [Tm.WF, tm_wfArgs_iff] at hl
    rw [Pat.WF, wfArgs_iff] at hu
    rw [toPat_app] at h
    rw [subst_app, Pat.app.injEq]
    refine ⟨rfl, List.ext_getElem (by simp [hb]) fun j h₁ h₂ => ?_⟩
    have hj : j < args.length := by simpa using h₁
    have hm := matches_arg h (by simpa using hj) h₂
    simp only [List.getElem_map] at hm ⊢
    refine ih _ (List.getElem_mem hj) _ (hl.2 _ (List.getElem_mem hj))
      (hu.2 _ (List.getElem_mem h₂)) hm fun a ha => ?_
    have := hv (a.1, (j + 1) :: a.2) ((mem_varPos_app f args _).2 ⟨j, hj, a.2, rfl, ha⟩)
    rw [at_app_cons, atArgs_succ, List.getElem?_eq_getElem h₂] at this
    simpa using this

omit [DecidableEq F] in
/-- **Proposition 1** of [Bouwman2023], with the witness `matchSubst`: a term that respects the
arities, pre-matches `ℓ` and is consistent with `π(ℓ)` is the instance of `ℓ` by `matchSubst`. -/
private theorem subst_matchSubst [DecidableEq V] {l : Tm F V} {u : Pat F} (hl : l.WF ar)
    (hu : u.WF ar) (hpre : l.toPat.Matches u []) (hc : Consistent l u) :
    l.subst (l.matchSubst u) = u := by
  refine subst_eq_of_varPos l _ u hl hu hpre fun a ha => ?_
  obtain ⟨b, hb⟩ : ∃ b, l.varPos.find? (fun b => decide (b.1 = a.1)) = some b :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨a, ha, by simp⟩)
  have hbm := List.mem_of_find?_eq_some hb
  have hb1 : b.1 = a.1 := by simpa using List.find?_some hb
  have hs := at_varPos_isSome l u hl hu hpre a ha
  rw [Tm.matchSubst, hb, hc a ha b hbm hb1.symm]
  rw [hc a ha b hbm hb1.symm] at hs
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
  simp [hw]

omit [DecidableEq F] in
/-- Matching at a position is matching the subterm at that position at the root. -/
private theorem matches_at_iff {l t u : Pat F} {q : Position} (h : t.at q = some u) :
    l.Matches t q ↔ l.Matches u [] := by
  unfold Pat.Matches
  simp only [Pat.at_append, h, Option.bind_some, List.nil_append]

/-! ## Rewriting -/

omit [DecidableEq F] in
/-- A rewrite step of a well-formed system keeps ground terms ground. -/
private theorem rewritesAt_ground {R : ι → Rule F V} (hR : ∀ i, (R i).WF ar) {t t' : Pat F}
    {i : ι} {p : Position} (ht : t.Closed ∧ t.WF ar) (h : RewritesAt R t i p t') :
    t'.Closed ∧ t'.WF ar := by
  obtain ⟨σ, hat, -, rfl⟩ := h
  obtain ⟨-, -, hrw, hrv⟩ := hR i
  have hc := closed_of_subst_closed (Pat.at_closed t p _ ht.1 hat)
  have hw := wf_of_subst_wf (Pat.at_wf t p _ ht.2 hat)
  exact ⟨replace_closed ht.1 (subst_closed fun x hx => hc x (hrv x hx)),
    replace_wf ht.2 (subst_wf hrw fun x hx => hw x (hrv x hx))⟩

omit [DecidableEq F] in
/-- Rewriting keeps ground terms ground. -/
private theorem steps_ground {R : ι → Rule F V} (hR : ∀ i, (R i).WF ar) {t t' : Pat F}
    (ht : t.Closed ∧ t.WF ar) (h : Steps R t t') : t'.Closed ∧ t'.WF ar := by
  induction h with
  | refl => exact ht
  | tail _ hs ih => obtain ⟨i, p, h⟩ := hs; exact rewritesAt_ground hR ih h

omit [DecidableEq F] in
/-- `contract` performs the rewrite step of a pre-match that passes its check. -/
private theorem rewritesAt_contract [DecidableEq V] {R : ι → Rule F V} {i : ι}
    (hR : (R i).WF ar) {t u : Pat F} {p : Position} (hu : t.at p = some u) (hw : u.WF ar)
    (hpre : (R i).lhs.toPat.Matches u []) (hc : Consistent (R i).lhs u)
    (hh : (R i).holds u = true) : RewritesAt R t i p (contract R t i p) := by
  have he := subst_matchSubst hR.2.1 hw hpre hc
  refine ⟨(R i).lhs.matchSubst u, by rw [he, hu], by rw [he, hh], ?_⟩
  simp [contract, hu]

omit [DecidableEq F] in
/-- A rewrite step is at a pre-match that passes its check. -/
private theorem check_of_rewritesAt {R : ι → Rule F V} {t t' : Pat F} {i : ι} {p : Position}
    (h : RewritesAt R t i p t') : ∃ u, t.at p = some u ∧ (R i).lhs.toPat.Matches u [] ∧
      Consistent (R i).lhs u ∧ (R i).holds u = true := by
  obtain ⟨σ, hat, hh, -⟩ := h
  exact ⟨_, hat, toPat_matches_subst _ σ, consistent_subst _ σ, hh⟩


omit [DecidableEq F] in
/-- The variable positions of `ℓ` are the `ω` positions of `π(ℓ)`. -/
private theorem toPat_at_omega_iff : ∀ (r : Position) (l : Tm F V),
    l.toPat.at r = some .omega ↔ ∃ x, (x, r) ∈ l.varPos
  | [], .var x => by simp [Tm.toPat, Pat.at, Tm.varPos]
  | [], .app f args => by
    simp only [toPat_app, Pat.at, Option.some.injEq, reduceCtorEq, false_iff, not_exists]
    intro x hx
    obtain ⟨j, -, q, h, -⟩ := (mem_varPos_app f args _).1 hx
    simp at h
  | _ :: _, .var x => by simp [Tm.toPat, Pat.at, Tm.varPos]
  | i :: r, .app f args => by
    rw [toPat_app, at_app_cons]
    rcases i with _ | j
    · rw [atArgs_zero]
      simp only [reduceCtorEq, false_iff, not_exists]
      intro x hx
      obtain ⟨j, -, q, h, -⟩ := (mem_varPos_app f args _).1 hx
      simp at h
    · rw [atArgs_succ, List.getElem?_map]
      constructor
      · intro h
        cases hj : args[j]? with
        | none => simp [hj] at h
        | some a =>
          obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
          simp only [hj, Option.map_some, Option.bind_some] at h
          obtain ⟨x, hx⟩ := (toPat_at_omega_iff r _).1 h
          exact ⟨x, (mem_varPos_app f args _).2 ⟨j, hj', r, rfl, hx⟩⟩
      · rintro ⟨x, hx⟩
        obtain ⟨k, hk, q, h, hq⟩ := (mem_varPos_app f args _).1 hx
        simp only [List.cons.injEq, Nat.add_right_cancel_iff] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [List.getElem?_eq_getElem hk]
        simpa using (toPat_at_omega_iff _ _).2 ⟨x, hq⟩

omit [DecidableEq F] in
/-- A position carries one variable. -/
private theorem varPos_unique (l : Tm F V) :
    ∀ x y r, (x, r) ∈ l.varPos → (y, r) ∈ l.varPos → x = y := by
  induction l using tm_ind with
  | hv z => intro x y r hx hy; simp [Tm.varPos] at hx hy; rw [hx.1, hy.1]
  | ha f args ih =>
    intro x y r hx hy
    obtain ⟨j, hj, q, h1, h2⟩ := (mem_varPos_app f args _).1 hx
    obtain ⟨k, hk, q', h1', h2'⟩ := (mem_varPos_app f args _).1 hy
    simp only at h1 h1' h2 h2'
    rw [h1] at h1'
    simp only [List.cons.injEq, Nat.add_right_cancel_iff] at h1'
    obtain ⟨rfl, rfl⟩ := h1'
    exact ih _ (List.getElem_mem hj) x y q h2 h2'

omit [DecidableEq F] in
/-- Below a pre-match that respects the arities, a position of the term that is not a non-variable
position of `ℓ` is at or below a variable position of `ℓ`. -/
private theorem var_prefix : ∀ (r : Position) (l : Tm F V) (v : Pat F), l.WF ar → v.WF ar →
    l.toPat.Matches v [] → (v.at r).isSome → (∀ l', l.toPat.at r = some l' → l' = .omega) →
    ∃ r₀, r₀ <+: r ∧ l.toPat.at r₀ = some .omega
  | [], l, _, _, _, _, _, h => ⟨[], List.prefix_refl _, by simpa [Pat.at] using h l.toPat⟩
  | _ :: _, .var _, _, _, _, _, _, _ => ⟨[], List.nil_prefix, by simp [Tm.toPat, Pat.at]⟩
  | i :: r, .app f args, v, hl, hv, hm, hs, h => by
    obtain ⟨bs, rfl, hb⟩ := matches_shape hl hv hm
    rw [at_app_cons] at hs
    rcases i with _ | j
    · simp [atArgs_zero] at hs
    rw [atArgs_succ] at hs
    have hjb : j < bs.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hs
      simp at hs
    have hj : j < args.length := hb ▸ hjb
    rw [List.getElem?_eq_getElem hjb] at hs
    rw [Tm.WF, tm_wfArgs_iff] at hl
    rw [Pat.WF, wfArgs_iff] at hv
    have e : ∀ r', (Tm.app f args).toPat.at ((j + 1) :: r') = (args[j]).toPat.at r' := by
      intro r'
      rw [toPat_app, at_app_cons, atArgs_succ, List.getElem?_map, List.getElem?_eq_getElem hj]
      rfl
    have hm' := matches_arg (by rw [toPat_app] at hm; exact hm) (by simpa using hj) hjb
    simp only [List.getElem_map] at hm'
    obtain ⟨r₀, hr₀, h₀⟩ := var_prefix r _ _ (hl.2 _ (List.getElem_mem hj))
      (hv.2 _ (List.getElem_mem hjb)) hm' (by simpa using hs) fun l' hl' => h l' (by rw [e]; exact hl')
    exact ⟨(j + 1) :: r₀, List.cons_prefix_cons.2 ⟨rfl, hr₀⟩, by rw [e]; exact h₀⟩

omit [DecidableEq F] in
/-- `ω` positions of a pattern are leaves. -/
private theorem omega_leaf {l : Pat F} {a b : Position} (ha : l.at a = some .omega)
    (hb : l.at b = some .omega) (h : a <+: b) : a = b := by
  obtain ⟨c, rfl⟩ := h
  rw [Pat.at_append, ha] at hb
  cases c with
  | nil => simp
  | cons _ _ => simp [Pat.at] at hb

private theorem two_le_length {α : Type} {L : List α} {a b : α} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) : 2 ≤ L.length := by
  match L, ha, hb with
  | [_], ha, hb => simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _, _, _ => simp

/-- The check of a pre-match does not change when the term is rewritten at a position `p` that is
not at or above the pre-match, not a non-variable position of its pattern, and not below a position
of a sensitive variable (`sensitive`, the positions the check depends on). -/
private theorem check_stable [DecidableEq V] {R : ι → Rule F V} {i : ι} (hR : (R i).WF ar) {t u : Pat F}
    {p q : Position} (ht : t.WF ar) (hp : p ∈ t.dom) (_hu : u.WF ar)
    (hpre : (R i).lhs.toPat.Matches t q) (hq : ¬ p <+: q)
    (hin : ∀ r l', (R i).lhs.toPat.at r = some l' → l' ≠ .omega → q ++ r ≠ p)
    (hs : ¬ ∃ q' ∈ sensitive (R i), q ++ q' <+: p) :
    (∃ v, (replace t p u).at q = some v ∧ Consistent (R i).lhs v ∧ (R i).holds v = true) ↔
      (∃ v, t.at q = some v ∧ Consistent (R i).lhs v ∧ (R i).holds v = true) := by
  by_cases hqp : q <+: p
  swap
  · rw [at_replace_of_incomparable hq hqp]
  obtain ⟨r, rfl⟩ := hqp
  have hr : r ≠ [] := by rintro rfl; exact hq (by simp)
  have hpd := (Pat.mem_dom_iff t _).1 hp
  rw [Pat.at_append] at hpd
  obtain ⟨v, hv⟩ : ∃ v, t.at q = some v := by
    cases h : t.at q with
    | none => simp [h] at hpd
    | some v => exact ⟨v, rfl⟩
  rw [hv, Option.bind_some] at hpd
  rw [at_replace_prefix hv, hv]
  simp only [Option.some.injEq, exists_eq_left']
  have hlw := hR.2.1
  have hvw := Pat.at_wf t q v ht hv
  have hm := (matches_at_iff hv).1 hpre
  obtain ⟨r₀, hr₀, hom⟩ := var_prefix r _ v hlw hvw hm hpd fun l' hl' => by
    by_contra hne; exact hin r l' hl' hne rfl
  obtain ⟨x, hx⟩ := (toPat_at_omega_iff r₀ _).1 hom
  have hns : ¬ ((R i).cond.isSome ||
      decide (2 ≤ ((R i).lhs.varPos.filter fun b => decide (b.1 = x)).length)) = true := by
    intro hc
    exact hs ⟨r₀, List.mem_map.2 ⟨(x, r₀), List.mem_filter.2 ⟨hx, hc⟩, rfl⟩,
      (List.prefix_append_right_inj q).2 hr₀⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hns
  obtain ⟨hcond, hcount⟩ := hns
  have hhold : ∀ w, (R i).holds w = true := fun w => by
    unfold Rule.holds
    cases hcd : (R i).cond with
    | none => rfl
    | some c => simp [hcd] at hcond
  simp only [hhold, and_true]
  -- The positions of the other variables are not changed.
  have key : ∀ a ∈ (R i).lhs.varPos, a.1 ≠ x → (replace v r u).at a.2 = v.at a.2 := by
    intro a ha hax
    have hne : a.2 ≠ r₀ := by
      intro e
      exact hax (varPos_unique _ a.1 x r₀ (e ▸ ha) hx)
    have hao := (toPat_at_omega_iff a.2 _).2 ⟨a.1, ha⟩
    apply at_replace_of_incomparable
    · intro h
      exact hne (omega_leaf hom hao (hr₀.trans h)).symm
    · intro h
      rcases List.prefix_or_prefix_of_prefix h hr₀ with h' | h'
      · exact hne (omega_leaf hao hom h')
      · exact hne (omega_leaf hom hao h').symm
  have other : ∀ a ∈ (R i).lhs.varPos, ∀ b ∈ (R i).lhs.varPos, a.1 = b.1 → a ≠ b → a.1 ≠ x := by
    intro a ha b hb hab hne hax
    exact hcount (two_le_length (List.mem_filter.2 ⟨ha, by simp [hax]⟩)
      (List.mem_filter.2 ⟨hb, by simp [← hab, hax]⟩) hne)
  constructor
  · intro hc a ha b hb hab
    by_cases hne : a = b
    · rw [hne]
    have h1 := other a ha b hb hab hne
    rw [← key a ha h1, ← key b hb (hab ▸ h1)]
    exact hc a ha b hb hab
  · intro hc a ha b hb hab
    by_cases hne : a = b
    · rw [hne]
    have h1 := other a ha b hb hab hne
    rw [key a ha h1, key b hb (hab ▸ h1)]
    exact hc a ha b hb hab

end MercLib.Sabre
