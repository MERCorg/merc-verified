module

public import MercLib.Theory.Rewriting.SetAutomatonPartition
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonBase_Proofs
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonInv_Proofs
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonNode_Proofs
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonEval_Proofs

/-! Machine-generated; may be freely edited or regenerated (see AGENTS.md).

The shape of the evaluation tree of a term, as the rewrite procedures of [Bouwman2023] need it, on
top of the proof of Theorem 1 of [Erkens2021] in `SetAutomatonEval_Proofs` (its `Path`, `Child`,
`W` and `Hyp`). `φ(n) = n.pos ++ L n.state` is the position a node inspects.

- Paths are acyclic (`path_antisymm`), and a node inspecting `p` is an ancestor of every node that
  inspects a position below `p` (`path_of_prefix`).
- **Goal tracking** (`goal_tracking`): a node that announces `ℓ@q` descends from the nodes that
  inspect the non-variable positions of `ℓ` at `q`. It follows that a match is announced by a single
  node (used for the `⋃`-calculation in the proof of Lemma 2 of [Bouwman2023]), and that a rewrite at
  a non-variable position of a match prunes the node that announced it. -/

namespace MercLib.SetAutomaton

variable {F : Type} [DecidableEq F] {ar : F → ℕ} {Ls : Finset (Pat F)} {L : State F → Position}
  {t : Pat F}
  {R : Position → F → Goal F → Goal F → Prop} [∀ l f, DecidableRel (R l f)]

/-- A node is reachable from the root. -/
private theorem path_root {n : Config F} (h : NodeBy R ar Ls L t n) :
    Path R ar Ls L t ⟨initial Ls, []⟩ n :=
  path_of_node h

/-- Every position of `t` is inspected by a node. -/
private theorem inspector_exists (H : Hyp R ar Ls L t) {p : Position} (hp : p ∈ t.dom) :
    ∃ n, NodeBy R ar Ls L t n ∧ n.pos ++ L n.state = p :=
  (inspects_once H).surjOn hp

/-- Two nodes that inspect the same position are equal (Corollary 4 of [Erkens2021]). -/
private theorem inspector_unique (H : Hyp R ar Ls L t) {n m : Config F}
    (hn : NodeBy R ar Ls L t n) (hm : NodeBy R ar Ls L t m) (e : n.pos ++ L n.state = m.pos ++ L m.state) :
    n = m :=
  (inspects_once H).injOn hn hm e

/-- The inspected position of a node is in its work set, so work sets are non-empty. -/
private theorem phi_mem_W' (H : Hyp R ar Ls L t) {n : Config F}
    (hn : NodeBy R ar Ls L t n) : n.pos ++ L n.state ∈ W t n := by
  obtain ⟨f, A⟩ := exists_head H hn
  exact phi_mem_W A

/-- The work set shrinks along a path. -/
private theorem W_path (H : Hyp R ar Ls L t) {n m : Config F}
    (hn : NodeBy R ar Ls L t n) (h : Path R ar Ls L t n m) : W t m ⊆ W t n :=
  path_W H hn h

/-- Paths are acyclic. -/
private theorem path_antisymm (H : Hyp R ar Ls L t) {a b : Config F}
    (ha : NodeBy R ar Ls L t a) (h₁ : Path R ar Ls L t a b) (h₂ : Path R ar Ls L t b a) : a = b := by
  rcases Relation.ReflTransGen.cases_head h₁ with e | ⟨c, hc, p⟩
  · exact e
  · exfalso
    obtain ⟨f, A⟩ := exists_head H ha
    have hcn := node_child ha hc
    have hsub : W t a ⊆ W t c :=
      (path_W H (path_node hcn p) h₂).trans (path_W H hcn p)
    have := Set.ncard_le_ncard hsub (W_finite c)
    have := ncard_child_lt A hc
    omega

/-- A node is not its own child. -/
private theorem child_ne (H : Hyp R ar Ls L t) {a c : Config F}
    (ha : NodeBy R ar Ls L t a) (h : Child R ar Ls L t a c) : a ≠ c := by
  rintro rfl
  obtain ⟨f, A⟩ := exists_head H ha
  exact lt_irrefl _ (ncard_child_lt A h)

/-- Two children of a node whose work sets meet are equal (Lemma 3.2 of [Erkens2021]). -/
private theorem child_eq_of_W (H : Hyp R ar Ls L t) {a c₁ c₂ : Config F}
    (ha : NodeBy R ar Ls L t a) (h₁ : Child R ar Ls L t a c₁) (h₂ : Child R ar Ls L t a c₂)
    {x : Position} (hx₁ : x ∈ W t c₁) (hx₂ : x ∈ W t c₂) : c₁ = c₂ := by
  by_contra hne
  obtain ⟨f, A⟩ := exists_head H ha
  exact children_disjoint A h₁ h₂ hne hx₁ hx₂

/-- A child of a node is a child in the evaluation tree: the head symbol at the inspected position,
and a transition. -/
private theorem child_iff {a c : Config F} :
    Child R ar Ls L t a c ↔ ∃ f, headAt t (a.pos ++ L a.state) = some f ∧
      c ∈ (deltaBy R ar Ls a.state (L a.state) f).image fun n => ⟨n.state, a.pos ++ n.pos⟩ := by
  constructor
  · rintro ⟨f, s', p', hf, hd, rfl⟩
    exact ⟨f, hf, Finset.mem_image.2 ⟨⟨s', p'⟩, hd, rfl⟩⟩
  · rintro ⟨f, hf, hc⟩
    obtain ⟨⟨s', p'⟩, hd, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨f, s', p', hf, hd, rfl⟩

/-- A node inspecting `p` is an ancestor of every node that inspects a position below `p`. -/
private theorem path_of_prefix (H : Hyp R ar Ls L t) {n m : Config F}
    (hn : NodeBy R ar Ls L t n) (hm : NodeBy R ar Ls L t m)
    (h : n.pos ++ L n.state <+: m.pos ++ L m.state) : Path R ar Ls L t n m := by
  obtain ⟨f, A⟩ := exists_head H hn
  obtain ⟨g, hg, d, hd, hdl⟩ := A.lab
  obtain ⟨y, hy⟩ := h
  have hW : m.pos ++ L m.state ∈ W t n := by
    obtain ⟨fm, Am⟩ := exists_head H hm
    exact ⟨(phi_mem_W Am).1, g, hg, d, hd, y, by rw [← hy, hdl]⟩
  obtain ⟨m', p, e⟩ := phi_surjective H _ n le_rfl hn _ hW
  have := inspector_unique H (path_node hn p) hm e
  subst this
  exact p

/-- A node announces only matches that end at its inspected position: the announced pattern `ℓ@q`
has a non-variable position `r` with `q.r = φ(n)`. -/
private theorem eta_inspects (H : Hyp R ar Ls L t) {m : Config F} {f : F} {a : At F}
    (hm : NodeBy R ar Ls L t m) (_hf : headAt t (m.pos ++ L m.state) = some f)
    (ha : a ∈ eta ar m.state (L m.state) f) :
    ∃ r l', a.pat.at r = some l' ∧ l' ≠ .omega ∧ m.pos ++ L m.state = m.pos ++ a.pos ++ r := by
  obtain ⟨f', A⟩ := exists_head H hm
  obtain ⟨g, hg, e1, rfl⟩ := mem_eta.1 ha
  have ha0 : (⟨shallow ar f, L m.state⟩ : At F) ∈ g.obligations := by rw [e1]; exact Finset.mem_singleton_self _
  obtain ⟨-, -, goals⟩ := A.I.goals g hg
  obtain ⟨r, e, hat, hne⟩ := goals _ ha0
  exact ⟨r, _, hat, hne, by rw [List.append_assoc, ← e]⟩

/-- The invariant of goal tracking: every non-variable position of the pattern of a goal is pending
in its obligations, or inspected by an ancestor. -/
private theorem track_node (H : Hyp R ar Ls L t) {c : Config F}
    (hc : NodeBy R ar Ls L t c) : ∀ g ∈ c.state, ∀ r l', g.announcement.pat.at r = some l' → l' ≠ .omega →
      (∃ b ∈ g.obligations, b.pos <+: g.announcement.pos ++ r) ∨
        ∃ n, NodeBy R ar Ls L t n ∧ n.pos ++ L n.state = c.pos ++ (g.announcement.pos ++ r) ∧ Path R ar Ls L t n c := by
  induction hc with
  | root =>
    intro g hg r l' _ _
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hg
    exact Or.inl ⟨_, Finset.mem_singleton_self _, by simp⟩
  | @step s s' p p' f hn hf hd ih =>
    have hch : Child R ar Ls L t ⟨s, p⟩ ⟨s', p ++ p'⟩ := ⟨f, s', p', hf, hd, rfl⟩
    obtain ⟨f', A⟩ := exists_head H hn
    have ef : f' = f := Option.some.inj (A.hf.symm.trans hf)
    subst ef
    have GX : GInv Ls (deriv ar Ls s (L s) f') := A.GX
    have hQ : QOk (R (L s) f') := A.hQ
    have hX : ∀ h ∈ deriv ar Ls s (L s) f', ∀ r l', h.announcement.pat.at r = some l' → l' ≠ .omega →
        (∃ b ∈ h.obligations, b.pos <+: h.announcement.pos ++ r) ∨
          ∃ n, NodeBy R ar Ls L t n ∧ n.pos ++ L n.state = p ++ (h.announcement.pos ++ r) ∧
            Path R ar Ls L t n ⟨s, p⟩ := by
      intro h hh r l' hat hne
      rcases mem_deriv.1 hh with ⟨hs, -⟩ | ⟨g₀, hs, ⟨b, hb, hbl, hbf⟩, rfl, -⟩ |
          ⟨q, -, i, -, -, rfl⟩
      · exact ih h hs r l' hat hne
      · rcases ih g₀ hs r l' hat hne with ⟨a, ha, hp⟩ | hn'
        swap
        · exact Or.inr hn'
        by_cases hal : a.pos = L s
        swap
        · exact Or.inl ⟨a, mem_reduce.2 (Or.inl ⟨ha, hal⟩), hp⟩
        obtain ⟨-, hLm, hgoals⟩ := A.I.goals g₀ hs
        obtain ⟨ra, ea, hata, -⟩ := hgoals a ha
        obtain ⟨rb, eb, hatb, -⟩ := hgoals b hb
        have hrr : ra = rb := by
          have : g₀.announcement.pos ++ ra = g₀.announcement.pos ++ rb := by rw [← ea, ← eb, hal, hbl]
          exact List.append_cancel_left this
        subst hrr
        have hab : a.pat = b.pat := by
          rw [hata] at hatb; exact Option.some.inj hatb
        rw [ea] at hp
        obtain ⟨x, rfl⟩ := (List.prefix_append_right_inj _).1 hp
        rw [Pat.at_append, hata] at hat
        replace hat : a.pat.at x = some l' := hat
        have hel : g₀.announcement.pos ++ ra = L s := by rw [← ea, hal]
        cases x with
        | nil =>
          refine Or.inr ⟨⟨s, p⟩, hn, ?_, .refl⟩
          show p ++ L s = p ++ (g₀.announcement.pos ++ (ra ++ []))
          rw [List.append_nil, hel]
        | cons i x =>
          refine Or.inl ?_
          rw [hab, show i :: x = [i] ++ x from rfl, Pat.at_append] at hat
          obtain ⟨u, hu, hux⟩ := Option.bind_eq_some_iff.1 hat
          have hbw : b.pat.WF ar := Pat.at_wf _ _ _ (H.hLs _ hLm).2 hatb
          obtain ⟨args, hba, hlen⟩ := Pat.shape hbw hbf
          have hb' : Pat.atArgs args i [] = some u := by
            rw [hba] at hu; simpa [Pat.at] using hu
          obtain ⟨h1, h2⟩ := Pat.atArgs_bounds _ _ _ _ hb'
          have hune : u ≠ .omega := by
            rintro rfl
            cases x with
            | nil => simp only [Pat.at, Option.some.injEq] at hux; exact hne hux.symm
            | cons _ _ => simp [Pat.at] at hux
          refine ⟨⟨u, L s ++ [i]⟩, mem_reduce.2 (Or.inr ⟨b, hb, hbl, i, h1, by omega, u, hu, hune,
            rfl⟩), ?_⟩
          refine ⟨x, ?_⟩
          show L s ++ [i] ++ x = g₀.announcement.pos ++ (ra ++ i :: x)
          rw [← hel]; simp
      · exact Or.inl ⟨_, Finset.mem_singleton_self _, by simp⟩
    obtain ⟨g₀, hg₀, rfl, rfl⟩ := mem_delta.1 hd
    set K := classOfBy (R (L s) f') (deriv ar Ls s (L s) f') g₀ with hK
    intro g hg r l' hat hne
    obtain ⟨h, hh, rfl⟩ := mem_lift.1 hg
    have hma : gcpOf K <+: h.announcement.pos := (hQ.gcp GX hg₀).2 h hh
    rcases hX h (classOf_subset hg₀ hh) r l' hat hne with ⟨a, ha, hp⟩ | ⟨n, hn', e, pa⟩
    · refine Or.inl ⟨_, Finset.mem_image.2 ⟨a, ha, rfl⟩, ?_⟩
      show shorten (gcpOf K) a.pos <+: shorten (gcpOf K) h.announcement.pos ++ r
      rw [← shorten_append hma]
      exact (shorten_prefix (class_prefix hQ GX hg₀ hh ha)
        (hma.trans (List.prefix_append _ _))).2 hp
    · refine Or.inr ⟨n, hn', ?_, pa.tail hch⟩
      show _ = (p ++ gcpOf K) ++ (shorten (gcpOf K) h.announcement.pos ++ r)
      rw [e, List.append_assoc, ← List.append_assoc (gcpOf K), shorten_app hma]

/-- **Goal tracking.** A node that announces `ℓ@q` descends from the node that inspects `q.r`, for
every non-variable position `r` of `ℓ`. Proved by induction along the path from the root, with the
invariant that, for every goal of a node with announcement `ℓ@q` and every non-variable position `r`
of `ℓ` that is not pending in the obligations of the goal, `q.r` is inspected by an ancestor (this
refines `NInv.sound`). -/
private theorem goal_tracking (H : Hyp R ar Ls L t) {m : Config F} {f : F} {a : At F}
    (hm : NodeBy R ar Ls L t m) (hf : headAt t (m.pos ++ L m.state) = some f)
    (ha : a ∈ eta ar m.state (L m.state) f) {r : Position} {l' : Pat F} (hr : a.pat.at r = some l')
    (hne : l' ≠ .omega) :
    ∃ n, NodeBy R ar Ls L t n ∧ n.pos ++ L n.state = m.pos ++ a.pos ++ r ∧ Path R ar Ls L t n m := by
  obtain ⟨f', A⟩ := exists_head H hm
  have ef : f' = f := Option.some.inj (A.hf.symm.trans hf)
  subst ef
  obtain ⟨g, hg, e1, rfl⟩ := mem_eta.1 ha
  rcases track_node H hm g hg r l' hr hne with ⟨b, hb, hp⟩ | ⟨n, hn, e, pa⟩
  · rw [e1, Finset.mem_singleton] at hb
    subst hb
    have ha0 : (⟨shallow ar f', L m.state⟩ : At F) ∈ g.obligations := by
      rw [e1]; exact Finset.mem_singleton_self _
    obtain ⟨-, -, goals⟩ := A.I.goals g hg
    obtain ⟨r₀, e₀, hat₀, -⟩ := goals _ ha0
    replace e₀ : L m.state = g.announcement.pos ++ r₀ := e₀
    rw [e₀] at hp
    obtain ⟨x, rfl⟩ := (List.prefix_append_right_inj _).1 hp
    rw [Pat.at_append, hat₀] at hr
    replace hr : (shallow ar f').at x = some l' := hr
    cases x with
    | nil => exact ⟨m, hm, by rw [e₀]; simp, .refl⟩
    | cons i x =>
      exact absurd (Pat.atArgs_replicate _ _ _ _ (by simpa [shallow, Pat.at] using hr)) hne
  · exact ⟨n, hn, by rw [e]; simp, pa⟩

/-- A match is announced by a single node. -/
private theorem announcer_unique (H : Hyp R ar Ls L t) {m₁ m₂ : Config F} {f₁ f₂ : F}
    {a₁ a₂ : At F} (hm₁ : NodeBy R ar Ls L t m₁) (hm₂ : NodeBy R ar Ls L t m₂)
    (hf₁ : headAt t (m₁.pos ++ L m₁.state) = some f₁) (hf₂ : headAt t (m₂.pos ++ L m₂.state) = some f₂)
    (ha₁ : a₁ ∈ eta ar m₁.state (L m₁.state) f₁) (ha₂ : a₂ ∈ eta ar m₂.state (L m₂.state) f₂)
    (e₁ : a₁.pat = a₂.pat) (e₂ : m₁.pos ++ a₁.pos = m₂.pos ++ a₂.pos) : m₁ = m₂ := by
  obtain ⟨r₁, l₁, hr₁, hl₁, e₁'⟩ := eta_inspects H hm₁ hf₁ ha₁
  obtain ⟨r₂, l₂, hr₂, hl₂, e₂'⟩ := eta_inspects H hm₂ hf₂ ha₂
  obtain ⟨n₁, hn₁, en₁, p₁⟩ := goal_tracking H hm₂ hf₂ ha₂ (e₁ ▸ hr₁) hl₁
  obtain ⟨n₂, hn₂, en₂, p₂⟩ := goal_tracking H hm₁ hf₁ ha₁ (e₁ ▸ hr₂ : a₁.pat.at r₂ = _) hl₂
  have h₁ : n₁ = m₁ := inspector_unique H hn₁ hm₁ (by rw [en₁, e₁', ← e₂])
  have h₂ : n₂ = m₂ := inspector_unique H hn₂ hm₂ (by rw [en₂, e₂', e₂])
  subst h₁ h₂
  exact path_antisymm H hn₁ p₁ p₂

end MercLib.SetAutomaton
