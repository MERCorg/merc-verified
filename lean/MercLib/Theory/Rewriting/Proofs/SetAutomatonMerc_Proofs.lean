module

public import MercLib.Theory.Rewriting.SetAutomatonMerc
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonBase_Proofs
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonInv_Proofs
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonEval_Proofs
import MercLib.Theory.Rewriting.Proofs.SetAutomaton_Proofs

/-! Machine-generated; may be freely edited or regenerated (see AGENTS.md).

The headline theorems of `MercLib.Theory.Rewriting.SetAutomatonMerc`. The ranked and open-term
claims are corollaries of the paper's correctness theorem (and of `partitionTheorems` for merc's
partition) through the translations `Pat.rank` and `Pat.fill`. -/

namespace MercLib.SetAutomaton

namespace Pat

/-! ### `rank` -/

section Rank

variable {N : Type}

mutual

private theorem at_rank : ∀ (t : Pat N) (r : Position), (rank t).at r = (t.at r).map rank
  | _, [] => by simp [Pat.at]
  | .omega, _ :: _ => by simp [rank, Pat.at]
  | .app _ args, i :: r => by simpa [rank, Pat.at] using atArgs_rank args i r

private theorem atArgs_rank : ∀ (ts : List (Pat N)) (i : ℕ) (r : Position),
    atArgs (rankArgs ts) i r = (atArgs ts i r).map rank
  | [], _, _ => by simp [rankArgs, atArgs]
  | _ :: _, 0, _ => by simp [rankArgs, atArgs]
  | t :: _, 1, r => by simpa [rankArgs, atArgs] using at_rank t r
  | _ :: ts, i + 2, r => by simpa [rankArgs, atArgs] using atArgs_rank ts (i + 1) r

end

private theorem length_rankArgs : ∀ ts : List (Pat N), (rankArgs ts).length = ts.length
  | [] => by simp [rankArgs]
  | _ :: ts => by simp [rankArgs, length_rankArgs ts]

mutual

private theorem wf_rank : ∀ t : Pat N, (rank t).WF Prod.snd
  | .omega => by simp [rank, WF]
  | .app _ args => by
    simp only [rank, WF]
    exact ⟨length_rankArgs args, wfArgs_rank args⟩

private theorem wfArgs_rank : ∀ ts : List (Pat N), WFArgs Prod.snd (rankArgs ts)
  | [] => by simp [rankArgs, WFArgs]
  | t :: ts => by
    simp only [rankArgs, WFArgs]
    exact ⟨wf_rank t, wfArgs_rank ts⟩

end

mutual

private theorem closed_rank : ∀ t : Pat N, (rank t).Closed ↔ t.Closed
  | .omega => by simp [rank, Closed]
  | .app _ args => by
    simp only [rank, Closed]
    exact closedArgs_rank args

private theorem closedArgs_rank : ∀ ts : List (Pat N), ClosedArgs (rankArgs ts) ↔ ClosedArgs ts
  | [] => by simp [rankArgs, ClosedArgs]
  | t :: ts => by
    simp only [rankArgs, ClosedArgs]
    rw [closed_rank t, closedArgs_rank ts]

end

private theorem hd_rank (x : Pat N) : (rank x).hd = x.hdAr := by
  cases x <;> simp [rank, hd, hdAr]

private theorem rank_eq_omega {x : Pat N} : rank x = .omega ↔ x = .omega := by
  cases x <;> simp [rank]

private theorem dom_rank (t : Pat N) : (rank t).dom = t.dom := by
  ext r
  rw [mem_dom_iff, mem_dom_iff, at_rank]
  simp

private theorem matches_rank (l t : Pat N) (p : Position) :
    (rank l).Matches (rank t) p ↔ l.MatchesArity t p := by
  simp only [Pat.Matches, MatchesArity, dom_rank, at_rank]
  refine forall_congr' fun p' => imp_congr_right fun _ => ⟨?_, ?_⟩
  · intro h l' hl' hne
    have := h (rank l') (by simp [hl']) (fun e => hne (rank_eq_omega.1 e))
    cases e : t.at (p ++ p') <;> simp_all [hd_rank]
  · intro h l'' hl'' hne
    obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.1 hl''
    have := h l' hl' (fun e => hne (rank_eq_omega.2 e))
    cases e : t.at (p ++ p') <;> simp_all [hd_rank]

end Rank

/-! ### `fill` -/

section Fill

variable {F : Type} [DecidableEq F]

omit [DecidableEq F] in
mutual

private theorem at_fill (v : F) : ∀ (t : Pat F) (r : Position),
    (fill v t).at r = (t.at r).map (fill v)
  | _, [] => by simp [Pat.at]
  | .omega, _ :: _ => by simp [fill, Pat.at, atArgs]
  | .app _ args, i :: r => by simpa [fill, Pat.at] using atArgs_fill v args i r

private theorem atArgs_fill (v : F) : ∀ (ts : List (Pat F)) (i : ℕ) (r : Position),
    atArgs (fillArgs v ts) i r = (atArgs ts i r).map (fill v)
  | [], _, _ => by simp [fillArgs, atArgs]
  | _ :: _, 0, _ => by simp [fillArgs, atArgs]
  | t :: _, 1, r => by simpa [fillArgs, atArgs] using at_fill v t r
  | _ :: ts, i + 2, r => by simpa [fillArgs, atArgs] using atArgs_fill v ts (i + 1) r

end

omit [DecidableEq F] in
private theorem length_fillArgs (v : F) : ∀ ts : List (Pat F), (fillArgs v ts).length = ts.length
  | [] => by simp [fillArgs]
  | _ :: ts => by simp [fillArgs, length_fillArgs v ts]

omit [DecidableEq F] in
mutual

private theorem wf_fill {ar : F → ℕ} {v : F} (hv : ar v = 0) :
    ∀ t : Pat F, t.WF ar → (fill v t).WF ar
  | .omega, _ => by simp [fill, WF, WFArgs, hv]
  | .app _ args, h => by
    simp only [fill, WF] at h ⊢
    exact ⟨(length_fillArgs v args).trans h.1, wfArgs_fill hv args h.2⟩

private theorem wfArgs_fill {ar : F → ℕ} {v : F} (hv : ar v = 0) :
    ∀ ts : List (Pat F), WFArgs ar ts → WFArgs ar (fillArgs v ts)
  | [], _ => by simp [fillArgs, WFArgs]
  | t :: ts, h => by
    simp only [fillArgs, WFArgs] at h ⊢
    exact ⟨wf_fill hv t h.1, wfArgs_fill hv ts h.2⟩

end

omit [DecidableEq F] in
mutual

private theorem closed_fill (v : F) : ∀ t : Pat F, (fill v t).Closed
  | .omega => by simp [fill, Closed, ClosedArgs]
  | .app _ args => by
    simp only [fill, Closed]
    exact closedArgs_fill v args

private theorem closedArgs_fill (v : F) : ∀ ts : List (Pat F), ClosedArgs (fillArgs v ts)
  | [] => by simp [fillArgs, ClosedArgs]
  | t :: ts => by
    simp only [fillArgs, ClosedArgs]
    exact ⟨closed_fill v t, closedArgs_fill v ts⟩

end

omit [DecidableEq F] in
private theorem dom_fill (v : F) (t : Pat F) : (fill v t).dom = t.dom := by
  ext r
  rw [mem_dom_iff, mem_dom_iff, at_fill]
  simp

omit [DecidableEq F] in
private theorem matches_fill {Ls : Finset (Pat F)} {v : F} (hv : NotInPatterns Ls v) {l : Pat F}
    (hl : l ∈ Ls) (t : Pat F) (p : Position) : l.Matches (fill v t) p ↔ l.Matches t p := by
  simp only [Pat.Matches, at_fill]
  refine forall_congr' fun p' => imp_congr_right fun hp' => forall_congr' fun l' =>
    imp_congr_right fun hl' => imp_congr_right fun hne => ?_
  have hv' : l'.hd ≠ some v := by simpa [hl'] using hv l hl p' hp'
  have hn : l'.hd ≠ none := by cases l' <;> simp_all [hd]
  cases e : t.at (p ++ p') with
  | none => simp
  | some x =>
    cases x with
    | omega =>
      simp only [Option.map_some, Option.bind_some, fill, hd]
      exact ⟨fun h => absurd h.symm hv', fun h => absurd h.symm hn⟩
    | app g args => simp [fill, hd]

end Fill

end Pat

open Pat

/-! ### The ranked and open-term claims -/

section Corollaries

private theorem ranked_hyps {N : Type} [DecidableEq N] {Ls : Finset (Pat N)}
    (hLs : ∀ l ∈ Ls, l ≠ .omega) : ∀ l ∈ Ls.image Pat.rank, l ≠ .omega ∧ l.WF Prod.snd := by
  intro l' hl'
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hl'
  exact ⟨fun e => hLs l hl (rank_eq_omega.1 e), wf_rank l⟩

private theorem ranked_set {N : Type} [DecidableEq N] (Ls : Finset (Pat N)) (t : Pat N) :
    {a : At (N × ℕ) | a.pat ∈ Ls.image Pat.rank ∧ a.pos ∈ t.rank.dom ∧ a.pat.Matches t.rank a.pos} =
      {a | ∃ l ∈ Ls, a.pat = l.rank ∧ a.pos ∈ t.dom ∧ l.MatchesArity t a.pos} := by
  ext ⟨x, p⟩
  simp only [Set.mem_ofPred_eq, Finset.mem_image, dom_rank]
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, hp, hm⟩
    exact ⟨l, hl, rfl, hp, (matches_rank l t p).1 hm⟩
  · rintro ⟨l, hl, rfl, hp, hm⟩
    exact ⟨⟨l, hl, rfl⟩, hp, (matches_rank l t p).2 hm⟩

private theorem open_set {F : Type} [DecidableEq F] {Ls : Finset (Pat F)} {v : F}
    (hv : NotInPatterns Ls v) (t : Pat F) :
    {a : At F | a.pat ∈ Ls ∧ a.pos ∈ (t.fill v).dom ∧ a.pat.Matches (t.fill v) a.pos} =
      {a | a.pat ∈ Ls ∧ a.pos ∈ t.dom ∧ a.pat.Matches t a.pos} := by
  ext a
  simp only [Set.mem_ofPred_eq, dom_fill]
  exact and_congr_right fun hl => and_congr_right fun _ => matches_fill hv hl t a.pos

end Corollaries

/-! ### Symbols that occur in no pattern -/

section Unknown

variable {F : Type} [DecidableEq F] {ar : F → ℕ} {Ls : Finset (Pat F)}

private theorem mem_fresh {l : Position} {f : F} {g : Goal F} :
    g ∈ freshGoals ar Ls l f ↔
      ∃ p ∈ Ls, ∃ i, 1 ≤ i ∧ i ≤ ar f ∧ g = ⟨{⟨p, l ++ [i]⟩}, ⟨p, l ++ [i]⟩⟩ := by
  simp only [freshGoals, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, i, hi, rfl⟩
    have h := mem_idx.1 (Finset.mem_image.2 hi)
    exact ⟨p, hp, i, h.1, h.2, rfl⟩
  · rintro ⟨p, hp, i, h1, h2, rfl⟩
    exact ⟨p, hp, i, Finset.mem_image.1 (mem_idx.2 ⟨h1, h2⟩), rfl⟩

omit [DecidableEq F] in
/-- No obligation of a reachable state has a head symbol that occurs in no pattern. -/
private theorem no_head {s : State F} (I : GInv Ls s) {f : F} (hf : NotInPatterns Ls f)
    {g : Goal F} (hg : g ∈ s) {a : At F} (ha : a ∈ g.obligations) : a.pat.hd ≠ some f := by
  obtain ⟨-, hLm, hgoals⟩ := I.goals g hg
  obtain ⟨r, -, hat, -⟩ := hgoals a ha
  have hr : r ∈ g.announcement.pat.dom := (Pat.mem_dom_iff _ _).2 (by rw [hat]; rfl)
  simpa [hat] using hf _ hLm r hr

private theorem mem_deriv_unknown {s : State F} (I : GInv Ls s) {l : Position} {u : F}
    (hu : NotInPatterns Ls u) (hu0 : ar u = 0) {g : Goal F} :
    g ∈ deriv ar Ls s l u ↔ g ∈ s ∧ l ∉ pos g.obligations := by
  rw [mem_deriv]
  constructor
  · rintro (h | ⟨g₀, hs, ⟨a, ha, -, hh⟩, -⟩ | ⟨p, -, i, h1, h2, -⟩)
    · exact h
    · exact (no_head I hu hs ha hh).elim
    · omega
  · exact Or.inl

private theorem deriv_unknown {s : State F} (I : GInv Ls s) {l : Position} {u f : F}
    (hu : NotInPatterns Ls u) (hu0 : ar u = 0) (hf : NotInPatterns Ls f) :
    deriv ar Ls s l f = deriv ar Ls s l u ∪ freshGoals ar Ls l f := by
  ext g
  rw [Finset.mem_union, mem_deriv, mem_deriv_unknown I hu hu0, mem_fresh]
  constructor
  · rintro (h | ⟨g₀, hs, ⟨a, ha, -, hh⟩, -⟩ | h)
    · exact Or.inl h
    · exact (no_head I hf hs ha hh).elim
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- The goals that survive the label do not depend on the fresh goals below it. -/
private theorem not_depends_fresh {s : State F} (I : GInv Ls s) {l : Position}
    (hl : ∃ g ∈ s, ∃ a ∈ g.obligations, a.pos = l) {u f : F} (hu : NotInPatterns Ls u) (hu0 : ar u = 0)
    {g h : Goal F} (hg : g ∈ deriv ar Ls s l u) (hh : h ∈ freshGoals ar Ls l f) :
    ¬ Depends g h := by
  obtain ⟨g₁, hg₁, d, hd, hdl⟩ := hl
  obtain ⟨hgs, hgl⟩ := (mem_deriv_unknown I hu hu0).1 hg
  obtain ⟨p, -, i, -, -, rfl⟩ := mem_fresh.1 hh
  rintro ⟨x, hx⟩
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.1 hx
  obtain ⟨a, ha, rfl⟩ := mem_pos.1 hx1
  obtain ⟨b, hb, e⟩ := mem_pos.1 hx2
  have e' : a.pos = l ++ [i] := by rw [Finset.mem_singleton.1 hb] at e; exact e.symm
  have hne : a.pos ≠ l := fun h => hgl (mem_pos.2 ⟨a, ha, h⟩)
  exact not_comparable_child I hgs hg₁ ha hd hdl hne i (Or.inl (e' ▸ List.prefix_refl _))

section Classes

variable {Q Q' : Goal F → Goal F → Prop} [DecidableRel Q] [DecidableRel Q'] {Y Fr : State F}

/-- A class of a goal of `Y` in `Y ∪ Fr`, when `Q` and `Q'` agree on `Y` and no goal of `Y` is
related to a goal of `Fr`. -/
private theorem class_left (hFr : ∀ g h, h ∈ Fr → Q g h → Depends g h)
    (hC : ∀ g ∈ Y, ∀ h ∈ Fr, ¬ Depends g h) (hYQ : ∀ g ∈ Y, ∀ h ∈ Y, Q g h ↔ Q' g h)
    {g : Goal F} (hg : g ∈ Y) : classOfBy Q (Y ∪ Fr) g = classOfBy Q' Y g := by
  have fwd : ∀ h, Rch Q (Y ∪ Fr) g h → h ∈ Y ∧ Rch Q' Y g h := by
    intro h r
    induction r with
    | refl => exact ⟨hg, .refl⟩
    | @tail b c _ hs ih =>
      obtain ⟨hb, rb⟩ := ih
      have hc : c ∈ Y := by
        rcases Finset.mem_union.1 hs.2 with hc | hc
        · exact hc
        · exact (hC b hb c hc (hFr b c hc hs.1)).elim
      exact ⟨hc, rb.tail ⟨(hYQ b hb c hc).1 hs.1, hc⟩⟩
  have bwd : ∀ h, Rch Q' Y g h → h ∈ Y ∧ Rch Q (Y ∪ Fr) g h := by
    intro h r
    induction r with
    | refl => exact ⟨hg, .refl⟩
    | @tail b c _ hs ih =>
      obtain ⟨hb, rb⟩ := ih
      exact ⟨hs.2, rb.tail ⟨(hYQ b hb c hs.2).2 hs.1, Finset.mem_union_left _ hs.2⟩⟩
  ext h
  constructor
  · intro hh; exact mem_of_rch hg (fwd h (rch_of_mem hh)).2
  · intro hh; exact mem_of_rch (Finset.mem_union_left _ hg) (bwd h (rch_of_mem hh)).2

/-- A class of a goal of `Fr` in `Y ∪ Fr`: the goals of `Fr` that announce at the same position,
when goals of `Fr` depend exactly when they announce at the same position. -/
private theorem class_right (hsymm : ∀ g h, Q g h → Q h g) (hdep : ∀ g h, Depends g h → Q g h)
    (hFr : ∀ g h, h ∈ Fr → Q g h → Depends g h) (hC : ∀ g ∈ Y, ∀ h ∈ Fr, ¬ Depends g h)
    (hD : ∀ g ∈ Fr, ∀ h ∈ Fr, Depends g h ↔ g.announcement.pos = h.announcement.pos) {g : Goal F} (hg : g ∈ Fr) :
    classOfBy Q (Y ∪ Fr) g = Fr.filter fun h => h.announcement.pos = g.announcement.pos := by
  have hgX : g ∈ Y ∪ Fr := Finset.mem_union_right _ hg
  have fwd : ∀ h, Rch Q (Y ∪ Fr) g h → h ∈ Fr ∧ h.announcement.pos = g.announcement.pos := by
    intro h r
    induction r with
    | refl => exact ⟨hg, rfl⟩
    | @tail b c _ hs ih =>
      obtain ⟨hb, eb⟩ := ih
      rcases Finset.mem_union.1 hs.2 with hc | hc
      · exact (hC c hc b hb (hFr c b hb (hsymm b c hs.1))).elim
      · exact ⟨hc, ((hD b hb c hc).1 (hFr b c hc hs.1)).symm.trans eb⟩
  ext h
  rw [Finset.mem_filter]
  constructor
  · intro hh; exact fwd h (rch_of_mem hh)
  · rintro ⟨hh, e⟩
    exact classOf_closed hgX (self_mem_classOf _ g) (Finset.mem_union_right _ hh)
      (hdep g h ((hD g hg h hh).2 e.symm))

end Classes

/-- The fresh goals at `l.i`. -/
private theorem fresh_filter {l : Position} {f : F} {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ ar f)
    {g : Goal F} (hg : g.announcement.pos = l ++ [i]) :
    (freshGoals ar Ls l f).filter (fun h => h.announcement.pos = g.announcement.pos) =
      Ls.image fun p => (⟨{⟨p, l ++ [i]⟩}, ⟨p, l ++ [i]⟩⟩ : Goal F) := by
  ext h
  rw [Finset.mem_filter, mem_fresh, Finset.mem_image, hg]
  constructor
  · rintro ⟨⟨p, hp, j, -, -, rfl⟩, e⟩
    obtain rfl : j = i := by simpa using e
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp, i, h1, h2, rfl⟩, rfl⟩

/-- The fresh goals at `l.i` lift to the initial state at `l.i`. -/
private theorem lift_fresh {l : Position} {i : ℕ} (hne : Ls.Nonempty) :
    lift (Ls.image fun p => (⟨{⟨p, l ++ [i]⟩}, ⟨p, l ++ [i]⟩⟩ : Goal F)) = initial Ls ∧
      gcpOf (Ls.image fun p => (⟨{⟨p, l ++ [i]⟩}, ⟨p, l ++ [i]⟩⟩ : Goal F)) = l ++ [i] := by
  have hg : gcpOf (Ls.image fun p => (⟨{⟨p, l ++ [i]⟩}, ⟨p, l ++ [i]⟩⟩ : Goal F)) = l ++ [i] := by
    obtain ⟨p, hp⟩ := hne
    apply gcp_eq
    · exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨p, hp, rfl⟩, rfl⟩
    · intro q hq
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hg
      exact List.prefix_refl _
  refine ⟨?_, hg⟩
  rw [lift, hg]
  ext g
  simp [initial, shorten_self]

variable {R : Position → F → Goal F → Goal F → Prop} [∀ l f, DecidableRel (R l f)]

/-- `UnknownSymbolDelta` for a partition that relates fresh goals only by dependency and that
does not depend on the symbol outside the fresh goals. -/
private theorem unknown_aux (hR : PartitionAdmissible R)
    (hFr : ∀ l f g h, h ∈ freshGoals ar Ls l f → R l f g h → Depends g h)
    (hRU : ∀ l f u g h, freshGoals ar Ls l u = ∅ → g ∉ freshGoals ar Ls l f →
      h ∉ freshGoals ar Ls l f → (R l f g h ↔ R l u g h))
    {L : State F → Position} (hL : AdmissibleBy R ar Ls L) (hne : Ls.Nonempty)
    (hLs : ∀ l ∈ Ls, l ≠ .omega ∧ l.WF ar) {s : State F} (hs : ReachableBy R ar Ls L s)
    {u f : F} (hu : NotInPatterns Ls u) (hu0 : ar u = 0) (hf : NotInPatterns Ls f) :
    deltaBy R ar Ls s (L s) f = deltaBy R ar Ls s (L s) u ∪ argumentStates ar Ls (L s) f ∧
      eta ar s (L s) f = ∅ := by
  have I := inv_reachable hR hL hne hLs hs
  have hl := label_mem (hL _ hs I.root)
  have hX := deriv_unknown (l := L s) I.toGInv hu hu0 hf
  have hC : ∀ g ∈ deriv ar Ls s (L s) u, ∀ h ∈ freshGoals ar Ls (L s) f, ¬ Depends g h :=
    fun g hg h hh => not_depends_fresh I.toGInv hl hu hu0 hg hh
  have hue : freshGoals ar Ls (L s) u = ∅ := by
    ext g
    simp only [mem_fresh, Finset.notMem_empty, iff_false]
    rintro ⟨p, -, i, h1, h2, -⟩
    omega
  have hnf : ∀ g ∈ deriv ar Ls s (L s) u, g ∉ freshGoals ar Ls (L s) f := by
    intro g hg hgf
    refine hC g hg g hgf ?_
    obtain ⟨p, -, i, -, -, rfl⟩ := mem_fresh.1 hgf
    exact ⟨L s ++ [i], by simp [pos]⟩
  have hYQ : ∀ g ∈ deriv ar Ls s (L s) u, ∀ h ∈ deriv ar Ls s (L s) u,
      R (L s) f g h ↔ R (L s) u g h :=
    fun g hg h hh => hRU _ f u g h hue (hnf g hg) (hnf h hh)
  have hD : ∀ g ∈ freshGoals ar Ls (L s) f, ∀ h ∈ freshGoals ar Ls (L s) f,
      Depends g h ↔ g.announcement.pos = h.announcement.pos := by
    intro g hg h hh
    obtain ⟨p, -, i, -, -, rfl⟩ := mem_fresh.1 hg
    obtain ⟨q, -, j, -, -, rfl⟩ := mem_fresh.1 hh
    simp only [Depends, pos, Finset.image_singleton]
    constructor
    · rintro ⟨x, hx⟩
      simp only [Finset.mem_inter, Finset.mem_singleton] at hx
      simpa using hx.1.symm.trans hx.2
    · intro e
      exact ⟨_, Finset.mem_inter.2 ⟨Finset.mem_singleton_self _, by simp [e]⟩⟩
  have hok := hR.ok (L s) f
  refine ⟨?_, ?_⟩
  · ext ⟨s', p'⟩
    rw [Finset.mem_union, mem_delta, mem_delta, hX]
    constructor
    · rintro ⟨g, hg, rfl, rfl⟩
      rcases Finset.mem_union.1 hg with hg | hg
      · rw [class_left (hFr _ f) hC hYQ hg]
        exact Or.inl ⟨g, hg, rfl, rfl⟩
      · rw [class_right hok.symm hok.dep (hFr _ f) hC hD hg]
        obtain ⟨p, hp, i, h1, h2, rfl⟩ := mem_fresh.1 hg
        rw [fresh_filter h1 h2 rfl, (lift_fresh hne).1, (lift_fresh hne).2]
        exact Or.inr (Finset.mem_image.2 ⟨i, mem_idx.2 ⟨h1, h2⟩, rfl⟩)
    · rintro (⟨g, hg, rfl, rfl⟩ | hm)
      · refine ⟨g, Finset.mem_union_left _ hg, ?_, ?_⟩ <;>
          rw [class_left (hFr _ f) hC hYQ hg]
      · obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hm
        obtain ⟨h1, h2⟩ := mem_idx.1 hi
        obtain ⟨p, hp⟩ := hne
        have hg : (⟨{⟨p, L s ++ [i]⟩}, ⟨p, L s ++ [i]⟩⟩ : Goal F) ∈ freshGoals ar Ls (L s) f :=
          mem_fresh.2 ⟨p, hp, i, h1, h2, rfl⟩
        refine ⟨_, Finset.mem_union_right _ hg, ?_⟩
        rw [class_right hok.symm hok.dep (hFr _ f) hC hD hg, fresh_filter h1 h2 rfl,
          (lift_fresh ⟨p, hp⟩).1, (lift_fresh ⟨p, hp⟩).2]
        simp only [Config.mk.injEq] at e
        exact ⟨e.1.symm, e.2.symm⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro b hb
    obtain ⟨g, hg, e, -⟩ := mem_eta.1 hb
    exact no_head I.toGInv hf hg (a := ⟨shallow ar f, L s⟩)
      (by rw [e]; exact Finset.mem_singleton_self _) (by simp [shallow, Pat.hd])

end Unknown

/-- **Correctness with symbols compared by name and arity.** -/
public theorem rankedCorrect {N : Type} [DecidableEq N] (Ls : Finset (Pat N))
    (L : State (N × ℕ) → Position) : RankedCorrect Ls L := by
  intro hL hne hLs t hc
  rw [setAutomatonCorrect Prod.snd (Ls.image Pat.rank) L hL (hne.image _) (ranked_hyps hLs) t.rank
    ((closed_rank t).2 hc) (wf_rank t)]
  exact ranked_set Ls t

/-- **Correctness with symbols compared by name and arity, with merc's partition.** -/
public theorem rankedCorrectMerc {N : Type} [DecidableEq N] (Ls : Finset (Pat N))
    (L : State (N × ℕ) → Position) : RankedCorrectMerc Ls L := by
  intro hL hne hLs t hc
  rw [(partitionTheorems _ Prod.snd (Ls.image Pat.rank)
    (mercPartitionAdmissible Prod.snd (Ls.image Pat.rank)) L).1 hL (hne.image _) (ranked_hyps hLs)
    t.rank ((closed_rank t).2 hc) (wf_rank t)]
  exact ranked_set Ls t

/-- **Correctness for open subject terms.** -/
public theorem openCorrect {F : Type} [DecidableEq F] (ar : F → ℕ) (Ls : Finset (Pat F))
    (L : State F → Position) : OpenCorrect ar Ls L := by
  intro hL hne hLs v hv hv0 t hw
  rw [setAutomatonCorrect ar Ls L hL hne hLs (t.fill v) (closed_fill v t) (wf_fill hv0 t hw)]
  exact open_set hv t

/-- **Correctness for open subject terms, with merc's partition.** -/
public theorem openCorrectMerc {F : Type} [DecidableEq F] (ar : F → ℕ) (Ls : Finset (Pat F))
    (L : State F → Position) : OpenCorrectMerc ar Ls L := by
  intro hL hne hLs v hv hv0 t hw
  rw [(partitionTheorems _ ar Ls (mercPartitionAdmissible ar Ls) L).1 hL hne hLs (t.fill v)
    (closed_fill v t) (wf_fill hv0 t hw)]
  exact open_set hv t

/-- **The transitions for a symbol that occurs in no pattern.** -/
public theorem unknownSymbolDelta {F : Type} [DecidableEq F] (ar : F → ℕ) (Ls : Finset (Pat F))
    (L : State F → Position) : UnknownSymbolDelta ar Ls L := by
  intro hL hne hLs s u f hs hu hu0 hf
  exact unknown_aux (R := depR) depR_admissible (fun _ _ _ _ _ d => d)
    (fun _ _ _ _ _ _ _ _ => Iff.rfl) (admissible_iff.1 hL) hne hLs (reachable_iff.1 hs) hu hu0 hf

/-- **The transitions for a symbol that occurs in no pattern, with merc's partition.** -/
public theorem unknownSymbolDeltaMerc {F : Type} [DecidableEq F] (ar : F → ℕ)
    (Ls : Finset (Pat F)) (L : State F → Position) : UnknownSymbolDeltaMerc ar Ls L := by
  intro hL hne hLs s u f hs hu hu0 hf
  refine unknown_aux merc_admissible ?_ ?_ hL hne hLs hs hu hu0 hf
  · rintro l f g h hh (d | ⟨-, hh', -⟩)
    · exact d
    · exact (hh' hh).elim
  · intro l f u g h hue hg hh
    unfold MercDepends
    rw [hue]
    simp [hg, hh]

end MercLib.SetAutomaton
