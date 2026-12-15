module

public import MercLib.Theory.Rewriting.ConfigTree
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonBase_Proofs
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonInv_Proofs
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonNode_Proofs
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonEval_Proofs
import all MercLib.Theory.Rewriting.Proofs.SetAutomatonPath_Proofs
import all MercLib.Theory.Rewriting.Proofs.ConfigTerm_Proofs

/-! Machine-generated; may be freely edited or regenerated (see AGENTS.md).

Configuration trees (Sections 3.1 and 5 of [Bouwman2023]): a fragment of the completed tree of `t`
consists of nodes of the evaluation tree of `t` (`fragmentAt_path`); a fragment without buds has all
of them (`fragment_complete`, so with Theorem 2 it finds every redex); `grow` and `prune` keep a
fragment a fragment (Lemma 1). `ruleMatches` finds exactly the redexes (`ruleMatches_sound`,
`ruleMatches_complete`), each at one node (`ruleMatches_unique`). Everything here is private. -/

namespace MercLib.Sabre

open SetAutomaton

variable {F V ι : Type} [DecidableEq F]
  {P : Position → F → Goal F → Goal F → Prop} [∀ l f, DecidableRel (P l f)]
  {ar : F → ℕ} {Ls : Finset (Pat F)} {L : State F → Position} {t : Pat F}

/-! ## Fragments and the evaluation tree -/

/-- A successor of a node that observed its head symbol is a child in the evaluation tree. -/
private theorem child_of_successors {s : State F} {p : Position} {f : F}
    (hf : headAt t (p ++ L s) = some f) {d : State F × Position}
    (hd : d ∈ successors P ar Ls L s p f) : Child P ar Ls L t (s, p) d := by
  obtain ⟨⟨s', p'⟩, h, rfl⟩ := Finset.mem_image.1 hd
  exact ⟨f, s', p', hf, h, rfl⟩

/-- A child of a node in a fragment is one of the successors of that node. -/
private theorem successors_of_child {s : State F} {p : Position} {f : F}
    (hf : headAt t (p ++ L s) = some f) {d : State F × Position}
    (hd : Child P ar Ls L t (s, p) d) : d ∈ successors P ar Ls L s p f := by
  obtain ⟨f', s', p', hf', h, rfl⟩ := hd
  have : f' = f := Option.some.inj (hf'.symm.trans hf)
  subst this
  exact Finset.mem_image.2 ⟨(s', p'), h, rfl⟩

private theorem fragmentAt_path' {c : State F × Position} {ct : CT F}
    (h : FragmentAt P ar Ls L t c ct) :
    ∀ n ∈ ct.nodes ∪ ct.buds, Path P ar Ls L t c n := by
  induction h with
  | bud s p =>
    intro n hn
    simp [CT.nodes, CT.buds] at hn
    subst hn
    exact .refl
  | node s p f kids hf _ ih =>
    intro n hn
    simp only [CT.nodes, CT.buds, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion] at hn
    rcases hn with (rfl | ⟨d, hd, hn⟩) | ⟨d, hd, hn⟩
    · exact .refl
    · exact Relation.ReflTransGen.head (child_of_successors hf hd)
        (ih d hd n (Finset.mem_union_left _ hn))
    · exact Relation.ReflTransGen.head (child_of_successors hf hd)
        (ih d hd n (Finset.mem_union_right _ hn))

/-- The nodes and buds of a fragment from a node `c` are nodes of the evaluation tree below `c`. -/
private theorem fragmentAt_path {c : State F × Position} {ct : CT F}
    (_hc : NodeBy P ar Ls L t c) (h : FragmentAt P ar Ls L t c ct) :
    ∀ n ∈ ct.nodes ∪ ct.buds, Path P ar Ls L t c n := fragmentAt_path' h

/-- The nodes and buds of a fragment are nodes of the evaluation tree. -/
private theorem fragment_node {ct : CT F} (h : IsFragment P ar Ls L t ct) {n : State F × Position}
    (hn : n ∈ ct.nodes ∪ ct.buds) : NodeBy P ar Ls L t n :=
  path_node NodeBy.root (fragmentAt_path NodeBy.root h n hn)

private theorem fragmentAt_complete {c n : State F × Position} (hp : Path P ar Ls L t c n) :
    ∀ {ct : CT F}, FragmentAt P ar Ls L t c ct → ct.buds = ∅ → n ∈ ct.nodes := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro ct h hb
    cases h with
    | bud s p => simp [CT.buds] at hb
    | node s p f kids _ _ => simp [CT.nodes]
  | head hc _ ih =>
    intro ct h hb
    cases h with
    | bud s p => simp [CT.buds] at hb
    | node s p f kids hf hk =>
      have hd := successors_of_child hf hc
      have hb' := Finset.eq_empty_iff_forall_notMem.2 fun x hx =>
        Finset.eq_empty_iff_forall_notMem.1 hb x (Finset.mem_biUnion.2 ⟨_, hd, hx⟩)
      simp only [CT.nodes, Finset.mem_insert, Finset.mem_biUnion]
      exact Or.inr ⟨_, hd, ih (hk _ hd) hb'⟩

/-- A fragment without buds contains every node of the evaluation tree: it is `completed(t)`. -/
private theorem fragment_complete (_H : Hyp P ar Ls L t) {ct : CT F}
    (h : IsFragment P ar Ls L t ct) (hb : ct.buds = ∅) {n : State F × Position}
    (hn : NodeBy P ar Ls L t n) : n ∈ ct.nodes :=
  fragmentAt_complete (path_root hn) h hb

private theorem fragmentAt_disjoint (H : Hyp P ar Ls L t) {c : State F × Position} {ct : CT F}
    (h : FragmentAt P ar Ls L t c ct) (hc : NodeBy P ar Ls L t c) : Disjoint ct.buds ct.nodes := by
  induction h with
  | bud s p => simp [CT.nodes]
  | node s p f kids hf hk ih =>
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [CT.nodes, CT.buds, Finset.mem_insert, Finset.mem_biUnion] at hx hx'
    obtain ⟨d₁, hd₁, hx⟩ := hx
    have hc₁ := child_of_successors hf hd₁
    have hn₁ := node_child hc hc₁
    have p₁ := fragmentAt_path' (hk d₁ hd₁) x (Finset.mem_union_right _ hx)
    rcases hx' with rfl | ⟨d₂, hd₂, hx'⟩
    · exact child_ne H hc hc₁ (path_antisymm H hc (.single hc₁) p₁)
    · have hc₂ := child_of_successors hf hd₂
      have hn₂ := node_child hc hc₂
      have p₂ := fragmentAt_path' (hk d₂ hd₂) x (Finset.mem_union_left _ hx')
      have hxn := path_node hn₁ p₁
      have hφ := phi_mem_W' H hxn
      have e : d₁ = d₂ := child_eq_of_W H hc hc₁ hc₂ (W_path H hn₁ p₁ hφ) (W_path H hn₂ p₂ hφ)
      subst e
      exact Finset.disjoint_left.1 (ih d₁ hd₁ hn₁) hx hx'

/-- A configuration is not both a bud and a node of a fragment. -/
private theorem buds_disjoint_nodes (H : Hyp P ar Ls L t) {ct : CT F}
    (h : IsFragment P ar Ls L t ct) : Disjoint ct.buds ct.nodes :=
  fragmentAt_disjoint H h NodeBy.root

private theorem mem_nodes_grow (c : State F × Position) (ct : CT F) (x : State F × Position) :
    x ∈ (ct.grow P ar Ls L t c).nodes ↔ x ∈ ct.nodes ∨ (x = c ∧ c ∈ ct.buds) := by
  induction ct with
  | bud s p =>
    by_cases e : (s, p) = c
    · subst e
      simp only [CT.grow, ite_true, CT.buds, CT.nodes, Finset.mem_singleton]
      split <;> simp [CT.nodes]
    · simp only [CT.grow, e, ite_false, CT.nodes, CT.buds, Finset.notMem_empty,
        Finset.mem_singleton, false_or]
      exact ⟨False.elim, fun h => e h.2.symm⟩
  | node s p succ kids ih =>
    simp only [CT.grow, CT.nodes, CT.buds, Finset.mem_insert, Finset.mem_biUnion, ih]
    constructor
    · rintro (h | ⟨d, hd, h | h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨d, hd, h⟩)
      · exact Or.inr ⟨h.1, d, hd, h.2⟩
    · rintro ((h | ⟨d, hd, h⟩) | ⟨h, d, hd, h'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨d, hd, Or.inl h⟩
      · exact Or.inr ⟨d, hd, Or.inr ⟨h, h'⟩⟩

private theorem fragmentAt_grow {c d : State F × Position} {f : F}
    (hfc : headAt t (c.2 ++ L c.1) = some f) {ct : CT F} (h : FragmentAt P ar Ls L t d ct) :
    FragmentAt P ar Ls L t d (ct.grow P ar Ls L t c) := by
  induction h with
  | bud s p =>
    by_cases e : (s, p) = c
    · subst e
      simp only [CT.grow, ite_true]
      rw [hfc]
      exact FragmentAt.node s p f _ hfc fun d _ => FragmentAt.bud d.1 d.2
    · simp only [CT.grow, e, ite_false]
      exact FragmentAt.bud s p
  | node s p f' kids hf _ ih =>
    exact FragmentAt.node s p f' _ hf ih

/-- **Lemma 1, `grow`.** Growing a bud of a fragment gives a fragment with one more node. -/
private theorem grow_fragment (H : Hyp P ar Ls L t) {ct : CT F} (h : IsFragment P ar Ls L t ct)
    {c : State F × Position} (hc : c ∈ ct.buds) :
    IsFragment P ar Ls L t (ct.grow P ar Ls L t c) ∧
      (ct.grow P ar Ls L t c).nodes = insert c ct.nodes := by
  obtain ⟨f, A⟩ := exists_head H (fragment_node h (Finset.mem_union_right _ hc))
  refine ⟨fragmentAt_grow A.hf h, ?_⟩
  ext x
  rw [mem_nodes_grow, Finset.mem_insert]
  constructor
  · rintro (h | ⟨rfl, -⟩)
    · exact Or.inr h
    · exact Or.inl rfl
  · rintro (rfl | h)
    · exact Or.inr ⟨rfl, hc⟩
    · exact Or.inl h

/-- **Lemma 1, last item.** The nodes of a tree are those of the pruned tree and those of `ct[q]`. -/
private theorem nodes_prune_union (ct : CT F) (q : Position) :
    (ct.prune L q).nodes ∪ ct.subNodes L q = ct.nodes := by
  induction ct with
  | bud s p => simp [CT.prune, CT.subNodes, CT.nodes]
  | node s p succ kids ih =>
    by_cases e : p ++ L s = q
    · simp [CT.prune, CT.subNodes, e, CT.nodes]
    · ext x
      simp only [CT.prune, CT.subNodes, e, ite_false, CT.nodes, Finset.mem_union, Finset.mem_insert,
        Finset.mem_biUnion]
      have ih' : ∀ d, x ∈ (kids d).nodes ↔ x ∈ ((kids d).prune L q).nodes ∨
          x ∈ (kids d).subNodes L q := fun d => by rw [← ih d, Finset.mem_union]
      simp only [ih']
      constructor
      · rintro ((h | ⟨d, hd, h⟩) | ⟨d, hd, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d, hd, Or.inl h⟩
        · exact Or.inr ⟨d, hd, Or.inr h⟩
      · rintro (h | ⟨d, hd, h | h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨d, hd, h⟩)
        · exact Or.inr ⟨d, hd, h⟩

private theorem mem_nodes_of_prune {ct : CT F} {q : Position} {n : State F × Position}
    (hn : n ∈ (ct.prune L q).nodes) : n ∈ ct.nodes := by
  rw [← nodes_prune_union ct q]; exact Finset.mem_union_left _ hn

private theorem subNodes_path' {c : State F × Position} {ct : CT F}
    (h : FragmentAt P ar Ls L t c ct) (hc : NodeBy P ar Ls L t c) {q : Position}
    {n : State F × Position} (hn : n ∈ ct.subNodes L q) :
    ∃ a, NodeBy P ar Ls L t a ∧ a.2 ++ L a.1 = q ∧ Path P ar Ls L t a n := by
  induction h with
  | bud s p => simp [CT.subNodes] at hn
  | node s p f kids hf hk ih =>
    by_cases e : p ++ L s = q
    · simp only [CT.subNodes, e, ite_true] at hn
      exact ⟨(s, p), hc, e, fragmentAt_path' (FragmentAt.node s p f kids hf hk) n
        (Finset.mem_union_left _ hn)⟩
    · simp only [CT.subNodes, e, ite_false, Finset.mem_biUnion] at hn
      obtain ⟨d, hd, hn⟩ := hn
      exact ih d hd (node_child hc (child_of_successors hf hd)) hn

/-- The nodes of `ct[q]` descend from the node inspecting `q`. -/
private theorem subNodes_path {ct : CT F} (h : IsFragment P ar Ls L t ct) {q : Position}
    {n : State F × Position} (hn : n ∈ ct.subNodes L q) :
    ∃ a, NodeBy P ar Ls L t a ∧ a.2 ++ L a.1 = q ∧ Path P ar Ls L t a n :=
  subNodes_path' h NodeBy.root hn

private theorem prune_no_inspector' (H : Hyp P ar Ls L t) {c : State F × Position} {ct : CT F}
    (h : FragmentAt P ar Ls L t c ct) (hc : NodeBy P ar Ls L t c) {q : Position}
    {n : State F × Position} (hn : n ∈ (ct.prune L q).nodes) {a : State F × Position}
    (ha : Path P ar Ls L t c a) (han : Path P ar Ls L t a n) : a.2 ++ L a.1 ≠ q := by
  induction h with
  | bud s p => simp [CT.prune, CT.nodes] at hn
  | node s p f kids hf hk ih =>
    by_cases e : p ++ L s = q
    · simp [CT.prune, e, CT.nodes] at hn
    · simp only [CT.prune, e, ite_false, CT.nodes, Finset.mem_insert, Finset.mem_biUnion] at hn
      rcases hn with rfl | ⟨d, hd, hn⟩
      · have := path_antisymm H hc ha han
        subst this
        exact e
      · rcases Relation.ReflTransGen.cases_head ha with rfl | ⟨d', hcd', hd'a⟩
        · exact e
        · have hcd := child_of_successors hf hd
          have hdn := fragmentAt_path' (hk d hd) n
            (Finset.mem_union_left _ (mem_nodes_of_prune hn))
          have hn₁ := node_child hc hcd'
          have hn₂ := node_child hc hcd
          have hd'n := hd'a.trans han
          have hφ := phi_mem_W' H (path_node hn₂ hdn)
          have e' : d' = d := child_eq_of_W H hc hcd' hcd (W_path H hn₁ hd'n hφ)
            (W_path H hn₂ hdn hφ)
          subst e'
          exact ih d' hd hn₁ hn hd'a

/-- No node between the root and a node of the tree pruned at `q` inspects `q`. -/
private theorem prune_no_inspector (H : Hyp P ar Ls L t) {ct : CT F}
    (h : IsFragment P ar Ls L t ct) {q : Position} {n : State F × Position}
    (hn : n ∈ (ct.prune L q).nodes) {a : State F × Position}
    (ha : Path P ar Ls L t (initial Ls, []) a) (han : Path P ar Ls L t a n) : a.2 ++ L a.1 ≠ q :=
  prune_no_inspector' H h NodeBy.root hn ha han

/-- The nodes of the tree pruned at a position `q` of `t` inspect no position at or below `q`. -/
private theorem prune_not_below (H : Hyp P ar Ls L t) {ct : CT F} (h : IsFragment P ar Ls L t ct)
    {q : Position} (hq : q ∈ t.dom) {n : State F × Position} (hn : n ∈ (ct.prune L q).nodes) :
    ¬ q <+: n.2 ++ L n.1 := by
  intro hle
  have hnn : NodeBy P ar Ls L t n := fragment_node h (Finset.mem_union_left _ (by
    rw [← nodes_prune_union ct q]; exact Finset.mem_union_left _ hn))
  obtain ⟨a, ha, eq⟩ := inspector_exists H hq
  exact prune_no_inspector H h hn (path_root ha) (path_of_prefix H ha hnn (eq ▸ hle)) eq

private theorem fragmentAt_prune {c : State F × Position} {ct : CT F}
    (h : FragmentAt P ar Ls L t c ct) {q : Position} {t' : Pat F}
    (hagree : ∀ n ∈ (ct.prune L q).nodes, headAt t' (n.2 ++ L n.1) = headAt t (n.2 ++ L n.1)) :
    FragmentAt P ar Ls L t' c (ct.prune L q) := by
  induction h with
  | bud s p => exact FragmentAt.bud s p
  | node s p f kids hf _ ih =>
    by_cases e : p ++ L s = q
    · simp only [CT.prune, e, ite_true]
      exact FragmentAt.bud s p
    · simp only [CT.prune, e, ite_false] at hagree ⊢
      have hroot := hagree (s, p) (by simp [CT.nodes])
      refine FragmentAt.node s p f _ (hroot.trans hf) fun d hd => ih d hd fun n hn => ?_
      exact hagree n (by
        simp only [CT.nodes, Finset.mem_insert, Finset.mem_biUnion]
        exact Or.inr ⟨d, hd, hn⟩)

/-- **Lemma 1, `prune`.** A pruned fragment is a fragment of every term that has the same head
symbols at the positions its nodes inspect. -/
private theorem prune_fragment {ct : CT F} (h : IsFragment P ar Ls L t ct) {q : Position}
    {t' : Pat F}
    (hagree : ∀ n ∈ (ct.prune L q).nodes, headAt t' (n.2 ++ L n.1) = headAt t (n.2 ++ L n.1)) :
    IsFragment P ar Ls L t' (ct.prune L q) :=
  fragmentAt_prune h hagree

/-! ## Rules as matches -/

variable [Fintype ι] [DecidableEq ι] {R : ι → Rule F V}

/-- `ruleMatches` only reads the head symbol at the inspected position. -/
private theorem ruleMatches_congr {t' : Pat F} {n : State F × Position}
    (h : headAt t' (n.2 ++ L n.1) = headAt t (n.2 ++ L n.1)) :
    ruleMatches ar L R t' n = ruleMatches ar L R t n := by
  unfold ruleMatches; rw [h]

private theorem mem_ruleMatches {n : State F × Position} {r : ι × Position} :
    r ∈ ruleMatches ar L R t n ↔ ∃ f a, headAt t (n.2 ++ L n.1) = some f ∧
      a ∈ eta ar n.1 (L n.1) f ∧ (R r.1).lhs.toPat = a.pat ∧ r.2 = n.2 ++ a.pos := by
  unfold ruleMatches
  split
  · rename_i f hf
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨a, ha, i, hi, rfl⟩
      exact ⟨f, a, hf, ha, hi, rfl⟩
    · rintro ⟨f', a, hf', ha, hi, hr⟩
      have : f' = f := Option.some.inj (hf'.symm.trans hf)
      subst this
      exact ⟨a, ha, r.1, hi, by rw [← hr]⟩
  · rename_i hf
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨f, a, hf', -⟩
    exact absurd hf' (by rw [hf]; simp)

/-- **Theorem 2, soundness.** The matches of a node are pre-matches of left-hand sides in `t`. -/
private theorem ruleMatches_sound (H : Hyp P ar (lhss R) L t) {n : State F × Position}
    (hn : NodeBy P ar (lhss R) L t n) {r : ι × Position} (hr : r ∈ ruleMatches ar L R t n) :
    r.2 ∈ t.dom ∧ (R r.1).lhs.toPat.Matches t r.2 := by
  obtain ⟨f, a, hf, ha, hi, hr⟩ := mem_ruleMatches.1 hr
  have := output_sound H (a := ⟨a.pat, n.2 ++ a.pos⟩) ⟨n.1, n.2, f, a.pos, hn, hf, ha, rfl⟩
  rw [hi, hr]
  exact this.2

/-- **Theorem 2, completeness.** Every pre-match of a left-hand side in `t` is a match of a node. -/
private theorem ruleMatches_complete (H : Hyp P ar (lhss R) L t) {i : ι} {q : Position}
    (hq : q ∈ t.dom) (hm : (R i).lhs.toPat.Matches t q) :
    ∃ n, NodeBy P ar (lhss R) L t n ∧ (i, q) ∈ ruleMatches ar L R t n := by
  have hl : (R i).lhs.toPat ∈ lhss R := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨s, p, f, q', hn, hf, ha, e⟩ :=
    output_complete H (a := ⟨(R i).lhs.toPat, q⟩) hl hq hm
  exact ⟨(s, p), hn, mem_ruleMatches.2 ⟨f, _, hf, ha, rfl, e⟩⟩

/-- A match is a match of a single node (from goal tracking). -/
private theorem ruleMatches_unique (H : Hyp P ar (lhss R) L t) {a b : State F × Position}
    (ha : NodeBy P ar (lhss R) L t a) (hb : NodeBy P ar (lhss R) L t b) {r : ι × Position}
    (hra : r ∈ ruleMatches ar L R t a) (hrb : r ∈ ruleMatches ar L R t b) : a = b := by
  obtain ⟨f₁, a₁, hf₁, ha₁, hi₁, hr₁⟩ := mem_ruleMatches.1 hra
  obtain ⟨f₂, a₂, hf₂, ha₂, hi₂, hr₂⟩ := mem_ruleMatches.1 hrb
  exact announcer_unique H ha hb hf₁ hf₂ ha₁ ha₂ (hi₁.symm.trans hi₂) (hr₁.symm.trans hr₂)

/-- A node with a match descends from the node inspecting each non-variable position of it, and so
does not survive a prune at such a position. -/
private theorem ruleMatches_tracking (H : Hyp P ar (lhss R) L t) {n : State F × Position}
    (hn : NodeBy P ar (lhss R) L t n) {r : ι × Position} (hr : r ∈ ruleMatches ar L R t n)
    {x : Position} {l' : Pat F} (hx : (R r.1).lhs.toPat.at x = some l') (hne : l' ≠ .omega) :
    ∃ a, NodeBy P ar (lhss R) L t a ∧ a.2 ++ L a.1 = r.2 ++ x ∧ Path P ar (lhss R) L t a n := by
  obtain ⟨f, a, hf, ha, hi, hr⟩ := mem_ruleMatches.1 hr
  rw [hi] at hx
  obtain ⟨m, hm, e, p⟩ := goal_tracking H hn hf ha hx hne
  exact ⟨m, hm, by rw [e, hr], p⟩

/-- A node with a match at `q` inspects a position below `q`. -/
private theorem ruleMatches_below (H : Hyp P ar (lhss R) L t) {n : State F × Position}
    (hn : NodeBy P ar (lhss R) L t n) {r : ι × Position} (hr : r ∈ ruleMatches ar L R t n) :
    r.2 <+: n.2 ++ L n.1 := by
  obtain ⟨f, a, hf, ha, -, hr⟩ := mem_ruleMatches.1 hr
  obtain ⟨x, l', -, -, e⟩ := eta_inspects H hn hf ha
  exact ⟨x, by rw [e, hr]⟩

end MercLib.Sabre
