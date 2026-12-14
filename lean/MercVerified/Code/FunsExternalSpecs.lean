module

public import MercVerified.Code.Funs

@[expose] public section

/-!
Hand-written boundary specs for the external models of `MercVerified/Code/FunsExternal.lean`
that must mention *generated* definitions.

Every specification here is a `theorem` proved about the models in `FunsExternal.lean`, with zero
`axiom` declarations. Each docstring cites the Rust body it corresponds to, by file and line number.
-/

open Aeneas Aeneas.Std Result
open verified

/-- A well-formed block: non-empty, with `marked_split` inside it. These are exactly the three
    `debug_assert!`s of `Block::assert_consistent` (`block_partition.rs`). -/
def merc_reduction.block_partition.Block.WellFormed
    (b : merc_reduction.block_partition.Block) : Prop :=
  b.begin.val < b.«end».val ∧ b.begin.val ≤ b.marked_split.val ∧
    b.marked_split.val ≤ b.«end».val

/-- `Block::assert_consistent` (`block_partition.rs:532–544`) is the integrity check that every
    `Block` field access runs first: three `debug_assert!`s that return `()` on a well-formed block
    and panic otherwise. `MercVerified/Reduction/Proofs/Partition_Proofs.lean` uses this theorem to
    reduce `Block::len` and `Block::has_marked` to plain arithmetic and `decide` on their fields. -/
theorem merc_reduction.block_partition.Block.assert_consistent_ok
  (b : merc_reduction.block_partition.Block)
  (h : merc_reduction.block_partition.Block.WellFormed b) :
  ∃ u : Unit, merc_reduction.block_partition.Block.assert_consistent b = ok u := by
  unfold merc_reduction.block_partition.Block.assert_consistent
  exact ⟨(), by simp [h.1, h.2.1, h.2.2]⟩

/-! ### A functional model of the opaque `ByteCompressedVec`

`ByteCompressedVec<T>` (`compressed_vec.rs`) is a vector of `T`s stored in as few bytes per entry as
suffices; its translation is opaque. `toList` is the sequence of entries it holds; `new`, `push`,
`len` and `index` are specified against it. These specs assume no allocation failure and, for
`index`, an in-bounds position (an out-of-bounds `index` panics). -/

/-- The entries of a `ByteCompressedVec`, in order. -/
def merc_collections.compressed_vec.ByteCompressedVec.toList {T : Type}
    (v : merc_collections.compressed_vec.ByteCompressedVec T) : List T := v.entries

/-- `ByteCompressedVec::new` (`compressed_vec.rs:37`) is an empty vector. -/
theorem merc_collections.compressed_vec.ByteCompressedVec.new_spec {T : Type}
  (I : merc_collections.compressed_vec.CompressedEntry T) :
  ∃ v, merc_collections.compressed_vec.ByteCompressedVec.new I = ok v ∧
    merc_collections.compressed_vec.ByteCompressedVec.toList v = [] :=
  ⟨_, by unfold merc_collections.compressed_vec.ByteCompressedVec.new; rfl, rfl⟩

/-- `ByteCompressedVec::push` (`compressed_vec.rs:72`) appends an entry. -/
theorem merc_collections.compressed_vec.ByteCompressedVec.push_spec {T : Type}
  (I : merc_collections.compressed_vec.CompressedEntry T)
  (v : merc_collections.compressed_vec.ByteCompressedVec T) (x : T)
  (h : (merc_collections.compressed_vec.ByteCompressedVec.toList v).length < Std.Usize.max) :
  ∃ v', merc_collections.compressed_vec.ByteCompressedVec.push I v x = ok v' ∧
    merc_collections.compressed_vec.ByteCompressedVec.toList v' =
      merc_collections.compressed_vec.ByteCompressedVec.toList v ++ [x] :=
  ⟨_, by simp [merc_collections.compressed_vec.ByteCompressedVec.push,
    merc_collections.compressed_vec.ByteCompressedVec.toList] at h ⊢; simp [h], rfl⟩

/-- `ByteCompressedVec::len` (`compressed_vec.rs:118`) is the number of entries. -/
theorem merc_collections.compressed_vec.ByteCompressedVec.len_spec {T : Type}
  (I : merc_collections.compressed_vec.CompressedEntry T)
  (v : merc_collections.compressed_vec.ByteCompressedVec T)
  (h : (merc_collections.compressed_vec.ByteCompressedVec.toList v).length ≤ Std.Usize.max) :
  ∃ l, merc_collections.compressed_vec.ByteCompressedVec.len I v = ok l ∧
    l.val = (merc_collections.compressed_vec.ByteCompressedVec.toList v).length := by
  simp only [merc_collections.compressed_vec.ByteCompressedVec.toList] at h ⊢
  exact ⟨(Slice.from v.entries h).len, by
    simp only [merc_collections.compressed_vec.ByteCompressedVec.len, h, _root_.dite_true], by simp⟩

/-- `ByteCompressedVec::index` (`compressed_vec.rs:98`) reads an entry. -/
theorem merc_collections.compressed_vec.ByteCompressedVec.index_spec {T : Type}
  (I : merc_collections.compressed_vec.CompressedEntry T)
  (v : merc_collections.compressed_vec.ByteCompressedVec T) (i : Std.Usize)
  (h : i.val < (merc_collections.compressed_vec.ByteCompressedVec.toList v).length) :
  merc_collections.compressed_vec.ByteCompressedVec.index I v i =
    ok ((merc_collections.compressed_vec.ByteCompressedVec.toList v)[i.val]) := by
  simp only [merc_collections.compressed_vec.ByteCompressedVec.toList] at h ⊢
  simp only [merc_collections.compressed_vec.ByteCompressedVec.index, h, _root_.dite_true]

/-! The `SmallVec` model and its specs are in `FunsExternal.lean`. -/

/-! ### `lt` agrees with `cmp` for tuples -/

theorem Pair.partialAgrees {U T : Type} (iU : core.cmp.Ord U) (iT : core.cmp.Ord T)
    (htU : ∀ a b, ∃ o, iU.cmp a b = ok o)
    (hU : core.cmp.Ord.PartialAgrees iU) (hT : core.cmp.Ord.PartialAgrees iT) :
    core.cmp.Ord.PartialAgrees (verified.Pair.Insts.CoreCmpOrd iU iT) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ o h
  obtain ⟨o1, h1⟩ := htU a₁ a₂
  have h' : Pair.Insts.CoreCmpOrd.cmp iU iT (a₁, b₁) (a₂, b₂) = ok o := h
  show Pair.Insts.CoreCmpPartialOrdPair.partial_cmp _ _ _ _ = _
  rw [Pair.Insts.CoreCmpOrd.cmp_spec, h1] at h'
  rw [Pair.Insts.CoreCmpPartialOrdPair.partial_cmp_spec, hU a₁ a₂ o1 h1]
  simp only [Std.bind_ok] at h' ⊢
  by_cases ho : o1 = Ordering.eq
  · subst ho
    simp only [if_true] at h' ⊢
    exact hT _ _ _ h'
  · simp only [ho, if_false, Option.some.injEq] at h' ⊢
    rw [Result.ok_injective h']

theorem Pair.ltAgrees {U T : Type} (iU : core.cmp.Ord U) (iT : core.cmp.Ord T)
    (htU : ∀ a b, ∃ o, iU.cmp a b = ok o)
    (hU : core.cmp.Ord.PartialAgrees iU) (hT : core.cmp.Ord.PartialAgrees iT) :
    core.cmp.Ord.LtAgrees (verified.Pair.Insts.CoreCmpOrd iU iT) :=
  core.cmp.Ord.ltAgrees_of_partialAgrees _ rfl (Pair.partialAgrees iU iT htU hU hT)

/-! ### `lt` agrees with `cmp` for `TagIndex<usize, _>` -/

namespace MercVerified.Model

theorem tagIndex_partialAgrees (Tag : Type) : core.cmp.Ord.PartialAgrees
    (verified.merc_utilities.tagged_index.TagIndex.Insts.CoreCmpOrd Tag core.cmp.OrdUsize) :=
  fun a b o h => core.cmp.OrdUsize_partialAgrees a.index b.index o h

theorem tagIndex_ltAgrees (Tag : Type) : core.cmp.Ord.LtAgrees
    (verified.merc_utilities.tagged_index.TagIndex.Insts.CoreCmpOrd Tag core.cmp.OrdUsize) :=
  core.cmp.Ord.ltAgrees_of_partialAgrees _ rfl (tagIndex_partialAgrees Tag)

theorem tagIndexPair_ltAgrees (Tag Tag' : Type) : core.cmp.Ord.LtAgrees
    (verified.Pair.Insts.CoreCmpOrd
      (verified.merc_utilities.tagged_index.TagIndex.Insts.CoreCmpOrd Tag core.cmp.OrdUsize)
      (verified.merc_utilities.tagged_index.TagIndex.Insts.CoreCmpOrd Tag' core.cmp.OrdUsize)) :=
  Pair.ltAgrees _ _ (fun _ _ => ⟨_, rfl⟩) (tagIndex_partialAgrees Tag) (tagIndex_partialAgrees Tag')

end MercVerified.Model

/-- `is_data_variable` of a data expression holds exactly on variables. -/
theorem merc_data.data_terms.is_data_variable_spec
    (e : merc_data.data_expression.inner.DataExpression) :
    merc_data.data_terms.is_data_variable
      merc_data.data_expression.inner.DataExpression.Insts.Merc_atermAtermTerm e =
      ok (match e with | .var _ _ => true | _ => false) := by
  unfold merc_data.data_terms.is_data_variable
  simp only [merc_data.data_expression.inner.DataExpression.Insts.Merc_atermAtermTerm.borrow,
    Std.bind_ok]
  cases e <;> rfl

namespace MercVerified.Reduction

open verified.merc_utilities.tagged_index (TagIndex)
open verified.merc_lts.lts (StateTag)
open verified.merc_collections.indexed_partition (BlockTag)
open verified.merc_reduction.block_partition (BlockPartition Block)

/-! ### The partition invariant

`PartInv n p` says that `p : BlockPartition` is a consistent partition of the states `[0, n)`:
`elements` is a permutation of `[0, n)` with `element_offset` its inverse, the blocks are
non-empty, pairwise disjoint ranges of `elements`, and `element_to_block` sends every state to the
block whose range contains its offset. This is what `BlockPartition::assert_consistent`
(`block_partition.rs:953–998`) checks, and it is stated here (rather than with the proofs) because
the boundary spec `BlockPartition.assert_consistent_ok` below is conditional on it. The accessors
use default values so that statements need no bound proofs. -/

/-- A dummy block, the default of `blkAt`. -/
def blk0 : Block := { begin := 0#usize, marked_split := 0#usize, «end» := 0#usize }

/-- `p.blocks[k]` (dummy if out of range). -/
def blkAt (p : BlockPartition) (k : Nat) : Block := p.blocks.val.getD k blk0

/-- `p.elements[i]` (state `0` if out of range). -/
def eAt (p : BlockPartition) (i : Nat) : TagIndex Std.Usize StateTag :=
  p.elements.val.getD i { index := 0#usize, marker := () }

/-- `p.element_offset[s]` (`0` if out of range). -/
def offAt (p : BlockPartition) (s : Nat) : Nat := (p.element_offset.val.getD s 0#usize).val

/-- `p.element_to_block[s]`'s block number (`0` if out of range). -/
def e2bAt (p : BlockPartition) (s : Nat) : Nat :=
  (p.element_to_block.val.getD s { index := 0#usize, marker := () }).index.val

structure PartInv (n : Nat) (p : BlockPartition) : Prop where
  len_e : p.elements.val.length = n
  len_e2b : p.element_to_block.val.length = n
  len_off : p.element_offset.val.length = n
  perm : ∀ i, i < n → (eAt p i).index.val < n ∧ offAt p (eAt p i).index.val = i
  inv : ∀ s, s < n → (eAt p (offAt p s)).index.val = s
  blk : ∀ k, k < p.blocks.val.length →
    (blkAt p k).begin.val < (blkAt p k).«end».val ∧ (blkAt p k).«end».val ≤ n ∧
    (blkAt p k).begin.val ≤ (blkAt p k).marked_split.val ∧
    (blkAt p k).marked_split.val ≤ (blkAt p k).«end».val
  own : ∀ s, s < n → e2bAt p s < p.blocks.val.length ∧
    (blkAt p (e2bAt p s)).begin.val ≤ offAt p s ∧ offAt p s < (blkAt p (e2bAt p s)).«end».val
  disj : ∀ j k, j < p.blocks.val.length → k < p.blocks.val.length → j ≠ k →
    (blkAt p j).«end».val ≤ (blkAt p k).begin.val ∨
    (blkAt p k).«end».val ≤ (blkAt p j).begin.val

end MercVerified.Reduction

/-- `BlockPartition::assert_consistent` (`block_partition.rs:953–998`, the `debug_assert!`-based
    integrity check) returns `true` on a consistent partition: it panics only when an invariant is
    broken, and `PartInv` (elements a permutation with inverse `element_offset`, disjoint
    non-empty blocks covering every element, `element_to_block` naming the containing block)
    implies every one of its checks. -/
theorem merc_reduction.block_partition.BlockPartition.assert_consistent_ok
  {n : Nat} (p : merc_reduction.block_partition.BlockPartition)
  (h : MercVerified.Reduction.PartInv n p) :
  merc_reduction.block_partition.BlockPartition.assert_consistent p = ok true := by
  unfold merc_reduction.block_partition.BlockPartition.assert_consistent
  suffices hcons : MercVerified.Model.BlockPartitionConsistent p by simp [hcons]
  have hblkAt : ∀ k (hk : k < p.blocks.val.length),
      MercVerified.Reduction.blkAt p k = p.blocks.val[k]'hk :=
    fun k hk => List.getD_eq_getElem _ _ hk
  have heAt : ∀ i (hi : i < p.elements.val.length),
      MercVerified.Reduction.eAt p i = p.elements.val[i]'hi :=
    fun i hi => List.getD_eq_getElem _ _ hi
  have hoffAt : ∀ s (hs : s < p.element_offset.val.length),
      MercVerified.Reduction.offAt p s = (p.element_offset.val[s]'hs).val :=
    fun s hs => by simp only [MercVerified.Reduction.offAt, List.getD_eq_getElem _ _ hs]
  have he2bAt : ∀ s (hs : s < p.element_to_block.val.length),
      MercVerified.Reduction.e2bAt p s = (p.element_to_block.val[s]'hs).index.val :=
    fun s hs => by simp only [MercVerified.Reduction.e2bAt, List.getD_eq_getElem _ _ hs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have hbk := h.blk k hk
    rw [hblkAt k hk] at hbk
    agrind [h.len_e]
  · intro j hj i hi _ _
    have hp := (h.perm i (by agrind [h.len_e])).1
    rw [heAt i hi] at hp
    agrind [h.len_e]
  · intro j k hj hk i₁ i₂ hi₁ hi₂ hge₁ hlt₁ hge₂ hlt₂ heq
    have hp₁ := (h.perm i₁ (by agrind [h.len_e])).2
    have hp₂ := (h.perm i₂ (by agrind [h.len_e])).2
    rw [heAt i₁ hi₁] at hp₁
    rw [heAt i₂ hi₂] at hp₂
    have hi_eq : i₁ = i₂ := by rw [← hp₁, ← hp₂, heq]
    refine ⟨?_, hi_eq⟩
    by_contra hne
    have hd := h.disj j k hj hk hne
    rw [hblkAt j hj, hblkAt k hk] at hd
    agrind
  · intro e he
    have hen : e < n := by agrind [h.len_e]
    have hown := h.own e hen
    have hinv := h.inv e hen
    have hbj := h.blk (MercVerified.Reduction.e2bAt p e) hown.1
    have hi : MercVerified.Reduction.offAt p e < p.elements.val.length := by agrind [h.len_e]
    refine ⟨MercVerified.Reduction.e2bAt p e, hown.1, MercVerified.Reduction.offAt p e, hi, ?_, ?_, ?_⟩
    · rw [← hblkAt _ hown.1]; exact hown.2.1
    · rw [← hblkAt _ hown.1]; exact hown.2.2
    · rw [← heAt _ hi]; exact hinv
  · intro e he
    have hen : e < n := by agrind [h.len_e2b]
    have hown := h.own e hen
    have hinv := h.inv e hen
    have hbi : (p.element_to_block.val[e]'he).index.val < p.blocks.val.length := by
      rw [← he2bAt e he]; exact hown.1
    have hbk := h.blk _ hbi
    have heo : e < p.element_offset.val.length := by agrind [h.len_off]
    have hoff_eq : (p.element_offset.val[e]'heo).val = MercVerified.Reduction.offAt p e :=
      (hoffAt e heo).symm
    have hbi_eq : (p.element_to_block.val[e]'he).index.val = MercVerified.Reduction.e2bAt p e :=
      (he2bAt e he).symm
    have hoff : (p.element_offset.val[e]'heo).val < p.elements.val.length := by agrind [h.len_e]
    refine ⟨hbi, ⟨(p.element_offset.val[e]'heo).val, hoff, ?_, ?_, ?_⟩, heo, hoff, ?_⟩
    · rw [← hblkAt _ hbi, hbi_eq, hoff_eq]; exact hown.2.1
    · rw [← hblkAt _ hbi, hbi_eq, hoff_eq]; exact hown.2.2
    · rw [← heAt _ hoff, hoff_eq]; exact hinv
    · rw [← heAt _ hoff, hoff_eq]; exact hinv

/-- `Vec::extend` over a `BlockIter` appends exactly the elements the iterator yields, in order:
    `BlockIter::next` (`block_partition.rs:556`, a generated definition) yields
    `elements[index], elements[index + 1], …` while `index < end`, so the appended list is the
    window `elements[index, end)`. Success is assumed absent allocation failure: the only failure
    mode of `extend` is the vector's length overflowing `usize`, which the hypotheses exclude. -/
theorem alloc.vec.Vec.extend_blockIter_spec
    (v : alloc.vec.Vec (merc_utilities.tagged_index.TagIndex Std.Usize merc_lts.lts.StateTag))
    (bi : merc_reduction.block_partition.BlockIter)
    (hend : bi.«end».val ≤ bi.elements.val.length)
    (hlen : v.val.length + (bi.«end».val - bi.index.val) ≤ Std.Usize.max) :
    ∃ v' : alloc.vec.Vec (merc_utilities.tagged_index.TagIndex Std.Usize merc_lts.lts.StateTag),
      alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend alloc.alloc.Global
        (core.iter.traits.collect.IntoIterator.Blanket
          merc_reduction.block_partition.BlockIter.Insts.CoreIterTraitsIteratorIteratorTagIndexUsizeStateTag)
        v bi = ok v' ∧
      v'.val = v.val ++
        ((bi.elements.val.drop bi.index.val).take (bi.«end».val - bi.index.val)) := by
  apply MercVerified.Model.exists_ok_of_wp
  simp only [alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend,
    core.iter.traits.collect.IntoIterator.Blanket,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, Std.bind_ok]
  apply loop.spec_decr_nat
    (fun (p : alloc.vec.Vec (merc_utilities.tagged_index.TagIndex Std.Usize merc_lts.lts.StateTag) ×
      merc_reduction.block_partition.BlockIter) => p.2.«end».val - p.2.index.val)
    (fun p => p.2.elements = bi.elements ∧ p.2.«end» = bi.«end» ∧
      (p.2.index = bi.index ∨ (bi.index.val ≤ p.2.index.val ∧ p.2.index.val ≤ bi.«end».val)) ∧
      p.1.val = v.val ++ (bi.elements.val.drop bi.index.val).take (p.2.index.val - bi.index.val))
  · rintro ⟨acc, it⟩ ⟨he, hen, hi, hacc⟩
    dsimp only at he hen hi hacc
    simp only [merc_reduction.block_partition.BlockIter.Insts.CoreIterTraitsIteratorIteratorTagIndexUsizeStateTag]
    by_cases hlt : it.index < it.«end»
    · have hlt' : it.index.val < it.«end».val := hlt
      have hge : bi.index.val ≤ it.index.val := by rcases hi with h | h <;> [rw [h]; exact h.1]
      have hix : it.index.val < it.elements.val.length := by rw [he]; rw [hen] at hlt'; omega
      obtain ⟨i1, hi1, hi1v⟩ : ∃ i1, it.index + 1#usize = ok i1 ∧ i1.val = it.index.val + 1 := by
        obtain ⟨z, hz, hzv⟩ := MercVerified.Model.exists_ok_of_wp
          (UScalar.add_spec (x := it.index) (y := 1#usize) (by scalar_tac))
        exact ⟨z, hz, by simpa using hzv⟩
      have hidx : Slice.index_usize it.elements it.index = ok (it.elements.val[it.index.val]) := by
        simp [Slice.index_usize, hix]
      have hpush : acc.val.length < Std.Usize.max := by
        rw [hacc]; simp only [List.length_append, List.length_take, List.length_drop]
        rw [hen] at hlt'; omega
      obtain ⟨acc', hacc', hacc'v⟩ := MercVerified.Model.exists_ok_of_wp
        (alloc.vec.Vec.push_spec acc (it.elements.val[it.index.val]) hpush)
      have hn : merc_reduction.block_partition.BlockIter.Insts.CoreIterTraitsIteratorIteratorTagIndexUsizeStateTag.next it =
          ok (some it.elements.val[it.index.val], { it with index := i1 }) := by
        simp only [merc_reduction.block_partition.BlockIter.Insts.CoreIterTraitsIteratorIteratorTagIndexUsizeStateTag.next,
          hlt, ite_true, hidx, hi1, Std.bind_ok]
      simp only [hn, Std.bind_ok, hacc']
      rw [WP.spec_ok]
      have h1 : bi.index.val ≤ i1.val := by omega
      have h2 : i1.val ≤ bi.«end».val := by rw [← hen]; omega
      have h3 : it.«end».val - i1.val < it.«end».val - it.index.val := by omega
      refine ⟨⟨he, hen, Or.inr ⟨h1, h2⟩, ?_⟩, h3⟩
      rw [hacc'v, hacc, hi1v, List.append_assoc]
      congr 1
      rw [show it.index.val + 1 - bi.index.val = (it.index.val - bi.index.val) + 1 by omega,
        List.take_succ_eq_append_getElem (by simp; rw [← he]; omega)]
      congr 2
      simp only [List.getElem_drop, he]
      congr 1; omega
    · have hn : merc_reduction.block_partition.BlockIter.Insts.CoreIterTraitsIteratorIteratorTagIndexUsizeStateTag.next it =
          ok (none, it) := by
        simp only [merc_reduction.block_partition.BlockIter.Insts.CoreIterTraitsIteratorIteratorTagIndexUsizeStateTag.next,
          hlt, ite_false]
      simp only [hn, Std.bind_ok]
      rw [WP.spec_ok]
      show acc.val = _
      have hlt' : ¬ it.index.val < it.«end».val := hlt
      rw [hen] at hlt'
      have hk : it.index.val - bi.index.val = bi.«end».val - bi.index.val := by
        rcases hi with h | h
        · rw [h] at hlt' ⊢; omega
        · omega
      rw [hacc, hk]
  · exact ⟨rfl, rfl, Or.inl rfl, by simp⟩

/-!
# `TagIndex` semantics

`merc_utilities::tagged_index` is in Charon's `include` list, so `TagIndex T Tag`
is the translated structure `{ index : T, marker : PhantomData Tag }` and all of
its operations are generated definitions. The lemmas that unfold those
definitions are *theorems* (no trust boundary), so they now live with the rest
of the machine-generated proofs, in
`MercVerified/Lts/Proofs/Foundation_Proofs.lean` (see `TagIndex.ext`,
`vec_tagged_index_eq`, `vec_tagged_index_mut_eq`, `vec_tagged_index_val`,
`blocks_index_mut_contract`, ...).
-/


namespace MercVerified.Model
open Classical

theorem usizeBytes_length_le (x : Std.Usize) : (usizeBytes x).length ≤ Std.Usize.max := by
  simp only [usizeBytes, List.length_map]
  have : 8 ≤ Std.Usize.max := by scalar_tac
  rcases System.Platform.numBits_eq with h | h <;> simp [h] <;> omega

theorem bind_eq_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  match hm : x.match with
  | .ok a => rw [Result.match.isOk.1 hm, Std.bind_ok] at h; exact ⟨a, Result.match.isOk.1 hm, h⟩
  | .div => rw [Result.match.isDiv.1 hm, Std.bind_div] at h; exact absurd h div_not_ok
  | .vis e k => rw [Result.match.isVis.1 hm, Std.bind_vis] at h; exact absurd h vis_not_ok

variable {K V S A H : Type} (eqI : core.cmp.Eq K) (hI : core.hash.Hash K)
  (bI : verified.core.hash.BuildHasher S H)

theorem makeHash_ok (hHash : core.hash.Hash.IsTotal hI)
    (hBH : verified.core.hash.BuildHasher.IsTotal bI) (s : S) (x : K) :
    ∃ r, makeHash hI bI s x = ok r := by
  obtain ⟨h, hh⟩ := hBH.1 s
  obtain ⟨h1, hh1⟩ := hHash bI.HasherInst hBH.2 x h
  obtain ⟨r, hr⟩ := hBH.2.2 h1
  exact ⟨r, by simp [makeHash, hh, hh1, hr]⟩

theorem findEntry_ok (hEq : core.cmp.Eq.IsLawful eqI) (q : K) :
    ∀ es : List (K × V), findEntry (core.borrow.Borrow.Blanket K) eqI q es =
      ok (es.find? fun e => decide (e.1 = q))
  | [] => rfl
  | (k, v) :: es => by
    obtain ⟨b, hb, hbi⟩ := hEq q k
    simp only [findEntry, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow,
      Std.bind_ok, hb, List.find?_cons]
    by_cases h : k = q
    · have : b = true := hbi.2 h.symm
      simp [this, h]
    · have : b = false := by
        cases b
        · rfl
        · exact absurd (hbi.1 rfl).symm h
      simp [this, h, findEntry_ok hEq q es]

theorem insertEntry_ok (hEq : core.cmp.Eq.IsLawful eqI) (k : K) (v : V) :
    ∀ es : List (K × V), ∃ o es', insertEntry eqI k v es = ok (o, es') ∧
      ∀ q, es'.find? (fun e => decide (e.1 = q)) =
        if q = k then some (k, v) else es.find? fun e => decide (e.1 = q)
  | [] => ⟨none, [(k, v)], rfl, fun q => by by_cases h : q = k <;> simp [h, eq_comm]⟩
  | (k', v') :: es => by
    obtain ⟨b, hb, hbi⟩ := hEq k k'
    by_cases h : k = k'
    · subst h
      have : b = true := hbi.2 rfl
      refine ⟨some v', (k, v) :: es, by simp [insertEntry, hb, this], fun q => ?_⟩
      by_cases hq : q = k
      · simp [hq]
      · simp [hq, Ne.symm hq]
    · have hbf : b = false := by
        cases b
        · rfl
        · exact absurd (hbi.1 rfl) h
      obtain ⟨o, es', he, hf⟩ := insertEntry_ok hEq k v es
      refine ⟨o, (k', v') :: es', by simp [insertEntry, hb, hbf, he], fun q => ?_⟩
      by_cases hq : q = k
      · subst hq
        simp [List.find?_cons, hf, Ne.symm h]
      · simp only [List.find?_cons, hf, hq, ite_false]

theorem get_key_value_find (hEq : core.cmp.Eq.IsLawful eqI) (hHash : core.hash.Hash.IsTotal hI)
    (hBH : verified.core.hash.BuildHasher.IsTotal bI) (m : std.collections.hash.map.HashMap K V S A)
    (q : K) :
    std.collections.hash.map.HashMap.get_key_value eqI hI bI (core.borrow.Borrow.Blanket K) hI eqI
      m q = ok (m.entries.find? fun e => decide (e.1 = q)) := by
  unfold std.collections.hash.map.HashMap.get_key_value
  split
  · next h => simp [h]
  · obtain ⟨r, hr⟩ := makeHash_ok hI bI hHash hBH m.hash_builder q
    simp [hr, findEntry_ok eqI hEq]

theorem findEntry_eq (q : K) :
    ∀ (es : List (K × V)) (k : K) (v : V),
      findEntry (core.borrow.Borrow.Blanket K) eqI q es = ok (some (k, v)) →
      eqI.partialEqInst.eq q k = ok true
  | [], _, _, h => absurd (Result.ok_injective h) (by simp)
  | (k', v') :: es, k, v, h => by
    simp only [findEntry, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow,
      Std.bind_ok] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok_inv h
    cases b
    · exact findEntry_eq q es k v (by simpa using h)
    · have e := Result.ok_injective (by simpa using h : ok (some (k', v')) = ok (some (k, v)))
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      rw [← e.1]; exact hb

end MercVerified.Model

/-!
# Hash totality of the concrete instances

The `HashMap` spec theorems below need the `Hash`/`BuildHasher` instances to never fail. For the
instances the project uses this is read off the Rust bodies: each only feeds its components to the
hasher (`write`/`finish`), so it is total exactly when its components and the hasher are.
-/

/-- `usize::hash` is `state.write_usize(*self)`: total for a total hasher. -/
theorem Usize.Insts.CoreHashHash.isTotal : core.hash.Hash.IsTotal Usize.Insts.CoreHashHash := by
  intro H HI hHI x h
  have hb := MercVerified.Model.usizeBytes_length_le x
  obtain ⟨h', hh'⟩ := hHI.1 h (Slice.from (MercVerified.Model.usizeBytes x) hb)
  exact ⟨h', by simp only [Usize.Insts.CoreHashHash, Usize.Insts.CoreHashHash.hash, hb, _root_.dite_true, hh']⟩

/-- `TagIndex::hash` hashes only the `index` field (`tagged_index.rs:83`). -/
theorem merc_utilities.tagged_index.TagIndex.Insts.CoreHashHash.isTotal
  {T : Type} (Tag : Type) (I : core.hash.Hash T) (h : core.hash.Hash.IsTotal I) :
  core.hash.Hash.IsTotal (merc_utilities.tagged_index.TagIndex.Insts.CoreHashHash Tag I) := by
  intro H HI hHI x s
  simp only [merc_utilities.tagged_index.TagIndex.Insts.CoreHashHash.hash]
  exact h HI hHI x.index s

/-- Tuple hashing (`core::tuple`) hashes both components in turn. -/
theorem Pair.Insts.CoreHashHash.isTotal {T B : Type} (I : core.hash.Hash T) (J : core.hash.Hash B)
  (hI : core.hash.Hash.IsTotal I) (hJ : core.hash.Hash.IsTotal J) :
  core.hash.Hash.IsTotal (Pair.Insts.CoreHashHash I J) := by
  intro H HI hHI x s
  obtain ⟨s1, hs1⟩ := hI HI hHI x.1 s
  obtain ⟨s2, hs2⟩ := hJ HI hHI x.2 s1
  exact ⟨s2, by simp only [Pair.Insts.CoreHashHash, Pair.Insts.CoreHashHash.hash, hs1, Std.bind_ok, hs2]⟩

/-- `Vec::hash` hashes the slice: the length, then every element in turn. -/
theorem alloc.vec.Vec.Insts.CoreHashHash.isTotal {T : Type} (A : Type) (I : core.hash.Hash T)
  (h : core.hash.Hash.IsTotal I) :
  core.hash.Hash.IsTotal (alloc.vec.Vec.Insts.CoreHashHash A I) := by
  intro H HI hHI v s
  obtain ⟨s1, hs1⟩ := Usize.Insts.CoreHashHash.isTotal HI hHI (alloc.vec.Vec.len v) s
  have hf : ∀ (l : List T) (s : H), ∃ s', l.foldlM (fun s x => I.hash HI x s) s = ok s' := by
    intro l
    induction l with
    | nil => intro s; exact ⟨s, rfl⟩
    | cons a t ih =>
      intro s
      obtain ⟨s', hs'⟩ := h HI hHI a s
      obtain ⟨s'', hs''⟩ := ih s'
      exact ⟨s'', by simp [List.foldlM_cons, hs', hs'']⟩
  obtain ⟨s2, hs2⟩ := hf v.val s1
  refine ⟨s2, ?_⟩
  simp only [alloc.vec.Vec.Insts.CoreHashHash, alloc.vec.Vec.Insts.CoreHashHash.hash]
  rw [show Usize.Insts.CoreHashHash.hash HI (alloc.vec.Vec.len v) s = ok s1 from hs1, Std.bind_ok]
  exact hs2

/-- `FxBuildHasher::build_hasher` and `FxHasher::{write, finish}` are plain integer arithmetic. -/
theorem rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher.isTotal :
  verified.core.hash.BuildHasher.IsTotal
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher := by
  refine ⟨fun _ => ⟨⟨[]⟩, by
      simp [rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher.build_hasher]⟩,
    fun h s => ⟨⟨h.bytes ++ s.val⟩, by
      simp [rustc_hash.FxHasher.Insts.CoreHashHasher.write]⟩,
    fun h => ⟨MercVerified.Model.fxFinish h.bytes, by
      simp [rustc_hash.FxHasher.Insts.CoreHashHasher.finish]⟩⟩

/-!
# `HashMap` boundary semantics
-/

/-- `HashMap::insert` never fails (for a lawful `Eq` and total `Hash`/`BuildHasher`: the
    instance methods it calls may otherwise fail), and immediately afterwards a lookup of the
    freshly inserted key (through the same equality/hash instances) returns
    exactly that `(key, value)` pair. (With a lawful `Eq`, equal keys are identical, so the
    stored key that `insert` keeps is `k` itself.) -/
theorem std.collections.hash.map.HashMap.insert_spec
  {K : Type} {V : Type} {S : Type} {A : Type} {Clause2_Hasher : Type}
  (corecmpEqInst : core.cmp.Eq K) (corehashHashInst : core.hash.Hash K)
  (corehashBuildHasherInst : verified.core.hash.BuildHasher S Clause2_Hasher)
  (hEq : core.cmp.Eq.IsLawful corecmpEqInst) (hHash : core.hash.Hash.IsTotal corehashHashInst)
  (hBH : verified.core.hash.BuildHasher.IsTotal corehashBuildHasherInst)
  (m : std.collections.hash.map.HashMap K V S A) (k : K) (v : V) :
  ∃ old : Option V, ∃ m' : std.collections.hash.map.HashMap K V S A,
    std.collections.hash.map.HashMap.insert corecmpEqInst corehashHashInst
      corehashBuildHasherInst m k v = ok (old, m') ∧
    std.collections.hash.map.HashMap.get_key_value corecmpEqInst corehashHashInst
      corehashBuildHasherInst (core.borrow.Borrow.Blanket K)
      corehashHashInst corecmpEqInst m' k = ok (some (k, v)) := by
  obtain ⟨r, hr⟩ := MercVerified.Model.makeHash_ok corehashHashInst corehashBuildHasherInst hHash
    hBH m.hash_builder k
  obtain ⟨o, es', he, hf⟩ := MercVerified.Model.insertEntry_ok corecmpEqInst hEq k v m.entries
  refine ⟨o, { m with entries := es' }, by
    simp [std.collections.hash.map.HashMap.insert, hr, he], ?_⟩
  rw [MercVerified.Model.get_key_value_find corecmpEqInst corehashHashInst corehashBuildHasherInst
    hEq hHash hBH]
  simp [hf]

/-- Every value a lookup can return satisfies `P` (lookups through the map's own
    equality/hash instances, the way `strong_intern_signature` queries it). -/
def std.collections.hash.map.HashMap.AllValues
    {K : Type} {V : Type} {S : Type} {A : Type} {Clause2_Hasher : Type}
    (corecmpEqInst : core.cmp.Eq K) (corehashHashInst : core.hash.Hash K)
    (corehashBuildHasherInst : verified.core.hash.BuildHasher S Clause2_Hasher)
    (m : std.collections.hash.map.HashMap K V S A) (P : V → Prop) : Prop :=
  ∀ (q : K) (k : K) (v : V),
    std.collections.hash.map.HashMap.get_key_value corecmpEqInst corehashHashInst
      corehashBuildHasherInst (core.borrow.Borrow.Blanket K)
      corehashHashInst corecmpEqInst m q = ok (some (k, v)) → P v

/-- `HashMap::insert` only ever *adds* the inserted value to what lookups can return: every
    property of all stored values that held before still holds after, provided the inserted
    value has it. (A hash map stores exactly the values inserted into it.) -/
theorem std.collections.hash.map.HashMap.insert_allValues
  {K : Type} {V : Type} {S : Type} {A : Type} {Clause2_Hasher : Type}
  (corecmpEqInst : core.cmp.Eq K) (corehashHashInst : core.hash.Hash K)
  (corehashBuildHasherInst : verified.core.hash.BuildHasher S Clause2_Hasher)
  (hEq : core.cmp.Eq.IsLawful corecmpEqInst) (hHash : core.hash.Hash.IsTotal corehashHashInst)
  (hBH : verified.core.hash.BuildHasher.IsTotal corehashBuildHasherInst)
  (m : std.collections.hash.map.HashMap K V S A) (k : K) (v : V) :
  ∃ old : Option V, ∃ m' : std.collections.hash.map.HashMap K V S A,
    std.collections.hash.map.HashMap.insert corecmpEqInst corehashHashInst
      corehashBuildHasherInst m k v = ok (old, m') ∧
    ∀ P : V → Prop,
      std.collections.hash.map.HashMap.AllValues corecmpEqInst corehashHashInst
        corehashBuildHasherInst m P → P v →
      std.collections.hash.map.HashMap.AllValues corecmpEqInst corehashHashInst
        corehashBuildHasherInst m' P := by
  obtain ⟨r, hr⟩ := MercVerified.Model.makeHash_ok corehashHashInst corehashBuildHasherInst hHash
    hBH m.hash_builder k
  obtain ⟨o, es', he, hf⟩ := MercVerified.Model.insertEntry_ok corecmpEqInst hEq k v m.entries
  refine ⟨o, { m with entries := es' }, by
    simp [std.collections.hash.map.HashMap.insert, hr, he], fun P hP hv q k1 v1 hq => ?_⟩
  rw [MercVerified.Model.get_key_value_find corecmpEqInst corehashHashInst corehashBuildHasherInst
    hEq hHash hBH] at hq
  have hq' := Result.ok_injective hq
  simp only [hf] at hq'
  by_cases hqk : q = k
  · simp only [hqk, ite_true, Option.some.injEq, Prod.mk.injEq] at hq'
    rw [← hq'.2]; exact hv
  · simp only [hqk, ite_false] at hq'
    exact hP q k1 v1 (by
      rw [MercVerified.Model.get_key_value_find corecmpEqInst corehashHashInst
        corehashBuildHasherInst hEq hHash hBH, hq'])

/-- A lookup on a hash map never fails (`HashMap::get_key_value` only hashes and compares). -/
theorem std.collections.hash.map.HashMap.get_key_value_ok
  {K : Type} {V : Type} {S : Type} {A : Type} {Clause2_Hasher : Type}
  (corecmpEqInst : core.cmp.Eq K) (corehashHashInst : core.hash.Hash K)
  (corehashBuildHasherInst : verified.core.hash.BuildHasher S Clause2_Hasher)
  (hEq : core.cmp.Eq.IsLawful corecmpEqInst) (hHash : core.hash.Hash.IsTotal corehashHashInst)
  (hBH : verified.core.hash.BuildHasher.IsTotal corehashBuildHasherInst)
  (m : std.collections.hash.map.HashMap K V S A) (q : K) :
  ∃ o : Option (K × V),
    std.collections.hash.map.HashMap.get_key_value corecmpEqInst corehashHashInst
      corehashBuildHasherInst (core.borrow.Borrow.Blanket K)
      corehashHashInst corecmpEqInst m q = ok o :=
  ⟨_, MercVerified.Model.get_key_value_find corecmpEqInst corehashHashInst corehashBuildHasherInst
    hEq hHash hBH m q⟩

/-- A lookup that finds an entry returns a stored key that the map's own equality test reports
    equal to the query (`HashMap::get_key_value` only returns entries whose key equals `q`). -/
theorem std.collections.hash.map.HashMap.get_key_value_eq
  {K : Type} {V : Type} {S : Type} {A : Type} {Clause2_Hasher : Type}
  (corecmpEqInst : core.cmp.Eq K) (corehashHashInst : core.hash.Hash K)
  (corehashBuildHasherInst : verified.core.hash.BuildHasher S Clause2_Hasher)
  (m : std.collections.hash.map.HashMap K V S A) (q k : K) (v : V)
  (h : std.collections.hash.map.HashMap.get_key_value corecmpEqInst corehashHashInst
      corehashBuildHasherInst (core.borrow.Borrow.Blanket K)
      corehashHashInst corecmpEqInst m q = ok (some (k, v))) :
  corecmpEqInst.partialEqInst.eq q k = ok true := by
  unfold std.collections.hash.map.HashMap.get_key_value at h
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  · obtain ⟨r, -, h⟩ := MercVerified.Model.bind_eq_ok_inv h
    exact MercVerified.Model.findEntry_eq corecmpEqInst q _ k v h

/-- `HashMap::default` succeeds when `S::default` does, and yields an empty map: every lookup
    finds nothing. -/
theorem std.collections.hash.map.HashMapKVSGlobal.default_spec
  (K : Type) (V : Type) {S : Type} (coredefaultDefaultInst : core.default.Default S)
  (hdefault : ∃ s, coredefaultDefaultInst.default = ok s) :
  ∃ m : std.collections.hash.map.HashMap K V S alloc.alloc.Global,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default K V
      coredefaultDefaultInst = ok m ∧
    ∀ {Clause2_Hasher : Type} (corecmpEqInst : core.cmp.Eq K) (corehashHashInst : core.hash.Hash K)
      (corehashBuildHasherInst : verified.core.hash.BuildHasher S Clause2_Hasher)
      (_hHash : core.hash.Hash.IsTotal corehashHashInst)
      (_hBH : verified.core.hash.BuildHasher.IsTotal corehashBuildHasherInst) (q : K),
      std.collections.hash.map.HashMap.get_key_value corecmpEqInst corehashHashInst
        corehashBuildHasherInst (core.borrow.Borrow.Blanket K)
        corehashHashInst corecmpEqInst m q = ok none := by
  obtain ⟨s, hs⟩ := hdefault
  refine ⟨⟨[], s⟩, by
    simp [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default, hs], ?_⟩
  intro _ _ _ _ _ _ q
  simp [std.collections.hash.map.HashMap.get_key_value]

/-- Inserting `k ↦ v` leaves all lookups of keys the map's own equality test
    reports as *different* from `k` untouched. -/
theorem std.collections.hash.map.HashMap.insert_get_key_value_other
  {K : Type} {V : Type} {S : Type} {A : Type} {Clause2_Hasher : Type}
  (corecmpEqInst : core.cmp.Eq K) (corehashHashInst : core.hash.Hash K)
  (corehashBuildHasherInst : verified.core.hash.BuildHasher S Clause2_Hasher)
  (hEq : core.cmp.Eq.IsLawful corecmpEqInst) (hHash : core.hash.Hash.IsTotal corehashHashInst)
  (hBH : verified.core.hash.BuildHasher.IsTotal corehashBuildHasherInst)
  (m : std.collections.hash.map.HashMap K V S A) (k : K) (v : V) (q : K)
  (hneq : corecmpEqInst.partialEqInst.eq k q = ok false) :
  ∃ old : Option V, ∃ m' : std.collections.hash.map.HashMap K V S A,
    std.collections.hash.map.HashMap.insert corecmpEqInst corehashHashInst
      corehashBuildHasherInst m k v = ok (old, m') ∧
    std.collections.hash.map.HashMap.get_key_value corecmpEqInst corehashHashInst
      corehashBuildHasherInst (core.borrow.Borrow.Blanket K)
      corehashHashInst corecmpEqInst m' q =
    std.collections.hash.map.HashMap.get_key_value corecmpEqInst corehashHashInst
      corehashBuildHasherInst (core.borrow.Borrow.Blanket K)
      corehashHashInst corecmpEqInst m q := by
  obtain ⟨r, hr⟩ := MercVerified.Model.makeHash_ok corehashHashInst corehashBuildHasherInst hHash
    hBH m.hash_builder k
  obtain ⟨o, es', he, hf⟩ := MercVerified.Model.insertEntry_ok corecmpEqInst hEq k v m.entries
  refine ⟨o, { m with entries := es' }, by
    simp [std.collections.hash.map.HashMap.insert, hr, he], ?_⟩
  have hqk : q ≠ k := by
    intro hh
    obtain ⟨b, hb, hbi⟩ := hEq k q
    rw [hneq] at hb
    obtain rfl := Result.ok_injective hb
    exact absurd (hbi.2 hh.symm) (by simp)
  rw [MercVerified.Model.get_key_value_find corecmpEqInst corehashHashInst corehashBuildHasherInst
    hEq hHash hBH, MercVerified.Model.get_key_value_find corecmpEqInst corehashHashInst
    corehashBuildHasherInst hEq hHash hBH]
  simp [hf, hqk]
