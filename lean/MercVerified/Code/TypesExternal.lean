module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048

/-! # External types: models

The types that Aeneas leaves opaque (`TypesExternal_Template.lean`, generated) are declared here
as models following the Rust source they cite. -/

namespace MercVerified.Model

/-- The kind of a binder (`merc_data::BinderType`, `data_expression.rs:44`). -/
inductive BinderType where
  | lambda | forall_ | exists_ | setComp | bagComp
  deriving DecidableEq, Repr

end MercVerified.Model

/-- [std::collections::hash::map::HashMap]
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 245:0-250:1
    Name pattern: [std::collections::hash::map::HashMap]
    Visibility: public
    Model: the entries and the hasher. Buckets, capacity and control bytes (hashbrown) are not modelled. -/
@[rust_type "std::collections::hash::map::HashMap"]
structure std.collections.hash.map.HashMap (K : Type) (V : Type) (S : Type) (A : Type) :
    Type where
  /-- The entries in insertion order. This is not Rust's iteration order, which is not modelled
  (no iteration over a `HashMap` is translated). -/
  entries : List (K × V)
  /-- The `BuildHasher` the map was created with (`hash_builder` of `std`'s `HashMap`). -/
  hash_builder : S

/-- [std::collections::hash::set::HashSet]
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 126:0-130:1
    Name pattern: [std::collections::hash::set::HashSet]
    Visibility: public
    Model: a `HashMap<T, ()>` (`set.rs`), so the elements and the hasher. -/
@[rust_type "std::collections::hash::set::HashSet"]
structure std.collections.hash.set.HashSet (T : Type) (S : Type) (A : Type) : Type where
  /-- The elements in insertion order (not Rust's iteration order, which is not modelled). -/
  entries : List T
  /-- The `BuildHasher` the set was created with. -/
  hash_builder : S

/-- [merc_data::data_expression::inner::DataFunctionSymbol]
    Source: '3rd-party/merc/crates/rewriter/data/src/data_expression.rs', lines 218:4-218:33
    Name pattern: [merc_data::data_expression::inner::DataFunctionSymbol]
    Visibility: public
    Model: its name and sort (as abstract strings; in Rust `sort` is a `SortExpression` and ATerm tags `OpId`/`OpIdNoIndex` can also distinguish symbols, though `SetAutomatonStep` never projects these fields and only uses abstract equality). -/
@[rust_type "merc_data::data_expression::inner::DataFunctionSymbol"]
structure merc_data.data_expression.inner.DataFunctionSymbol : Type where
  /-- The name of the symbol. -/
  ident : String
  /-- Its sort. The model does not look inside sorts: they only distinguish symbols. -/
  sort : String
  deriving DecidableEq, Repr

/-- [merc_data::data_expression::inner::DataFunctionSymbolRef]
    Source: '3rd-party/merc/crates/rewriter/data/src/data_expression.rs', lines 54:0-54:20
    Name pattern: [merc_data::data_expression::inner::DataFunctionSymbolRef]
    Visibility: public
    Model: a borrowed symbol is the symbol. -/
@[rust_type "merc_data::data_expression::inner::DataFunctionSymbolRef"]
abbrev merc_data.data_expression.inner.DataFunctionSymbolRef : Type :=
  merc_data.data_expression.inner.DataFunctionSymbol

/-- [merc_data::data_expression::inner::DataExpression]
    Source: '3rd-party/merc/crates/rewriter/data/src/data_expression.rs', lines 74:4-74:29
    Name pattern: [merc_data::data_expression::inner::DataExpression]
    Visibility: public
    Model: the kinds of `DataExpressionKind` (`data_expression.rs:737`). merc's terms are maximally shared, so two expressions are the same term exactly when they are structurally equal. Set and bag enumerations are not represented in merc either. -/
@[rust_type "merc_data::data_expression::inner::DataExpression"]
inductive merc_data.data_expression.inner.DataExpression : Type where
  /-- A variable `DataVarId(name, sort)`. -/
  | var (ident : String) (sort : String)
  /-- A function symbol `OpId(name, sort)`, as a constant. -/
  | sym (f : merc_data.data_expression.inner.DataFunctionSymbol)
  /-- An application `head(args)`; the head is a function symbol in a first-order term and any
  expression in a higher-order one. -/
  | app (head : merc_data.data_expression.inner.DataExpression)
      (args : List merc_data.data_expression.inner.DataExpression)
  /-- A machine number, a value in `[0, 2^64 - 1]`. -/
  | num (n : Std.U64)
  /-- A lambda, quantifier or set/bag comprehension `Binder(kind, variables, body)`. -/
  | binder (kind : MercVerified.Model.BinderType) (vars : List (String × String))
      (body : merc_data.data_expression.inner.DataExpression)
  /-- A where clause `Whr(body, [x₁ = e₁, …])`, as the variables and the expressions. -/
  | whr (body : merc_data.data_expression.inner.DataExpression) (vars : List (String × String))
      (values : List merc_data.data_expression.inner.DataExpression)

mutual

/-- Decidable equality of data expressions (written out: Lean derives none for a nested
inductive). -/
def merc_data.data_expression.inner.DataExpression.decEq : (a b : merc_data.data_expression.inner.DataExpression) → Decidable (a = b)
  | .var x s, .var y t =>
    if h : x = y ∧ s = t then isTrue (by rw [h.1, h.2])
    else isFalse fun c => h (by cases c; exact ⟨rfl, rfl⟩)
  | .var _ _, .sym _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .var _ _, .app _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .var _ _, .num _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .var _ _, .binder _ _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .var _ _, .whr _ _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .sym _, .var _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .sym f, .sym g =>
    if h : f = g then isTrue (by rw [h]) else isFalse fun c => h (by cases c; rfl)
  | .sym _, .app _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .sym _, .num _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .sym _, .binder _ _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .sym _, .whr _ _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .app _ _, .var _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .app _ _, .sym _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .app a xs, .app b ys =>
    match merc_data.data_expression.inner.DataExpression.decEq a b, merc_data.data_expression.inner.DataExpression.decEqList xs ys with
    | isTrue h, isTrue e => isTrue (by rw [h, e])
    | isFalse h, _ => isFalse fun c => h (by cases c; rfl)
    | _, isFalse e => isFalse fun c => e (by cases c; rfl)
  | .app _ _, .num _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .app _ _, .binder _ _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .app _ _, .whr _ _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .num _, .var _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .num _, .sym _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .num _, .app _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .num n, .num m =>
    if h : n = m then isTrue (by rw [h]) else isFalse fun c => h (by cases c; rfl)
  | .num _, .binder _ _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .num _, .whr _ _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .binder _ _ _, .var _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .binder _ _ _, .sym _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .binder _ _ _, .app _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .binder _ _ _, .num _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .binder k vs a, .binder k' ws b =>
    if h : k = k' ∧ vs = ws then
      match merc_data.data_expression.inner.DataExpression.decEq a b with
      | isTrue e => isTrue (by rw [h.1, h.2, e])
      | isFalse e => isFalse fun c => e (by cases c; rfl)
    else isFalse fun c => h (by cases c; exact ⟨rfl, rfl⟩)
  | .binder _ _ _, .whr _ _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .whr _ _ _, .var _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .whr _ _ _, .sym _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .whr _ _ _, .app _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .whr _ _ _, .num _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .whr _ _ _, .binder _ _ _ => isFalse fun c => merc_data.data_expression.inner.DataExpression.noConfusion c
  | .whr a vs es, .whr b ws fs =>
    if h : vs = ws then
      match merc_data.data_expression.inner.DataExpression.decEq a b, merc_data.data_expression.inner.DataExpression.decEqList es fs with
      | isTrue e, isTrue e' => isTrue (by rw [h, e, e'])
      | isFalse e, _ => isFalse fun c => e (by cases c; rfl)
      | _, isFalse e => isFalse fun c => e (by cases c; rfl)
    else isFalse fun c => h (by cases c; rfl)

/-- Decidable equality of lists of data expressions. -/
def merc_data.data_expression.inner.DataExpression.decEqList : (xs ys : List merc_data.data_expression.inner.DataExpression) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro c; cases c)
  | _ :: _, [] => isFalse (by intro c; cases c)
  | a :: xs, b :: ys =>
    match merc_data.data_expression.inner.DataExpression.decEq a b, merc_data.data_expression.inner.DataExpression.decEqList xs ys with
    | isTrue h, isTrue e => isTrue (by rw [h, e])
    | isFalse h, _ => isFalse fun c => h (List.cons.inj c).1
    | _, isFalse e => isFalse fun c => e (List.cons.inj c).2

end

instance : DecidableEq merc_data.data_expression.inner.DataExpression := merc_data.data_expression.inner.DataExpression.decEq

/-- [merc_unsafety::stable_pointer_set::StablePointer]
    Source: '3rd-party/merc/crates/core/unsafety/src/stable_pointer_set.rs', lines 47:0-47:46
    Name pattern: [merc_unsafety::stable_pointer_set::StablePointer]
    Visibility: public
    Model: no content. The translated code only passes these pointers on (`Term::shared`), it never inspects them. -/
@[rust_type "merc_unsafety::stable_pointer_set::StablePointer"]
def merc_unsafety.stable_pointer_set.StablePointer (T : Type _) : Type := Unit

/-- [merc_aterm::storage::shared_term::SharedTerm]
    Source: '3rd-party/merc/crates/core/aterm/src/storage/shared_term.rs', lines 33:0-33:21
    Name pattern: [merc_aterm::storage::shared_term::SharedTerm]
    Visibility: public
    Model: no content (see `StablePointer`). -/
@[rust_type "merc_aterm::storage::shared_term::SharedTerm"]
def merc_aterm.storage.shared_term.SharedTerm : Type := Unit

/-- [merc_aterm::aterm::ATermRef]
    Source: '3rd-party/merc/crates/core/aterm/src/aterm.rs', lines 84:0-84:23
    Name pattern: [merc_aterm::aterm::ATermRef]
    Visibility: public
    Model: a data expression. The translated code borrows only data expressions as terms (`Term::borrow`), and only to test their kind (`is_data_variable`). -/
@[rust_type "merc_aterm::aterm::ATermRef"]
abbrev merc_aterm.aterm.ATermRef : Type := merc_data.data_expression.inner.DataExpression

/-- [merc_collections::compressed_vec::ByteCompressedVec]
    Source: '3rd-party/merc/crates/core/collections/src/compressed_vec.rs', lines 30:0-30:31
    Name pattern: [merc_collections::compressed_vec::ByteCompressedVec]
    Visibility: public
    Model: the list of entries (`compressed_vec.rs:30`). The byte encoding through `CompressedEntry` is not modelled: the model assumes `from_bytes` recovers what `to_bytes` wrote, which holds for merc's instances (`usize`, `TagIndex`) but is not proved. -/
@[rust_type "merc_collections::compressed_vec::ByteCompressedVec"]
structure merc_collections.compressed_vec.ByteCompressedVec (T : Type) : Type where
  /-- The entries, in order. merc stores them as bytes (`data`, `bytes_per_entry`); the encoding is
  not modelled. -/
  entries : List T

/-- [merc_io::progress::TimeProgress]
    Source: '3rd-party/merc/crates/core/io/src/progress.rs', lines 9:0-9:26
    Name pattern: [merc_io::progress::TimeProgress]
    Visibility: public
    Model: a stateless ticker (`progress.rs:9`); the stored progress callback is not modelled. -/
@[rust_type "merc_io::progress::TimeProgress"]
structure merc_io.progress.TimeProgress (T : Type) : Type where
  /-- No state: the ticker only decides when to invoke its stored callback (e.g. logging progress),
  which is not modelled. -/
  mk ::

/-- [merc_utilities::timing::Timing]
    Source: '3rd-party/merc/crates/core/utilities/src/timing.rs', lines 13:0-13:17
    Name pattern: [merc_utilities::timing::Timing]
    Visibility: public
    Model: stateless (`timing.rs`); durations are not modelled. -/
@[rust_type "merc_utilities::timing::Timing"]
structure merc_utilities.timing.Timing : Type where
  /-- No state: the recorded durations are not modelled. -/
  mk ::

/-- [rustc_hash::FxHasher]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.2/src/lib.rs', lines 63:0-63:19
    Name pattern: [rustc_hash::FxHasher]
    Visibility: public
    Model: flattened bytes written (`rustc-hash` 2.1.2 `lib.rs:63`, a `usize` state). In Rust,
    `FxHasher::write` hashes each written slice separately (mixing slice boundaries/lengths), so
    the real state depends on slice boundaries too; this model only records the concatenated bytes
    and leaves `finish` unspecified (exposing only totality). -/
@[rust_type "rustc_hash::FxHasher"]
structure rustc_hash.FxHasher : Type where
  /-- The concatenated bytes written so far. The actual `FxHasher` state also depends on slice
  boundaries (`write` hashes each slice with its length); this model does not compute the hash and
  only exposes totality of `write`/`finish`. -/
  bytes : List Std.U8

/-- [smallvec::SmallVec]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.6/src/lib.rs', lines 889:0-889:29
    Name pattern: [smallvec::SmallVec]
    Visibility: public
    Model: the list of its elements. -/
@[rust_type "smallvec::SmallVec"]
structure smallvec.SmallVec (A : Type) (Clause0_Item : Type) : Type where
  /-- The elements, in order. A `SmallVec` with more than `A::size()` elements keeps them on the
  heap; where they are stored is not modelled. -/
  val : List Clause0_Item
