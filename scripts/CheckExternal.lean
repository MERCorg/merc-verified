import Lean

/-!
# External-model check for `MercVerified` (human-vetted)

Verifies the External-model invariants for `MercVerified/Code/`:

1. **Zero axioms**: `TypesExternal`, `FunsExternal`, and `FunsExternalSpecs` declare no `axiom`s.
2. **Type coverage**: every declaration in `TypesExternal_Template` is defined (not an `axiom`) in
   `TypesExternal` with a definitionally equal type (at matching universes or `Type 0`).
3. **Function coverage**: every declaration in `FunsExternal_Template` is defined (not an `axiom`)
   in `FunsExternal` with a definitionally equal type (at matching universes or `Type 0`).
4. **No template imports**: `MercVerified` does not transitively import `TypesExternal_Template` or
   `FunsExternal_Template`.
5. **Irreducibility**: every `FunsExternal_Template` function implemented in `FunsExternal` is
   marked `@[irreducible]`, so downstream proofs go through spec theorems rather than unfolding
   model definitions.

Usage, from the Lean project directory `lean/`:
* `lake env lean --run ../scripts/CheckExternal.lean`
  (requires `MercVerified`, `MercVerified.Code.TypesExternal_Template`, and
  `MercVerified.Code.FunsExternal_Template` to be built — `lake build` builds all three.)
-/

open Lean

def typesTplMod : Name := `MercVerified.Code.TypesExternal_Template
def funsTplMod : Name := `MercVerified.Code.FunsExternal_Template
def typesActualMod : Name := `MercVerified.Code.TypesExternal
def funsActualMod : Name := `MercVerified.Code.FunsExternal
def specsActualMod : Name := `MercVerified.Code.FunsExternalSpecs
def rootMod : Name := `MercVerified

def externalModules : List Name := [typesActualMod, funsActualMod, specsActualMod]

def numbered (pre s : String) : Bool :=
  s.startsWith pre && (let rest := s.drop pre.length; !rest.isEmpty && rest.all Char.isDigit)

def isGenerated (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n || ci.isCtor ||
    (match ci with | .recInfo _ => true | _ => false) ||
    (env.getProjectionFnInfo? n).isSome ||
    (match n with
     | .str p s =>
       (env.find? p).isSome &&
         (numbered "eq_" s || numbered "match_" s || numbered "proof_" s ||
          ["injEq", "inj", "sizeOf_spec", "ctorIdx", "eq_def", "ext", "ext_iff", "mk", "congr_simp"].contains s)
     | _ => false)

def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  return env.header.moduleNames[idx.toNat]!

def ownedDecls (env : Environment) (mod : Name) : Array (Name × ConstantInfo) := Id.run do
  let mut res : Array (Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.toList do
    if moduleOf env n == some mod then
      if !isPrivateName n && !isGenerated env n ci then
        res := res.push (n, ci)
  return res.qsort (fun a b => a.1.toString < b.1.toString)

/-- Check that `ciTpl.type` is definitionally equal to `ciActual.type` in `envActual`.
    All Rust types live at `Type 0` (`Level.zero`), whereas Aeneas templates often leave type
    parameters universe-polymorphic (`Type _`) that models specialize partially or fully to `Type 0`.
    We check both:
    1. Specializing all universe parameters of both types to `Level.zero` yields defeq types.
    2. `ciActual.type` is a universe specialization of `ciTpl.type` (or vice versa). -/
def typesDefEq (envActual : Environment) (ciTpl ciActual : ConstantInfo) : IO (Except String Unit) := do
  let tplZero := ciTpl.type.instantiateLevelParams ciTpl.levelParams (ciTpl.levelParams.map (fun _ => Level.zero))
  let actualZero := ciActual.type.instantiateLevelParams ciActual.levelParams (ciActual.levelParams.map (fun _ => Level.zero))
  let metaM : MetaM (Except String Unit) := Meta.withTransparency .reducible do
    let eqZero ← Meta.isDefEq tplZero actualZero
    if !eqZero then
      return .error s!"type mismatch at Type 0:\n  template: {tplZero}\n  actual:   {actualZero}"
    let tplInst ← do
      let mvars ← ciTpl.levelParams.mapM (fun _ => Meta.mkFreshLevelMVar)
      pure (ciTpl.type.instantiateLevelParams ciTpl.levelParams mvars)
    if ← Meta.isDefEq tplInst ciActual.type then
      return .ok ()
    let actualInst ← do
      let mvars ← ciActual.levelParams.mapM (fun _ => Meta.mkFreshLevelMVar)
      pure (ciActual.type.instantiateLevelParams ciActual.levelParams mvars)
    if ← Meta.isDefEq ciTpl.type actualInst then
      return .ok ()
    return .error s!"universe constraint mismatch:\n  template ({ciTpl.levelParams}): {ciTpl.type}\n  actual   ({ciActual.levelParams}): {ciActual.type}"
  let (res, _) ← (metaM.run' {} {}).toIO { fileName := "<CheckExternal>", fileMap := default } { env := envActual }
  return res

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let envTypesTpl ← importModules #[{ module := typesTplMod }] {} (level := .exported)
  let envFunsTpl ← importModules #[{ module := funsTplMod }] {} (level := .exported)
  let envActual ← importModules #[{ module := rootMod }, { module := specsActualMod }] {} (level := .private)

  let mut ok := true

  -- Check A: zero axioms in TypesExternal, FunsExternal, FunsExternalSpecs
  let mut extAxioms : Array (Name × Name) := #[]
  let mut extThms : Nat := 0
  let mut extDefs : Nat := 0
  for (n, ci) in envActual.constants.toList do
    let some m := moduleOf envActual n | continue
    unless externalModules.contains m do continue
    match ci with
    | .axiomInfo _ => extAxioms := extAxioms.push (m, n)
    | .thmInfo _ => extThms := extThms + 1
    | .defnInfo _ => extDefs := extDefs + 1
    | _ => pure ()
  if !extAxioms.isEmpty then
    ok := false
    for (m, n) in extAxioms.qsort (fun a b => a.2.toString < b.2.toString) do
      IO.eprintln s!"error [Check A]: axiom `{n}` declared in `{m}`"
  if extThms == 0 then
    ok := false
    IO.eprintln "error [Check A]: expected theorems in External modules, found 0 (check OLeanLevel)"

  -- Check B: every TypesExternal_Template declaration is defined in TypesExternal with defeq type
  let typeDecls := ownedDecls envTypesTpl typesTplMod
  for (n, ciTpl) in typeDecls do
    match envActual.find? n with
    | none =>
      ok := false
      IO.eprintln s!"error [Check B]: template type `{n}` missing from `{typesActualMod}`"
    | some ciActual =>
      if moduleOf envActual n != some typesActualMod then
        ok := false
        IO.eprintln s!"error [Check B]: template type `{n}` owned by `{moduleOf envActual n}` instead of `{typesActualMod}`"
      else if let .axiomInfo _ := ciActual then
        ok := false
        IO.eprintln s!"error [Check B]: template type `{n}` is an axiom in `{typesActualMod}`"
      else
        match ← typesDefEq envActual ciTpl ciActual with
        | .ok () => pure ()
        | .error msg =>
          ok := false
          IO.eprintln s!"error [Check B]: `{n}`: {msg}"

  -- Check C & E: every FunsExternal_Template declaration is defined in FunsExternal, defeq, and @[irreducible]
  let funDecls := ownedDecls envFunsTpl funsTplMod
  let mut irreducibleCount : Nat := 0
  for (n, ciTpl) in funDecls do
    match envActual.find? n with
    | none =>
      ok := false
      IO.eprintln s!"error [Check C]: template function `{n}` missing from `{funsActualMod}`"
    | some ciActual =>
      if moduleOf envActual n != some funsActualMod then
        ok := false
        IO.eprintln s!"error [Check C]: template function `{n}` owned by `{moduleOf envActual n}` instead of `{funsActualMod}`"
      else if let .axiomInfo _ := ciActual then
        ok := false
        IO.eprintln s!"error [Check C]: template function `{n}` is an axiom in `{funsActualMod}`"
      else
        match ← typesDefEq envActual ciTpl ciActual with
        | .ok () => pure ()
        | .error msg =>
          ok := false
          IO.eprintln s!"error [Check C]: `{n}`: {msg}"
        let (irred, _) ← Core.CoreM.toIO (Lean.isIrreducible n) { fileName := "<CheckExternal>", fileMap := default } { env := envActual }
        if irred then
          irreducibleCount := irreducibleCount + 1
        else
          ok := false
          IO.eprintln s!"error [Check E]: external function `{n}` in `{funsActualMod}` is not marked @[irreducible]"

  -- Check D: no *_Template module imported by MercVerified or FunsExternalSpecs
  for tpl in [typesTplMod, funsTplMod] do
    if envActual.header.moduleNames.contains tpl then
      ok := false
      IO.eprintln s!"error [Check D]: `{rootMod}` or `{specsActualMod}` transitively imports template `{tpl}`"

  if ok then
    IO.println s!"CheckExternal OK: 0 axioms ({extDefs} defs, {extThms} theorems in External modules), {typeDecls.size} external types matched, {funDecls.size} external functions matched ({irreducibleCount} @[irreducible]), no template imports."
    return 0
  else
    return 1
