import Lean
import Lean.Replay
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 20000
-- Reuse the J4B IA node encoding, keeping declaration IDs local to this dump.
private def fields (a : Array Name) := toJson (a.map Name.toString)
private def tag : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .inductInfo _ => "inductive"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
private abbrev DataMap := Std.HashMap ExprStructEq Nat
private partial def saveExpr (out : IO.FS.Handle) (e : Expr) : StateT DataMap IO Nat := do
  if let some x := (← get).get? (ExprStructEq.mk e) then return x
  let val ← match e with
    | .bvar i => pure #[toJson "b",toJson i]
    | .fvar .. | .mvar .. => throw (IO.userError "open kernel term")
    | .sort l => pure #[toJson "sort",toJson (reprStr l)]
    | .const n lv => pure #[toJson "const",toJson n.toString,toJson (reprStr lv)]
    | .app f x => do pure #[toJson "app",toJson (← saveExpr out f),toJson (← saveExpr out x)]
    | .lam n t b bi => do pure #[toJson "lam",toJson n.toString,toJson (← saveExpr out t),toJson (← saveExpr out b),toJson (reprStr bi)]
    | .forallE n t b bi => do pure #[toJson "pi",toJson n.toString,toJson (← saveExpr out t),toJson (← saveExpr out b),toJson (reprStr bi)]
    | .letE n t v b nd => do pure #[toJson "let",toJson n.toString,toJson (← saveExpr out t),toJson (← saveExpr out v),toJson (← saveExpr out b),toJson nd]
    | .lit l => pure #[toJson "lit",toJson (reprStr l)]
    | .mdata _ b => do pure #[toJson "meta",toJson (← saveExpr out b)]
    | .proj n i b => do pure #[toJson "proj",toJson n.toString,toJson i,toJson (← saveExpr out b)]
  let id := (← get).size
  modify (fun s => s.insert (ExprStructEq.mk e) id)
  out.putStrLn ("D " ++ Json.compress (Json.arr val))
  return id

def same (a b : ConstantInfo) : Bool :=
  a.levelParams == b.levelParams && tag a == tag b && Expr.equal a.type b.type &&
    match a.value? true, b.value? true with
    | none, none => true
    | some x, some y => Expr.equal x y
    | _, _ => false

-- R3 audit driver. The preceding expression codec and equality predicate retain
-- the encoding of the frozen IA Replay.lean. No prior project's object file is loaded.
def main (args : List String) : IO Unit := do
  let [modList, externalList, fileOut] := args | throw (IO.userError "arguments")
  initSearchPath (← findSysroot)
  let external ← IO.FS.lines externalList
  let internal ← IO.FS.lines modList
  unless external.size == 25 && internal.size == 69 do throw (IO.userError "module count")
  let imports := external.map (fun s => ({module := s.toName} : Import))
  let origin ← importModules imports {} 0
  let f ← IO.FS.Handle.mk fileOut .write
  let mut table : Std.HashMap Name ConstantInfo := {}
  let mut bindings : Array (String × Name) := #[]
  for mod in internal do
    let p := ".lake/build/lib/lean/" ++ mod.replace "." "/" ++ ".olean"
    let (md,_) ← readModuleData p
    f.putStrLn ("M " ++ mod)
    for d in md.constants do
      if origin.contains d.name then throw (IO.userError "collision with external module")
      if d.isUnsafe || d.isPartial then
        f.putStrLn ("X " ++ Json.compress (Json.arr #[toJson mod, toJson d.name.toString, toJson (tag d), toJson d.isUnsafe, toJson d.isPartial]))
        continue
      if tag d == "axiom" || tag d == "opaque" then throw (IO.userError "new axiom or opaque")
      if let some a := table[d.name]? then
        unless same d a do throw (IO.userError "inconsistent duplicate")
      table := table.insert d.name d
      bindings := bindings.push (mod,d.name)
  IO.println s!"roots={external.size} modules={internal.size} safe={table.size} occurrences={bindings.size}"
  let replayed ← Environment.replay table origin
  let mut store : DataMap := {}
  for (mod,n) in bindings do
    let some d := replayed.find? n | throw (IO.userError "replay incomplete")
    unless same d table[n]! do throw (IO.userError s!"replay mismatch {n}")
    let (i,st) ← (saveExpr f d.type).run store
    store := st
    let mut valId := Json.null
    let mut names := #[]
    if let some v := d.value? true then
      names := v.getUsedConstants
      let (j,st') ← (saveExpr f v).run store
      store := st'
      valId := toJson j
    let recd := #[toJson mod, toJson n.toString, toJson (tag d), toJson d.isUnsafe, toJson d.isPartial,
      fields d.type.getUsedConstants, fields names, toJson i,valId]
    f.putStrLn ("L " ++ Json.compress (Json.arr recd))
  let mut queue := bindings.map Prod.snd
  let mut done : NameSet := {}
  let mut pos := 0
  while pos < queue.size do
    let n := queue[pos]!
    pos := pos + 1
    if done.contains n then continue
    let some c := replayed.find? n | throw (IO.userError "missing dependency")
    if c.isUnsafe || c.isPartial then throw (IO.userError s!"bad reachable {n}")
    if tag c == "axiom" && !["propext","Quot.sound","Classical.choice"].contains n.toString then
      throw (IO.userError s!"unexpected axiom {n}")
    done := done.insert n
    let mut refs := c.type.getUsedConstants
    if let some v := c.value? true then refs := refs ++ v.getUsedConstants
    if let .inductInfo h := c then refs := refs ++ h.ctors.toArray
    let recd := #[toJson n.toString,toJson (tag c),toJson c.isUnsafe,toJson c.isPartial,fields refs]
    f.putStrLn ("G " ++ Json.compress (Json.arr recd))
    for k in refs do
      if !done.contains k then queue := queue.push k
  f.flush
  IO.println s!"PASS same-kernel replay; expression nodes={store.size}"
