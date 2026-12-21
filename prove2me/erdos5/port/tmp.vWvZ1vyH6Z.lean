/-
Dump the declaration graph of a Lean project as JSON lines.
Usage (from the project directory): copy this file, replace Erdos5 by the root module, /home/user/erdosmath/prove2me/erdos5/graph.jsonl
by the output path and `Erdos5 by the project prefix (for several projects: `A, `B without the
first backtick, e.g. ThreePrimes, `ElliottHalberstam), then `lake env lean` it.
-/
import Erdos5
open Lean Meta

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"

run_meta do
  let env ← getEnv
  let pfxs : List Name := [``Erdos5]
  let out := "/home/user/erdosmath/prove2me/erdos5/graph.jsonl"
  let mut lines : Array String := #[]
  for modName in env.header.moduleNames, mdata in env.header.moduleData do
   unless pfxs.any (·.isPrefixOf modName) do continue
   for n in mdata.constNames do
    let some ci := env.find? n | continue
    let inProj (c : Name) : Bool := match env.getModuleIdxFor? c with
      | some i => pfxs.any (·.isPrefixOf env.header.moduleNames[i.toNat]!)
      | none => false
    let tdeps := ci.type.getUsedConstants.filter inProj
    let vdeps := ((ci.value? (allowOpaque := true)).map (·.getUsedConstants.filter inProj)).getD #[]
    let rng ← findDeclarationRanges? n
    let (sl, el, ssl) := match rng with
      | some r => (r.range.pos.line, r.range.endPos.line, r.selectionRange.pos.line)
      | none => (0, 0, 0)
    let doc ← findDocString? env n
    let j := Json.mkObj [
      ("name", toJson n.toString), ("module", toJson modName.toString),
      ("kind", toJson (kindOf ci)), ("isPrivate", toJson (isPrivateName n)),
      ("isInstance", toJson (isInstanceCore env n)),
      ("hasDoc", toJson doc.isSome),
      ("startLine", toJson sl), ("endLine", toJson el), ("selLine", toJson ssl),
      ("typeDeps", toJson (tdeps.map (·.toString))),
      ("valueDeps", toJson (vdeps.map (·.toString)))]
    lines := lines.push j.compress
  IO.FS.writeFile out (String.intercalate "\n" lines.toList)
  logInfo m!"wrote {lines.size} rows"
