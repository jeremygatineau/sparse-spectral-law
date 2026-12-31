module

public import Lean

public section

open Lean

/-! List the import closure of a root module with the package each module
comes from and its declaration counts, reading only module headers and
constant tables from the .olean files. Nothing is elaborated or checked here;
the counts are for the replay summary.

Run from the repository root:
  lake env lean --run tools/lean_replay/Closure.lean ROOT [NAMES_FILE PKG...]

Output, one line per module in import order (dependencies first):
`module<TAB>package<TAB>constants<TAB>replayable` where `replayable` counts the
constants that are neither unsafe nor partial: the ones that
`Lean.Kernel.Environment.replay` (used by leanchecker) sends to the kernel.
The package is `SparseLaw` for this repository's build, the directory name
under `.lake/packages/` for a dependency, and `core` for the toolchain.

With NAMES_FILE and packages, also write to NAMES_FILE the replayable constants
of those packages' modules whose names `leanexport` can read back from its
command line (it parses each argument as a name literal), one per line, and
print a `#names` line with the number written and the number left out.

A `#distinct` line gives the number of distinct constant names in the
closure. `#duplicates` counts names defined by more than one module, split
into identical copies (same type, universe parameters and value) and
different ones, each of which is listed on a `#duplicate` line. A replay of
the whole closure from an empty environment keeps one copy per name. -/

def packageOf (cwd : System.FilePath) (olean : System.FilePath) : String :=
  let p := olean.toString
  let pkgs := (cwd / ".lake" / "packages").toString ++ "/"
  let own := (cwd / ".lake" / "build").toString ++ "/"
  if p.startsWith pkgs then
    ((p.drop pkgs.length).takeWhile (· != '/')).toString
  else if p.startsWith own then "SparseLaw"
  else "core"

structure St where
  seen : NameSet := {}
  lines : Array String := #[]
  names : Array Name := #[]
  omitted : Nat := 0
  /-- Every constant seen so far, with its module, to detect names defined twice. -/
  defs : NameMap (Name × ConstantInfo) := {}
  dupSame : Nat := 0
  dupDiff : Array String := #[]

partial def visit (cwd : System.FilePath) (pkgs : List String) (m : Name) : StateT St IO Unit := do
  if (← get).seen.contains m then return
  modify fun s => { s with seen := s.seen.insert m }
  let file ← findOLean m
  -- All parts (exported, server, private); the last one subsumes the others.
  let mut fnames := #[file]
  let sFile := OLeanLevel.server.adjustFileName file
  if ← sFile.pathExists then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName file
    if ← pFile.pathExists then fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  let some (md, _) := parts[0]? | throw <| IO.userError s!"failed to read {file}"
  for i in md.imports do visit cwd pkgs i.module
  let some (last, _) := parts.back? | throw <| IO.userError s!"failed to read {file}"
  let replayable := last.constants.filter fun ci => !ci.isUnsafe && !ci.isPartial
  let pkg := packageOf cwd file
  for ci in last.constants do
    match (← get).defs.find? ci.name with
    | none => modify fun s => { s with defs := s.defs.insert ci.name (m, ci) }
    | some (m', ci') =>
      if ci'.type == ci.type && ci'.levelParams == ci.levelParams &&
          ci'.value? (allowOpaque := true) == ci.value? (allowOpaque := true) then
        modify fun s => { s with dupSame := s.dupSame + 1 }
      else
        let d := s!"{ci.name} in {m'} and {m}"
        modify fun s => { s with dupDiff := s.dupDiff.push d }
  let line := s!"{m}\t{pkg}\t{last.constants.size}\t{replayable.size}"
  modify fun s => { s with lines := s.lines.push line }
  if pkgs.contains pkg then
    for ci in replayable do
      if Syntax.decodeNameLit ("`" ++ ci.name.toString) == some ci.name then
        modify fun s => { s with names := s.names.push ci.name }
      else
        modify fun s => { s with omitted := s.omitted + 1 }

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let cwd ← IO.currentDir
  let (root, namesFile?, pkgs) := match args with
    | [] => (`SparseLaw, none, [])
    | [r] => (r.toName, none, [])
    | r :: f :: ps => (r.toName, some f, ps)
  let (_, s) ← (visit cwd pkgs root).run {}
  for l in s.lines do IO.println l
  IO.println s!"#distinct\t{s.defs.size}"
  IO.println s!"#duplicates\t{s.dupSame}\t{s.dupDiff.size}"
  for d in s.dupDiff do IO.println s!"#duplicate\t{d}"
  if let some f := namesFile? then
    IO.FS.writeFile f (String.intercalate "\n" (s.names.toList.map toString) ++ "\n")
    IO.println s!"#names\t{s.names.size}\t{s.omitted}"
