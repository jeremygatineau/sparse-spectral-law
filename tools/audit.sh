#!/usr/bin/env bash
# Audit the axioms of every theorem of the library (`make audit`), private lemmas included.
#
# The Lean code is passed on standard input and not kept as a .lean file: a file with a module header
# sees only the public part of the library, so it could not follow the proofs. It does not certify that
# a theorem has the intended hypotheses.
set -euo pipefail
cd "$(dirname "$0")/.."
${LEAN_RUN:-lake env lean} --stdin <<'EOF'
import SparseLaw
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  for lib in [`SparseLaw] do
    -- By module and not by name, so that no namespace is missed.
    let mut roots := #[]
    for (n, info) in env.constants do
      if let some i := env.getModuleIdxFor? n then
        if lib.isPrefixOf env.header.moduleNames[i.toNat]! && info.isTheorem then
          roots := roots.push n
    if roots.isEmpty then throwError "no theorems found in {lib}"
    let mut axioms : Array Name := #[]
    for r in roots do
      for a in ← collectAxioms r do
        unless axioms.contains a do axioms := axioms.push a
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unapproved axiom in theorem dependencies: {a}"
    logInfo m!"{lib}: checked dependencies of {roots.size} theorem declarations: {axioms}"
EOF
