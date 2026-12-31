import LeanChecker

/-! The CLI recursively expands module prefixes. Replay the import-only root
once with the very same per-module function after the leaf batches. -/
open Lean
#eval do
  replayFromImports `FrontierB
  IO.println "replaying FrontierB"
