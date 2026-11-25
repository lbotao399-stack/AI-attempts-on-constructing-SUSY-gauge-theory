import OctoberKernelReplacement
import ReplacementControl
open Lean Elab Command OctoberRecovery ReplacementControl
run_cmd KernelReplacement.replay [(``first, ``originalFirst), (``second, ``originalSecond)]
run_cmd do
  let caught ← try
    KernelReplacement.replay [(``second, ``originalSecond)]
    pure false
  catch error =>
    let msg ← error.toMessageData.toString
    unless msg.contains "Nonlibrary axiom ReplacementControl.originalInput" do throw error
    logInfo "Control rejected the unreplaced project axiom"
    pure true
  unless caught do throwError "Unreplaced axiom was accepted"
run_cmd do
  let caught ← try
    KernelReplacement.replay [(``wrong, ``originalFirst)]
    pure false
  catch error =>
    let msg ← error.toMessageData.toString
    unless msg.contains "originalFirst" && msg.contains "type" do throw error
    logInfo "Control rejected a theorem of the wrong type"
    pure true
  unless caught do throwError "Ill-typed replacement was accepted"
