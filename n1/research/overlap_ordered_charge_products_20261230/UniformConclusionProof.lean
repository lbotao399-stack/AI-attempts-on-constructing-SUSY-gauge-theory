import FromSpan
import ChiralLimits
import ExactVacuum

/-!
# Uniform graph rate under the single-field assumptions alone

In particular the proof of this statement uses no assumption of a spectral
gap, and does not use the full theory predicate.
-/
noncomputable section
open GoT
namespace LocalCharge

theorem exchange_on_core : UniformConclusion := by
  intro T p R g h κ inst w S F nd ne q hf v hv k
  exact core_bound (F := F) (from_single h) nd ne q
    (fun j hj hS => in_span (hf j hj hS)) hv k

#print axioms LocalCharge.exchange_on_core
end LocalCharge
