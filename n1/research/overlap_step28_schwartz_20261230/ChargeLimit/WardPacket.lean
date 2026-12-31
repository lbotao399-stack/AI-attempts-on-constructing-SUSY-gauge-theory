import ChargeLimit.WardBreaking
import ChargeLimit.OrderedProbe

/-! Derivatives of the joint compact packet, along one coordinate.
Use the *same* analytic disk for all differentiated terms. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}

def jointTest (u : Input k) : 𝓢(Points k,ℂ) :=
  (packet_compact u.compact).toSchwartzMap (packet_smooth u.tests)

def differentiated (u : Input k) (j : Fin k) (μ : Fin 4) :=
  diff (axis j μ) (jointTest u)

theorem diff_box (u : Input k) (j : Fin k) (μ : Fin 4) :
    Box (differentiated u j μ) u.radius := by
  refine ⟨u.size.nonneg,fun x hx => u.size.contains x ?_⟩
  exact SchwartzMap.tsupport_lineDerivOp_subset (axis j μ) (jointTest u) hx

theorem diff_compact (u : Input k) (j : Fin k) (μ : Fin 4) :
    HasCompactSupport (⇑(differentiated u j μ)) :=
  IsCompact.of_isClosed_subset (packet_compact u.compact) (isClosed_tsupport _)
    (SchwartzMap.tsupport_lineDerivOp_subset (axis j μ) (jointTest u))

def jacAxis (r : ℝ) (μ : Fin 4) : ℝ := if μ = 3 then -r⁻¹ else 1

lemma undo_axis (r : ℝ) (j : Fin k) (μ : Fin 4) :
    undoLinear k r (axis j μ) = jacAxis r μ • axis j μ := by
  change stretch k r⁻¹ _ = _
  ext i ν
  by_cases hi : i = j
  · subst i
    by_cases hμ : μ = 3
    · subst μ
      by_cases hν : ν = 3 <;> simp [stretch,axis,jacAxis,EuclideanSpace.single,hν]
    by_cases hν : ν = 3
    · subst ν
      simp [stretch,axis,jacAxis,EuclideanSpace.single,hμ]
    simp [stretch,axis,jacAxis,EuclideanSpace.single,hμ,hν]
  simp [stretch,axis,hi]

lemma diff_path (g : 𝓢(Points k,ℂ)) (x v : Points k) :
    HasDerivAt (fun t : ℝ => g (x + t • v)) (diff v g x) 0 := by
  simpa only [shifted,smul_neg,sub_neg_eq_add,shift_zero] using shift_derivative g x v 0

end ChargeLimit.LatticeWard
