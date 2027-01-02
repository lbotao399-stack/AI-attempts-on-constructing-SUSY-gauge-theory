import FrozenLog.Uniform

/-! Read the pair through the original two by two adjugate. Both matrix maps are smooth globally, with bounds on the same compact set of arbitrary true group pairs. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {a b : Fin 3 → ℝ} {c t : ℝ}

open HeldChart (speed)
open WickJets (priced)
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℕ} {x : E} {A B D P Q : ℝ} {f : E → F} {g : E → G}

variable (p : Profile)
variable {V U : E → SU2} {D₀ : ℝ}

def pairGate (z : Mat2 × Mat2) := gate p (z.1 * HeldChart.adj z.2)

theorem pairGate_group (U V : SU2) :
    pairGate p (fundamental U,fundamental V) = gate p (fundamental (U*V⁻¹)) := by
  change gate p (fundamental U * (fundamental V).adjugate) = _
  rw [HeldChart.adjoint]
  rfl

theorem pairGate_smooth : ContDiff ℝ ∞ (pairGate p) :=
  (gate_smooth p).comp (contDiff_fst.mul
    ((HeldChart.adj.restrictScalars ℝ).contDiff.comp contDiff_snd))

def matrices (U V : E → SU2) (w : E) := (fundamental (U w),fundamental (V w))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem pair_law (U V : E → SU2) (c t : ℝ) (w : E) :
    relative p c t (U w) (V w) =
      (pairGate p ∘ matrices U V) w • radial p c t ((HeldChart.read ∘ matrices U V) w) := by
  rw [relative,frozen,Function.comp_apply,Function.comp_apply,matrices,
    pairGate_group,HeldChart.read_actual]

theorem gate_control (K : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ U V : SU2, ∀ i ≤ K,
      ‖iteratedFDeriv ℝ i (pairGate p) (fundamental U,fundamental V)‖ ≤ C :=
  HeldChart.fixed_pair (pairGate_smooth p) K

def gateCost (K : ℕ) := (K.factorial:ℝ) * (gate_control p K).choose

theorem gateCost_nn (K : ℕ) : 0 ≤ gateCost p K :=
  mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (gate_control p K).choose_spec.1)

theorem gate_price (lt : t ≤ 1) (hd : 0 ≤ D) (v : speed K x t D (matrices U V)) :
    priced K x D (gateCost p K) (pairGate p ∘ matrices U V) :=
  compose v lt hd (pairGate_smooth p)
    (zero_le_one.trans (gate_control p K).choose_spec.1)
    ((gate_control p K).choose_spec.2 (U x) (V x))

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.pairGate
#print axioms XuGap.FrozenLog.pairGate_group
#print axioms XuGap.FrozenLog.pairGate_smooth
#print axioms XuGap.FrozenLog.matrices
#print axioms XuGap.FrozenLog.pair_law
#print axioms XuGap.FrozenLog.gate_control
#print axioms XuGap.FrozenLog.gateCost
#print axioms XuGap.FrozenLog.gateCost_nn
#print axioms XuGap.FrozenLog.gate_price
