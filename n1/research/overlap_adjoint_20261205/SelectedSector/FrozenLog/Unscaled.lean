import FrozenLog.Moving

/-! For every order j including zero, the unscaled physical cost is a fixed constant times t divided by t to the power j. No directional rescaling is made in this conclusion. -/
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

theorem physical (hc : 0 < c) (ht : 0 < t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (v : speed K x 1 D (fun w => fundamental (U w)))
    (w : speed K x 1 D (fun w => fundamental (V w))) (j : ℕ) (hj : j ≤ K) :
    ‖iteratedFDeriv ℝ j (fun y => relative p c t (U y) (V y)) x‖ ≤
      ((slope K*D)^j * cost p K hc) * (t / t^j) := by
  have z := moving p hc ht lt (div_nonneg hd ht.le)
    (physical_speed ht lt hd v) (physical_speed ht lt hd w)
  refine (z.2 j hj).trans_eq ?_
  rw [← mul_div_assoc,div_pow]
  ring

theorem physical_power (hc : 0 < c) (ht : 0 < t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (v : speed K x 1 D (fun w => fundamental (U w)))
    (w : speed K x 1 D (fun w => fundamental (V w))) (j : ℕ) (hj : j ≤ K) :
    ‖iteratedFDeriv ℝ j (fun y => relative p c t (U y) (V y)) x‖ ≤
      ((slope K*D)^j * cost p K hc) * t ^ (1 - (j:ℤ)) := by
  rw [zpow_sub₀ ht.ne',zpow_one,zpow_natCast]
  exact physical p hc ht lt hd v w j hj

theorem component {L : ℝ} {f : E → Fin 3 → ℝ}
    (v : priced K x D L f) (j : Fin 3) : priced K x D L (fun w => f w j) := by
  let π : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have b : ‖π‖ ≤ 1 := π.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]
    exact norm_le_pi_norm z j
  exact HeldChart.contract v π b

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.physical
#print axioms XuGap.FrozenLog.physical_power
#print axioms XuGap.FrozenLog.component
