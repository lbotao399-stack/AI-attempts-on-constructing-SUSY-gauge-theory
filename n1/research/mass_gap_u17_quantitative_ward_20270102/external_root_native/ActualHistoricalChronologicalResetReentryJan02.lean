import ActualHistoricalChronologicalThresholdJan02
import ActualHistoricalGroupedWeightedRootJan02

/-! Original reset (positive logarithm) §1, §4 (blob
24c9d1a2838b102f244d857bf10b0a29ab61f043) gives the
actual measured outgoing E/K norms <=w(x)/1000 and says
that the next step has fine radius/threshold b(x),tau(x).
Variable L need not share a fixed shift ell: compare the
actual adjacent weights. Native source receiver, not proof
of the original physical integrated reset bound. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section

def actualHistoricalLevelCoverJan02(x:ℝ)(L:ℕ→ℕ)(s:ℕ):ℕ:=
  Nat.ceil ((Real.log (actualHistoricalReferenceXJan02 x L s))^2)

def actualHistoricalFineCoverJan02(x:ℝ)(L:ℕ→ℕ)(s:ℕ):ℕ:=
  actualHistoricalLevelCoverJan02 x L (s+1)

def actualHistoricalOutputCoverJan02(x:ℝ)(L:ℕ→ℕ)(s:ℕ):ℕ:=
  actualHistoricalLevelCoverJan02 x L s

theorem actualHistoricalCoverAdjacentJan02(x:ℝ)(L:ℕ→ℕ)(s:ℕ):
    actualHistoricalOutputCoverJan02 x L (s+1)=actualHistoricalFineCoverJan02 x L s:=rfl

/-- w(x_s)=g_(s+1)*tau(x_s) in Components §1. Previous
finer step has outgoing weight w(x_(s+1)), while current
step takes input accepted norm <=16*w(x_s). Both use the
actual chronological reference, not the actual trial beta. -/
def actualHistoricalOutputWeightJan02(x:ℝ)(L:ℕ→ℕ)(s:ℕ):ℝ:=
  (Real.sqrt (actualHistoricalReferenceXJan02 x L (s+1)))⁻¹*
    actualHistoricalLevelThresholdJan02 x L s

theorem actualHistoricalReferenceXMonotoneStepJan02(x:ℝ)(L:ℕ→ℕ)
    (hL:∀s,1≤L (s+1))(s:ℕ):
    actualHistoricalReferenceXJan02 x L s≤actualHistoricalReferenceXJan02 x L (s+1):=by
  rw [actualHistoricalReferenceXSuccJan02 x L (fun j=>lt_of_lt_of_le Nat.zero_lt_one (hL j)) s]
  have hlog:0≤Real.log (L (s+1):ℝ):=Real.log_nonneg (by exact_mod_cast hL s)
  have hcoef:0≤(11:ℝ)/(3*Real.pi^2):=by positivity
  linarith [mul_nonneg hcoef hlog]

theorem actualHistoricalTauPosJan02(y:ℝ)(hy:0<y):
    0<actualHistoricalReferenceTauJan02 y:=by
  unfold actualHistoricalReferenceTauJan02
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.2 hy)) (Real.exp_pos _)

/-- No need to reuse the old constant-shift derivative of w
across changing L. The actual delayed neighboring tau ratio
is enough, along with the positive increasing reference x. -/
theorem actualHistoricalOutputWeightAdjacentLeJan02(x:ℝ)(L:ℕ→ℕ)(s:ℕ)
    (hL:∀j,1≤L (j+1))(hx:0<actualHistoricalReferenceXJan02 x L s)
    (C:ℝ)(hC:0≤C)
    (hτ:actualHistoricalLevelThresholdJan02 x L (s+1)≤
      C*actualHistoricalLevelThresholdJan02 x L s):
    actualHistoricalOutputWeightJan02 x L (s+1)≤
      C*actualHistoricalOutputWeightJan02 x L s:=by
  have hX1:=actualHistoricalReferenceXMonotoneStepJan02 x L hL s
  have hX2:=actualHistoricalReferenceXMonotoneStepJan02 x L hL (s+1)
  have hpos1:=hx.trans_le hX1
  have hpos2:=hpos1.trans_le hX2
  have hg:(Real.sqrt (actualHistoricalReferenceXJan02 x L (s+1+1)))⁻¹≤
      (Real.sqrt (actualHistoricalReferenceXJan02 x L (s+1)))⁻¹:=by
    exact (inv_le_inv₀ (Real.sqrt_pos.2 hpos2) (Real.sqrt_pos.2 hpos1)).2
      (Real.sqrt_le_sqrt hX2)
  have ht:0≤actualHistoricalLevelThresholdJan02 x L s:=
    (actualHistoricalTauPosJan02 _ hx).le
  unfold actualHistoricalOutputWeightJan02
  calc
    _≤(Real.sqrt (actualHistoricalReferenceXJan02 x L (s+1+1)))⁻¹*
        (C*actualHistoricalLevelThresholdJan02 x L s):=
      mul_le_mul_of_nonneg_left hτ (by positivity)
    _≤(Real.sqrt (actualHistoricalReferenceXJan02 x L (s+1)))⁻¹*
        (C*actualHistoricalLevelThresholdJan02 x L s):=
      mul_le_mul_of_nonneg_right hg (mul_nonneg hC ht)
    _=C*((Real.sqrt (actualHistoricalReferenceXJan02 x L (s+1)))⁻¹*
          actualHistoricalLevelThresholdJan02 x L s):=by ring

/-- Literal old reset bound is strong enough for the next
ordinary step using the original delayed adjacent tau ratio
<=2. The caller must supply the actual old coefficient norm,
with its true E derivatives through6 and K value domains.
The next actual complex beta band is a separate trajectory
condition, never inferred from this implication. -/
theorem actualHistoricalMeasuredResetReentryJan02(x:ℝ)(L:ℕ→ℕ)(s:ℕ)
    (hL:∀j,1≤L (j+1))(hx:0<actualHistoricalReferenceXJan02 x L s)
    (hτ:actualHistoricalLevelThresholdJan02 x L (s+1)≤
      2*actualHistoricalLevelThresholdJan02 x L s)
    (E K:ℝ)
    (hE:E≤actualHistoricalOutputWeightJan02 x L (s+1)/1000)
    (hK:K≤actualHistoricalOutputWeightJan02 x L (s+1)/1000):
    E≤16*actualHistoricalOutputWeightJan02 x L s∧
      K≤16*actualHistoricalOutputWeightJan02 x L s:=by
  have hw:=actualHistoricalOutputWeightAdjacentLeJan02 x L s hL hx 2 (by norm_num) hτ
  have hpos1:=hx.trans_le (actualHistoricalReferenceXMonotoneStepJan02 x L hL s)
  have hw0:0≤actualHistoricalOutputWeightJan02 x L s:=by
    unfold actualHistoricalOutputWeightJan02
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (actualHistoricalTauPosJan02 _ hx).le
  constructor <;> linarith

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalCoverAdjacentJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalMeasuredResetReentryJan02
