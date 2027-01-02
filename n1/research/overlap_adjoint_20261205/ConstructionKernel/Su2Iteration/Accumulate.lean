import Su2Iteration.Products
import Su2Iteration.Compose

/-! Full normalized composition, before any gauge integral. Zero steps act as the identity. Positive depths use the original ordered plus convention at the accumulated precision. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra

theorem pull_identity (p : Bra (Slot n)) : pull (1 : Op n) 0 p = p := by
  have h : (LinearMap.id : Bra (Slot n) →ₗ[ℂ] Bra (Slot n)) = pull (1 : Op n) 0 := by
    apply pull_unique _ _ _ rfl
    intro u q
    rw [zero_smul,add_zero,Matrix.vecMul_one]
    rfl
  exact DFunLike.congr_fun h.symm p

variable (r : FixedRegulator)

def chain : (j : ℕ) → Config (period r j) → Bra r.slots →ₗ[ℂ] Bra (Slot (period r j))
  | 0, _ => LinearMap.id
  | j+1, U => (pull (mean (n:=period r j) U) (1/3)).comp (chain j (path (n:=period r j) U))

theorem chain_pull (j : ℕ) (U : Config (period r j)) (p : Bra r.slots) :
    chain r j U p = pull (dilation r j U) (covariance j) p := by
  induction j with
  | zero =>
    rw [chain,dilation,show covariance 0 = 0 by norm_num [covariance],Complex.ofReal_zero,pull_identity]
    rfl
  | succ j ih =>
    rw [chain,LinearMap.comp_apply,ih,compose_pull _ _ (dilation_charge _ _ _),
      dilation,(covariance_step j).2]
    push_cast
    rfl

theorem chain_translation (j : ℕ) (U : Config (period r j))
    (p : Bra r.slots) (q : Bra (Slot (period r j))) :
    integrateNoise r.geometry.n (period r j) (covariance j)
      (ExteriorAlgebra.map (jointRow (dilation r j U).vecMulLinear) p *
        ExteriorAlgebra.map (includeFine r.geometry.n (period r j)) q) =
      chain r j U p * q := by
  rw [translation,chain_pull]

theorem chain_normalization (j : ℕ) :
    (covariance (j+1):ℂ)^(6*r.geometry.n^4) *
      gaussian r.geometry.n (covariance (j+1))⁻¹ 1 = 1 := by
  have h := gaussian_unit r.geometry.even (inv_pos.mpr (covariance_pos j))
  rw [Complex.ofReal_inv,inv_inv] at h
  exact h

theorem chain_centered (j : ℕ) (p : Bra r.slots) (q : Bra (Slot l)) :
    integrateNoise r.geometry.n l (covariance (j+1))
      (ExteriorAlgebra.map (jointRow 0) p * ExteriorAlgebra.map (includeFine r.geometry.n l) q) =
      ((covariance (j+1):ℂ)^(6*r.geometry.n^4) *
        gaussian r.geometry.n (covariance (j+1))⁻¹ p) • q := by
  have h := noise_berezin r.geometry.even (inv_pos.mpr (covariance_pos j)) p q
  rw [Complex.ofReal_inv,inv_inv] at h
  exact h

theorem chain_observable (j : ℕ) {P : r.gaugeConfig → Bra r.slots}
    (hp : Observable r.geometry.n r.slots P) :
    Observable (period r j) (Slot (period r j)) (fun U => chain r j U (P (coarsen r j U))) := by
  simp only [chain_pull]
  exact observable_pull _ (dilation_continuous r j) _ (hp.precomp (coarsen_continuous r j).measurable)

end XuGap.Su2Construction.Block
end
