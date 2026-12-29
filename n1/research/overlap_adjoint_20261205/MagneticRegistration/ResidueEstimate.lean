import HistoryBands
import RegularBound

/-!
# Joint error for the magnetic zero-mode residue and the finite occupation projection
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m] {a M : ℝ}
variable {Λ : Type} {i j : FullIndex n} {A : Config n}

variable {σ : HistoryScale} {t : PrimaryHistory}

open XuGap.MagneticFock947
open Module Submodule
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n}

open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩

local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

open XuGap.NativePTransitions947 (Vec)
open XuGap.ActualFiniteSU2OverlapU01 (Op)
open scoped ContDiff
variable {s : Selection} {X Y : CellSpace} {F : Op n} {ζ : ℂ}

theorem residue_error (b : ‖ζ‖ < s.ε/96) (q : weakGraph s X (Y+ζ • X)) :
    ‖limitingProjection s Y + ζ • X‖ ≤ ‖ζ‖ * (s.ε/96-‖ζ‖)⁻¹ * ‖Y‖ := by
  have e : ‖X-limitingProjection s X‖ ≤ (s.ε/96-‖ζ‖)⁻¹*‖Y‖ :=
    (le_inv_mul_iff₀ (sub_pos.mpr b)).mpr ((pole_remainder q).trans (reduced_contract _ _))
  rw [eq_neg_of_add_eq_zero_left (pole_identity q),neg_add_eq_sub,← smul_sub,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left e (norm_nonneg ζ)

theorem finite_residue {c : ℝ} (h : ‖modeProjection F-limitingProjection s‖ ≤ c)
    (b : ‖ζ‖ < s.ε/96) (q : weakGraph s X (Y+ζ • X)) :
    ‖modeProjection F Y + ζ • X‖ ≤ (c + ‖ζ‖*(s.ε/96-‖ζ‖)⁻¹)*‖Y‖ := by
  have d := ContinuousLinearMap.le_of_opNorm_le _ h Y
  rw [ContinuousLinearMap.sub_apply] at d
  have t := norm_add_le (modeProjection F Y-limitingProjection s Y) (limitingProjection s Y+ζ • X)
  rw [←add_assoc,sub_add_cancel] at t
  rw [add_mul]
  exact t.trans (add_le_add d (residue_error b q))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.residue_error
#print axioms XuGap.MagneticGrid.finite_residue
