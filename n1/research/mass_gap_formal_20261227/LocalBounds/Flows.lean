import LocalBounds.Intervals

/-!
# The actual two translated factors of a rescaled output block

The time direction is pulled back by the same real coordinate map as
the Fourier mesh. The generators differ on the two factors, since only
the input column remains in the first closed energy window.
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
namespace XuGap
open Compose Spectral
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {ν : Measure X} {S : Model H ν} (B : Boosts S)
    {E : ℝ} {Ω : H}

def Compose.param (E : ℝ) (x : Momentum) := coordinates (E⁻¹ • x)

def Compose.clockDir : Momentum := coordinates.symm Spectral.time

def Compose.lhsBand (E : ℝ) (j : ℕ) (x : Momentum) : Op H :=
  pieceQ S E j * (B.tr (roof E j)).L (param E x)

def Compose.rhsBand (E : ℝ) (x : Momentum) : Op H :=
  (B.tr E).R (param E x) * S.P E

theorem Compose.lhs_cont (E : ℝ) (j : ℕ) : Continuous (lhsBand B E j) :=
  continuous_const.mul ((B.tr (roof E j)).diffL.continuous.comp
    (coordinates.continuous.comp (continuous_const.smul continuous_id)))

theorem Compose.rhs_cont (E : ℝ) : Continuous (rhsBand B E) :=
  ((B.tr E).diffR.continuous.comp
    (coordinates.continuous.comp (continuous_const.smul continuous_id))).mul continuous_const

private theorem contract_mul {U V : Op H} (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) :
    ‖U*V‖ ≤ 1 :=
  (norm_mul_le U V).trans ((mul_le_mul hu hv (norm_nonneg _) zero_le_one).trans (one_mul _).le)

theorem Compose.lhs_contract (E : ℝ) (j : ℕ) (x : Momentum) : ‖lhsBand B E j x‖ ≤ 1 :=
  contract_mul (slice_contract S E j) ((B.tr (roof E j)).normL _)

theorem Compose.rhs_contract (E : ℝ) (x : Momentum) : ‖rhsBand B E x‖ ≤ 1 :=
  contract_mul ((B.tr E).normR _) (S.P_contract E)

theorem Compose.rhs_ground (hE : 0 < E) (fixed : ∀ x, S.U x Ω = Ω) (x : Momentum) :
    rhsBand B E x Ω = Ω := by
  change (S.L E (-Spectral.split (param E x)) * S.P E) Ω = _
  rw [(S.L_cut le_rfl _).1,ContinuousLinearMap.mul_apply,S.fixes fixed E hE.le,← map_neg]
  exact fixed _

private theorem pullBack {A : Spacetime → Op H} {J : Op H} {x : Momentum}
    (h : HasLineDerivAt ℝ (fun t : Spacetime => A (E⁻¹ • t)) J
      (coordinates x) Spectral.time) :
    HasLineDerivAt ℝ (fun y => A (param E y)) J x clockDir := by
  unfold HasLineDerivAt at h ⊢
  simpa only [param,clockDir,map_add,map_smul,ContinuousLinearEquiv.apply_symm_apply] using h

theorem Compose.lhs_deriv (hE : 0 < E) (j : ℕ) (x : Momentum) :
    HasLineDerivAt ℝ (lhsBand B E j)
      (Complex.I • (slice_generator S E j * lhsBand B E j x)) x clockDir := by
  have hb := hE.trans_le (roof_low hE j)
  have h := pullBack (A := (B.tr (roof E j)).L) (E := E)
    (B.timeLaw _ hb _ (inv_pos.mpr hE) (coordinates x)).1
  unfold HasLineDerivAt at h ⊢
  simpa only [lhsBand, param,map_smul,mul_smul_comm,← mul_assoc,slice_left,smul_mul_assoc,
    smul_smul] using h.const_mul (pieceQ S E j)

theorem Compose.rhs_deriv (hE : 0 < E) (x : Momentum) :
    HasLineDerivAt ℝ (rhsBand B E)
      (-Complex.I • (rhsBand B E x * slice_generator S E 0)) x clockDir := by
  have h := pullBack (A := (B.tr E).R) (E := E)
    (B.timeLaw _ hE _ (inv_pos.mpr hE) (coordinates x)).2
  have e : S.P E * slice_generator S E 0 = (↑(E⁻¹) : ℂ) • (S.HP E * S.P E) := by
    simpa only [slice_zero,roof,Nat.cast_zero,add_zero,one_mul] using slice_right S E 0
  unfold HasLineDerivAt at h ⊢
  simpa only [rhsBand,param,map_smul,mul_assoc,e,mul_smul_comm,smul_mul_assoc,smul_smul,
    neg_mul] using h.mul_const (S.P E)

def Compose.orbitBand (D : ℝ → Op H) (E : ℝ) (j : ℕ) (x : Momentum) :=
  lhsBand B E j x * D6.scaled D E (1+j) * rhsBand B E x

theorem Compose.orbit_cont (D : ℝ → Op H) (E : ℝ) (j : ℕ) :
    Continuous (orbitBand B D E j) :=
  ((lhs_cont B E j).mul continuous_const).mul (rhs_cont B E)

theorem Compose.orbit_norm (D : ℝ → Op H) (E : ℝ) (j : ℕ) (x : Momentum) :
    ‖orbitBand B D E j x‖ ≤ ‖D6.scaled D E (1+j)‖ := by
  unfold orbitBand
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (rhs_contract B E x)).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (lhs_contract B E j x))

theorem Compose.orbit_deriv (D : ℝ → Op H) (hE : 0 < E) (j : ℕ) (x : Momentum) :
    HasLineDerivAt ℝ (orbitBand B D E j)
      (timeAction 1 (slice_generator S E j) (slice_generator S E 0) (orbitBand B D E j x)) x clockDir := by
  have l := lhs_deriv B hE j x
  have r := rhs_deriv B hE x
  unfold HasLineDerivAt at l r ⊢
  simpa only [orbitBand,timeAction,Complex.ofReal_one,mul_one,zero_smul,add_zero,
    smul_mul_assoc,mul_smul_comm,neg_smul,smul_sub,sub_eq_add_neg,mul_assoc,mul_neg,
    smul_add,smul_neg] using (l.mul_const (D6.scaled D E (1+j))).mul r

#print axioms XuGap.Compose.lhs_cont
#print axioms XuGap.Compose.rhs_cont
#print axioms XuGap.Compose.lhs_contract
#print axioms XuGap.Compose.rhs_contract
#print axioms XuGap.Compose.rhs_ground
#print axioms XuGap.Compose.lhs_deriv
#print axioms XuGap.Compose.rhs_deriv
#print axioms XuGap.Compose.orbit_cont
#print axioms XuGap.Compose.orbit_norm
#print axioms XuGap.Compose.orbit_deriv
end XuGap
