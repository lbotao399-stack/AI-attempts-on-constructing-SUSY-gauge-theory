import XuGap.SharpLowCap
import XuGap.SharpLowDeficit
import XuGap.SharpLowRandom

/-!
# Row on the normalized output and the sharp bound on all histories
-/

noncomputable section
open LinearMap XuGap.Sprint07
namespace XuGap.SharpLow

variable {E Y Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (B : E →ₗ[ℂ] Y) (F : E →ₗ[ℂ] E) (f : E →ₗ[ℂ] Z)

def fromOutput : Y →ₗ[ℂ] E :=
  (recover hc hc' (retainedSpace B) F).comp (adjoint (normalized B))

def outputRow : Y →ₗ[ℂ] Z := f.comp (fromOutput hc hc' B F)

theorem pullback (x : E) : outputRow hc hc' B F f (normalized B x) =
    f (recover hc hc' (retainedSpace B) F x) :=
  congrArg f (same_input hc hc' F (retained_orthogonal B) x)

theorem retained_row (g : Y →ₗ[ℂ] Z) (x : E) :
    outputRow hc hc' B F (g.comp B) (normalized B x) = g (B x) := by
  rw [pullback,comp_apply]
  have h := congrArg B (preserve hc hc' F (retained_orthogonal B) x)
  rw [retainedSpace,original_fix,original_fix] at h
  exact congrArg g h

theorem output_bound (y : Y) :
    (1-c^2) * ‖fromOutput hc hc' B F y‖^2 ≤ ‖y‖^2 :=
  (norm_full hc hc' F (retained_orthogonal B) _).trans ((normalized_polar B).dual.bound y)

theorem row_bound (y : Y) :
    (1-c^2) * ‖outputRow hc hc' B F f y‖^2 ≤ ‖f.toContinuousLinearMap‖^2 * ‖y‖^2 := by
  let z := fromOutput hc hc' B F y
  have h : ‖f z‖ ≤ ‖f.toContinuousLinearMap‖ * ‖z‖ := f.toContinuousLinearMap.le_opNorm z
  have h0 : 0 ≤ 1 - c^2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) h0
  rw [mul_pow,mul_left_comm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (output_bound hc hc' B F y) (sq_nonneg _))

variable {Ω : Type*} [MeasurableSpace Ω] {M : Ω → E →ₗ[ℂ] Y}
    {G : Ω → E →ₗ[ℂ] E} {g : Ω → E →ₗ[ℂ] Z}

theorem output_measurable (hm : Borel M) (hG : Borel G) (hg : Borel g) :
    Borel (fun ω => outputRow hc hc' (M ω) (G ω) (g ω)) :=
  hg.comp ((hm.initial.recover hc hc' hG).comp hm.normal.adj)

#print axioms XuGap.SharpLow.fromOutput
#print axioms XuGap.SharpLow.outputRow
#print axioms XuGap.SharpLow.pullback
#print axioms XuGap.SharpLow.retained_row
#print axioms XuGap.SharpLow.output_bound
#print axioms XuGap.SharpLow.row_bound
#print axioms XuGap.SharpLow.output_measurable

end XuGap.SharpLow
