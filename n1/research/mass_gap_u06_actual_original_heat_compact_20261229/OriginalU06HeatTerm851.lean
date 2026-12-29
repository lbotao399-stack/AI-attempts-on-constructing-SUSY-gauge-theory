import XuGap.OriginalU06HeatFamily851
import XuGap.ActualTranslateSeminorm
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)
def originalU06CutConstant851:ℝ:=Real.exp 2*M.C
theorem originalU06CutConstant_nonneg851:0≤originalU06CutConstant851 M:=by
  unfold originalU06CutConstant851
  exact mul_nonneg (Real.exp_nonneg _) M.nonneg
def originalU06HeatTerm851 (j k:ℕ) (u v:S.resolution.smooth):ℂ:=
  ⟪S.resolution.pieces.piece j u,originalU06SharpCut851 S M (max j k) (S.resolution.pieces.piece k v)⟫_ℂ
theorem originalU06HeatTerm851_bound (j k:ℕ) (u v:S.resolution.smooth):
    ‖originalU06HeatTerm851 M j k u v‖≤
      (2^M.degree*(originalU06CutConstant851 M)*S.resolution.pieces.p (M.degree+2) u*S.resolution.pieces.p (M.degree+2) v)*
        (1/(1+(j:ℝ))^2)*(1/(1+(k:ℝ))^2):=by
  let p:=M.degree
  let E:=S.resolution.pieces
  have hj:‖E.piece j u‖≤E.p (p+2) u/(1+(j:ℝ))^(p+2):=by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact E.dom (p+2) j u
  have hk:‖E.piece k v‖≤E.p (p+2) v/(1+(k:ℝ))^(p+2):=by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact E.dom (p+2) k v
  have hM:1+((max j k:ℕ):ℝ)≤2*(1+(j:ℝ))*(1+(k:ℝ)):=by
    push_cast
    rcases le_total j k with h|h
    · rw [max_eq_right (by exact_mod_cast h)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) k)]
    · rw [max_eq_left (by exact_mod_cast h)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) k)]
  unfold originalU06HeatTerm851
  calc
    _≤‖E.piece j u‖*(‖originalU06SharpCut851 S M (max j k)‖*‖E.piece k v‖):=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((originalU06SharpCut851 S M _).le_opNorm _) (norm_nonneg _))
    _≤(E.p (p+2) u/(1+(j:ℝ))^(p+2))*
        (((originalU06CutConstant851 M)*(2*(1+(j:ℝ))*(1+(k:ℝ)))^p)*(E.p (p+2) v/(1+(k:ℝ))^(p+2))):=by
      apply mul_le_mul hj ?_ (by positivity) (by positivity)
      exact mul_le_mul ((originalU06SharpCut_bound851 S M _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM _) (originalU06CutConstant_nonneg851 M)))
        hk (norm_nonneg _) (mul_nonneg (originalU06CutConstant_nonneg851 M) (by positivity))
    _=_:=by
      unfold p E
      rw [mul_pow,mul_pow,pow_add _ _ 2,pow_add _ _ 2]
      field_simp
      ring
#print axioms XuGap.NativeSchwartz.originalU06HeatTerm851_bound
end XuGap.NativeSchwartz
