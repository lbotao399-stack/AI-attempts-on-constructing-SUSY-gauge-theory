import XuGap.ActualCanonicalSeparatedFamily
import XuGap.ActualTranslateSeminorm
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H J:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} {m:ℕ} {C:ℝ} {b:ContDiffBump (0:ℝ)}
 {T:SeparatedFields J S.resolution.pieces m C b} {l:List J}
 (W:ActualCanonicalSeparatedFamily S T l)
def actualCanonicalTerm (j k:ℕ) (u v:S.resolution.smooth):ℂ:=
  ⟪S.resolution.pieces.piece j u,W.U (max j k) (S.resolution.pieces.piece k v)⟫_ℂ
omit [CompleteSpace H] in
theorem actualCanonicalTerm_bound (j k:ℕ) (u v:S.resolution.smooth):
    ‖actualCanonicalTerm W j k u v‖≤
      (2^W.degree*W.const*S.resolution.pieces.p (W.degree+2) u*S.resolution.pieces.p (W.degree+2) v)*
        (1/(1+(j:ℝ))^2)*(1/(1+(k:ℝ))^2):=by
  let p:=W.degree
  let E:=S.resolution.pieces
  have hj:‖E.piece j u‖≤E.p (p+2) u/(1+(j:ℝ))^(p+2):=by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact E.dom (p+2) j u
  have hk:‖E.piece k v‖≤E.p (p+2) v/(1+(k:ℝ))^(p+2):=by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact E.dom (p+2) k v
  have hM:2+((max j k:ℕ):ℝ)≤2*(1+(j:ℝ))*(1+(k:ℝ)):=by
    push_cast
    rcases le_total j k with h|h
    · rw [max_eq_right (by exact_mod_cast h)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) k)]
    · rw [max_eq_left (by exact_mod_cast h)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) k)]
  unfold actualCanonicalTerm
  calc
    _≤‖E.piece j u‖*(‖W.U (max j k)‖*‖E.piece k v‖):=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((W.U _).le_opNorm _) (norm_nonneg _))
    _≤(E.p (p+2) u/(1+(j:ℝ))^(p+2))*
        ((W.const*(2*(1+(j:ℝ))*(1+(k:ℝ)))^p)*(E.p (p+2) v/(1+(k:ℝ))^(p+2))):=by
      apply mul_le_mul hj ?_ (by positivity) (by positivity)
      exact mul_le_mul ((W.bound _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM _) W.nonneg))
        hk (norm_nonneg _) (mul_nonneg W.nonneg (by positivity))
    _=_:=by
      unfold p E
      rw [mul_pow,mul_pow,pow_add _ _ 2,pow_add _ _ 2]
      field_simp
      ring
#print axioms XuGap.actualCanonicalTerm_bound
end XuGap
