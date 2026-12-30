import OriginalActualNativeSignedPathStokes948
import OriginalActualNativeAdjointPathLipschitz851
import Mathlib.Tactic

/-! Actual finite signed route exponential jet. Positive and negative
stored-link occurrences are differentiated in their literal order;
negative link reads predecessor and powers −X on the right. The true
unitary native base yields polynomial length^k, not exponential
loss per unstruck path link. -/
namespace XuGap.ActualNativePathJetPrice851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]

def stepJet (U:Config n)(X:Link n→Mat2)(x:Site n)(s:Step)(k:ℕ):Mat2:=
  match s with
  | .inl j => X (x,j)^k*fundamental (U (x,j))
  | .inr j => fundamental ((U (retreat x j,j))⁻¹)*(-X (retreat x j,j))^k

def pathJet (U:Config n)(X:Link n→Mat2)(x:Site n)(p:List Step)(k:ℕ):Mat2:=
  match p with
  | []=>if k=0 then 1 else 0
  | s::q=>∑j∈Finset.range (k+1),(Nat.choose k j:ℂ) • (stepJet U X x s j*pathJet U X (stepEnd x s) q (k-j))

theorem actualStepJetPrice (U:Config n)(X:Link n→Mat2)(x:Site n)(s:Step)(k:ℕ)(B:ℝ)(_hB:0≤B)
    (hX:∀l,‖X l‖≤B):‖stepJet U X x s k‖≤B^k:=by
  cases s with
  | inl j=>
    unfold stepJet
    refine (norm_mul_le _ _).trans ?_
    rw [fund_norm_one,mul_one]
    exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hX _) _)
  | inr j=>
    unfold stepJet
    refine (norm_mul_le _ _).trans ?_
    rw [fund_norm_one,one_mul]
    exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (by simpa using hX (retreat x j,j)) _)

theorem actualPathJetPrice (U:Config n)(X:Link n→Mat2)(x:Site n)(p:List Step)(k:ℕ)(B:ℝ)(hB:0≤B)
    (hX:∀l,‖X l‖≤B):‖pathJet U X x p k‖≤((p.length:ℝ)*B)^k:=by
  induction p generalizing x k with
  | nil=>
    by_cases hk:k=0
    · subst k; simp [pathJet]
    · simp [pathJet,hk,zero_pow hk]
  | cons s p ih=>
    simp only [pathJet,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      _≤∑j∈Finset.range (k+1),‖(Nat.choose k j:ℂ) • (stepJet U X x s j*pathJet U X (stepEnd x s) p (k-j))‖:=norm_sum_le _ _
      _≤∑j∈Finset.range (k+1),(Nat.choose k j:ℝ)*(B^j*(((p.length:ℝ)*B)^(k-j))):=by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul,Complex.norm_natCast]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (norm_mul_le _ _).trans (mul_le_mul (actualStepJetPrice U X x s j B hB hX)
          (ih (stepEnd x s) (k-j)) (norm_nonneg _) (by positivity))
      _=(B+(p.length:ℝ)*B)^k:=by
        rw [add_pow]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _=(((p.length:ℝ)+1)*B)^k:=by congr 1; ring

end
end XuGap.ActualNativePathJetPrice851
#print axioms XuGap.ActualNativePathJetPrice851.actualStepJetPrice
#print axioms XuGap.ActualNativePathJetPrice851.actualPathJetPrice
