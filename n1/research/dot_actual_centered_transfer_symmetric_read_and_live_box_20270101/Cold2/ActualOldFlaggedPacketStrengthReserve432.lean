import OriginalActualOwnerAllFlaggedMagnitude851
import Mathlib.Analysis.Complex.Exponential

/-! Fixed ordered marked coarse strength slots in the actual positive
owner packet. Repeated marks remain distinct slots. Use one half of
the genuine magnitude reserve; do not introduce a second owner. -/
namespace XuGap.ActualOwnerAllFlaggedMagnitude851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
  {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

theorem actualFlaggedMagnitude_nonneg432 (Ac:Finset C):
    0≤flaggedMagnitude X Ac:=by
  classical
  unfold flaggedMagnitude
  exact Finset.sum_nonneg (fun _ _=>Real.sqrt_nonneg _)

theorem actualFlaggedMagnitude_member432 (Ac:Finset C)(q:C)
    (hq:q∈flaggedOutputSet X Ac):
    chord (X.coarseGroup q)≤flaggedMagnitude X Ac:=by
  classical
  unfold flaggedMagnitude
  exact Finset.single_le_sum (fun _ _=>Real.sqrt_nonneg _) hq

theorem actualFlaggedPacketStrengthHalfReserve432 (Ac:Finset C)(k:ℕ)
    (mark:Fin k→C)(hmark:∀i,mark i∈flaggedOutputSet X Ac)
    (λ:ℝ)(hλ:0<λ):
    (∏ i:Fin k,chord (X.coarseGroup (mark i)))*
      Real.exp (-(λ*flaggedMagnitude X Ac)/2) ≤
      (k.factorial:ℝ)*(2/λ)^k:=by
  classical
  let M:=flaggedMagnitude X Ac
  have hM:0≤M:=actualFlaggedMagnitude_nonneg432 X Ac
  have hP:(∏ i:Fin k,chord (X.coarseGroup (mark i)))≤M^k:=by
    calc
      _≤∏ _i:Fin k,M:=Finset.prod_le_prod (fun _ _=>Real.sqrt_nonneg _)
        (fun i _=>actualFlaggedMagnitude_member432 X Ac (mark i) (hmark i))
      _=_:=by simp
  have ha:0≤λ*M/2:=by positivity
  have hFact:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have hSeries:=Real.pow_div_factorial_le_exp ha k
  have hSeries' : (λ*M/2)^k≤(k.factorial:ℝ)*Real.exp (λ*M/2):=by
    simpa [mul_comm] using (div_le_iff₀ hFact).1 hSeries
  have hScale: M=(2/λ)*(λ*M/2):=by field_simp [hλ.ne']; ring
  calc
    _≤M^k*Real.exp (-(λ*M)/2):=mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le
    _=(2/λ)^k*((λ*M/2)^k*Real.exp (-(λ*M)/2)):=by
      have hmPow : M^k=(2/λ)^k*(λ*M/2)^k:=by
        calc
          _=((2/λ)*(λ*M/2))^k:=congrArg (fun x:ℝ=>x^k) hScale
          _=_:=mul_pow _ _ _
      rw [hmPow]
      ring
    _≤(2/λ)^k*((k.factorial:ℝ)*Real.exp (λ*M/2)*Real.exp (-(λ*M)/2)):=by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hSeries' (Real.exp_pos _).le) (by positivity)
    _=_:=by
      rw [mul_assoc (k.factorial:ℝ), ←Real.exp_add]
      have hz:λ*M/2+ -(λ*M)/2=0:=by ring
      rw [hz,Real.exp_zero]
      ring

end
end XuGap.ActualOwnerAllFlaggedMagnitude851
