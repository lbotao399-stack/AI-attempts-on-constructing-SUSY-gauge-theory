import OriginalActualPhysicalWindowExponentialJet432
import OriginalActualMixedPhysicalRowsFixedOrder432
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualPhysicalWindowExponentialBind432
open ActualPhysicalWindowResidual851 ActualPrincipalPathPower851
 ActualNativeInverseShell851 ActualNativeFaceSelectorBall851
 OriginalActualPhysicalWindowJet432 OriginalActualPhysicalWindowExponentialJet432
variable {G:Type} [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem actual_poly_exp (x a:ℝ) (k:ℕ) (hx:0≤x) (ha:0<a):
    (1+x)^k≤((k.factorial:ℝ)/a^k*Real.exp a)*Real.exp (a*x):=by
  have hf:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have hpow:=Real.pow_div_factorial_le_exp (a*(1+x)) (by positivity) k
  have hp: a^k*(1+x)^k≤(k.factorial:ℝ)*Real.exp (a*(1+x)):=by
    rw [←mul_pow]
    exact ((div_le_iff₀ hf).mp hpow).trans_eq (by ring)
  have hp':(1+x)^k≤(k.factorial:ℝ)*Real.exp (a*(1+x))/a^k:=
    (le_div_iff₀ (pow_pos ha _)).mpr (by simpa [mul_comm] using hp)
  apply hp'.trans_eq
  rw [show a*(1+x)=a+a*x by ring,Real.exp_add]
  ring

omit [Fintype G] [DecidableEq G] in
theorem actual_tau_exp (d:G→G→ℝ) (o:G) (a:ℝ) (P:ℕ)
    (ha:0<a)(hd:∀x y,0≤d x y)
    (htri:∀x y,d o y≤d o x+d x y)(x y:G):
    (1+d o y)^P≤(1+d o x)^P*((P.factorial:ℝ)/a^P*Real.exp a)*Real.exp (a*d x y):=by
  calc
    _≤(1+d o x)^P*(1+d x y)^P:=by
      rw [←mul_pow]
      apply pow_le_pow_left₀ (by linarith [hd o y])
      nlinarith [htri x y,mul_nonneg (hd o x) (hd x y)]
    _≤_:= (mul_le_mul_of_nonneg_left (actual_poly_exp (d x y) a P (hd _ _) ha)
      (pow_nonneg (by linarith [hd o x]) _)).trans_eq (by ring)

omit [DecidableEq G] in
theorem actual_weightRow_to_entry (D:Matrix G G ℝ) (d:G→G→ℝ) (τ:G→ℝ) (ρ K:ℝ)
    (hD:∀x,∑y:G,weightAbs d ρ D x y≤K*τ x) (x y:G):
    |D x y|≤K*τ x*Real.exp (-ρ*d x y):=by
  have h:weightAbs d ρ D x y≤K*τ x:=
    (Finset.single_le_sum (f:=fun y=>weightAbs d ρ D x y)
      (fun k _=>weightAbsNonneg d ρ D x k) (Finset.mem_univ y)).trans (hD x)
  unfold weightAbs at h
  apply (le_div_iff₀ (Real.exp_pos _)).mpr h |>.trans_eq
  rw [show -ρ*d x y= -(ρ*d x y) by ring,Real.exp_neg]
  ring

omit [DecidableEq G] in
theorem actual_patch_shell (O:NativeWindowRoster G) (d:G→G→ℝ) (ρ S:ℝ)
    (hShell:∀x,∑y:G,Real.exp (-ρ*d x y)≤S) (i:G) (x:O.patch i):
    ∑y:O.patch i,Real.exp (-ρ*d x.val y.val)≤S:=by
  classical
  have he:(∑y:O.patch i,Real.exp (-ρ*d x.val y.val))=
      ∑y∈O.patch i,Real.exp (-ρ*d x.val y):=
    (Finset.sum_subtype (p:=fun y:G=>y∈O.patch i) (O.patch i) (fun _=>Iff.rfl)
      (fun y=>Real.exp (-ρ*d x.val y))).symm
  rw [he]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Real.exp_nonneg _)).trans (hShell x.val)

end XuGap.OriginalActualPhysicalWindowExponentialBind432
#print axioms XuGap.OriginalActualPhysicalWindowExponentialBind432.actual_poly_exp
#print axioms XuGap.OriginalActualPhysicalWindowExponentialBind432.actual_tau_exp
#print axioms XuGap.OriginalActualPhysicalWindowExponentialBind432.actual_weightRow_to_entry
#print axioms XuGap.OriginalActualPhysicalWindowExponentialBind432.actual_patch_shell
