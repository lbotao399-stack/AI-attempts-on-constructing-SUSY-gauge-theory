import OriginalActualPhysicalWindowJet432
import ActualOldNativeInverseShellUnified432
import Mathlib.Tactic
/-! Original (10.21), first literal actual inverse derivative. The
complete principal window retains all actual Gram rows; the polynomial
direction price is transferred using a spare exponential. Two physical
shell sums replace the cardinality of the patch. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualPhysicalWindowExponentialJet432
open ActualPhysicalWindowResidual851 OriginalActualPhysicalWindowJet432
variable {G:Type} [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem actual_inverse_jet_exp_entry (A D:Matrix G G ℝ) (O:NativeWindowRoster G)
    (u:ℝ) (i:G) (d:G→G→ℝ) (τ:G→ℝ) (ρ B K T S:ℝ)
    (hρ:0≤ρ) (hB:0≤B) (hK:0≤K) (hT:0≤T) (hS:0≤S)
    (hτ:∀x,0≤τ x)(hd:∀x y,0≤d x y)
    (htri:∀x y z,d x z≤d x y+d y z)
    (hmove:∀x y,τ y≤τ x*T*Real.exp (ρ*d x y))
    (hA:∀j k:O.patch i, |(actualLocalGram A O u i)⁻¹ j k|≤B*Real.exp (-4*ρ*d j.val k.val))
    (hD:∀j k:G, |D j k|≤K*τ j*Real.exp (-4*ρ*d j k))
    (hShell:∀x:O.patch i,∑y:O.patch i,Real.exp (-2*ρ*d x.val y.val)≤S)
    (x y:O.patch i):
    |actualLocalJet A D O u i x y|≤τ x.val*(B*K*B*T*S*S)*Real.exp (-ρ*d x.val y.val):=by
  let R:Matrix (O.patch i) (O.patch i) ℝ:=(actualLocalGram A O u i)⁻¹
  let e:=fun x y:O.patch i=>Real.exp (-2*ρ*d x.val y.val)
  let C:=τ x.val*(B*K*B*T)*Real.exp (-ρ*d x.val y.val)
  have htx:=hτ x.val
  have hC:0≤C:=by dsimp [C]; positivity
  have ht (j k:O.patch i):
      |R x j * D j.val k.val * R k y|≤C*e x j*e j k:=by
    have htj:=hτ j.val
    have hs:d x.val y.val≤d x.val j.val+d j.val k.val+d k.val y.val:=by
      linarith [htri x.val j.val y.val,htri j.val k.val y.val]
    have hp:Real.exp (-4*ρ*d x.val j.val)*Real.exp (-4*ρ*d j.val k.val)*
        Real.exp (-4*ρ*d k.val y.val)*Real.exp (ρ*d x.val j.val)≤
        Real.exp (-ρ*d x.val y.val)*e x j*e j k:=by
      dsimp [e]
      rw [←Real.exp_add,←Real.exp_add,←Real.exp_add,←Real.exp_add,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hs hρ,
        mul_nonneg hρ (hd j.val k.val),mul_nonneg hρ (hd k.val y.val)]
    rw [abs_mul,abs_mul]
    calc
      _≤(B*Real.exp (-4*ρ*d x.val j.val))*(K*τ j.val*Real.exp (-4*ρ*d j.val k.val))*
          (B*Real.exp (-4*ρ*d k.val y.val)):=by
        apply mul_le_mul
        · exact mul_le_mul (hA x j) (hD j.val k.val) (abs_nonneg _) (by positivity)
        · exact hA k y
        · exact abs_nonneg _
        · positivity
      _≤(B*Real.exp (-4*ρ*d x.val j.val))*(K*(τ x.val*T*Real.exp (ρ*d x.val j.val))*
          Real.exp (-4*ρ*d j.val k.val))*(B*Real.exp (-4*ρ*d k.val y.val)):=by
        gcongr
        exact hmove x.val j.val
      _=τ x.val*(B*K*B*T)*(Real.exp (-4*ρ*d x.val j.val)*Real.exp (-4*ρ*d j.val k.val)*
          Real.exp (-4*ρ*d k.val y.val)*Real.exp (ρ*d x.val j.val)):=by ring
      _≤_:= (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by dsimp [C];ring)
  unfold actualLocalJet
  simp only [Matrix.neg_apply,abs_neg]
  change |(R * D.submatrix (O.embed i) (O.embed i) * R) x y|≤_
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply,Finset.sum_mul,Matrix.submatrix_apply]
  calc
    _≤∑k:O.patch i,∑j:O.patch i,|R x j * D j.val k.val * R k y|:=by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun k _=>Finset.abs_sum_le_sum_abs _ _
    _≤∑k:O.patch i,∑j:O.patch i,C*e x j*e j k:=
      Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun j _=>ht j k
    _=∑j:O.patch i,C*e x j*(∑k:O.patch i,e j k):=by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _≤∑j:O.patch i,C*e x j*S:=Finset.sum_le_sum fun j _=>
      mul_le_mul_of_nonneg_left (hShell j) (mul_nonneg hC (Real.exp_nonneg _))
    _=C*(∑j:O.patch i,e x j)*S:=by rw [Finset.mul_sum,Finset.sum_mul]
    _≤C*S*S:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hShell x) hC) hS
    _=_:=by dsimp [C];ring

end XuGap.OriginalActualPhysicalWindowExponentialJet432
#print axioms XuGap.OriginalActualPhysicalWindowExponentialJet432.actual_inverse_jet_exp_entry
