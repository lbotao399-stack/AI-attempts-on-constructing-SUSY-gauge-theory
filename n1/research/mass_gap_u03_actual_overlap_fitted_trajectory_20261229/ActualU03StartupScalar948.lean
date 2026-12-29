import Mathlib

/-! Original one-plaquette collar and physical Wilson coefficient:
effective bare input β_N=β_bare+2κ, one scalar restored once.
Zero collar case separate, no totalized log. -/
noncomputable section
namespace XuGap.ActualU03StartupScalar948
open scoped BigOperators

def weight (β r w:ℝ):ℝ:=Real.exp (β*(1-r^2/2))*w

theorem good_startup (β κ r w w1 e:ℝ) (hw1:0<w1)
    (hw:w=w1*Real.exp (-κ*r^2+e)) :
    weight β r w/(Real.exp β*w1)=Real.exp (-(β+2*κ)*r^2/2+e) := by
  rw [weight,hw]
  rw [show Real.exp (β*(1-r^2/2))*(w1*Real.exp (-κ*r^2+e)) =
    w1*(Real.exp (β*(1-r^2/2))*Real.exp (-κ*r^2+e)) by ring]
  rw [←Real.exp_add]
  rw [show β*(1-r^2/2)+(-κ*r^2+e)=(-(β+2*κ)*r^2/2+e)+β by ring,Real.exp_add]
  field_simp [hw1.ne',Real.exp_ne_zero]
  ring

theorem zero_startup (β r w1:ℝ):weight β r 0/(Real.exp β*w1)=0:=by simp [weight]

theorem whole_bare_scalar {P:Type*} [Fintype P] (β w1:ℝ) (hw1:0<w1)
    (r w:P→ℝ) :
    (∏ p,weight β (r p) (w p)) =
      Real.exp ((Fintype.card P:ℝ)*(β+Real.log w1))*
      ∏ p,weight β (r p) (w p)/(Real.exp β*w1) := by
  have h0: Real.exp β*w1≠0:=mul_ne_zero (Real.exp_ne_zero _) hw1.ne'
  have hE:Real.exp ((Fintype.card P:ℝ)*(β+Real.log w1))=(Real.exp β*w1)^(Fintype.card P) := by
    rw [Real.exp_nat_mul,Real.exp_add,Real.exp_log hw1]
  rw [hE]
  simp_rw [Finset.prod_div_distrib]
  rw [Finset.prod_const,Finset.card_univ]
  field_simp [h0,Real.exp_ne_zero,hw1.ne']

end XuGap.ActualU03StartupScalar948
end
#print axioms XuGap.ActualU03StartupScalar948.good_startup
#print axioms XuGap.ActualU03StartupScalar948.zero_startup
#print axioms XuGap.ActualU03StartupScalar948.whole_bare_scalar
