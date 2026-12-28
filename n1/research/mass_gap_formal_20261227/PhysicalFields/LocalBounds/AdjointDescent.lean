import LocalBounds.StressRelations
/-! On the common domain the conjugate of a double descent on an
even field has the same phase. The inner commutator gives a minus
sign and conjugation of the square of the phase gives another one. -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000

variable {H V τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} [AddCommGroup V] [Module ℂ V]
    (M : PointMultiplet S V τ)


variable {A B X Y Z W : Module.End ℂ D}

theorem Compose.pair_sum (h : CoreAdjoint X Y) (k : CoreAdjoint Z W) :
    CoreAdjoint (X + Z) (Y + W) := by
  intro x y
  rw [LinearMap.add_apply,LinearMap.add_apply,inner_add_left,inner_add_right,h,k]

theorem Compose.pair_scale (h : CoreAdjoint X Y) (c : ℂ) :
    CoreAdjoint (c • X) (conj c • Y) := by
  intro x y
  rw [LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,h]

theorem Compose.pair_odd (h : CoreAdjoint X Y) (k : CoreAdjoint Z W) :
    CoreAdjoint (gradedAction X true Z) (gradedAction Y true W) := by
  rw [gradedAction_odd,gradedAction_odd,add_comm (Y*W)]
  exact pair_sum (h.mul k) (k.mul h)

theorem Compose.pair_double (a : CoreAdjoint X Y) (b : CoreAdjoint Z W)
    (c : CoreAdjoint A B) :
    CoreAdjoint (rotatedAction X true (rotatedAction Z false A))
      (rotatedAction Y true (rotatedAction W false B)) := by
  simp only [rotatedAction,LinearMap.smul_apply,map_smul,smul_smul,descentPhase_sq]
  simpa only [Complex.conj_I,map_neg,smul_neg,neg_smul,neg_neg] using
    pair_scale (pair_odd a (b.even c)) Complex.I

def Compose.swapPair (u : D1.Vec) : D1.Vec := (u.2,u.1)

theorem Compose.pair_mixed (f : τ) (u v : D1.Vec) :
    CoreAdjoint (M.smear f false (D1.mixedCurrent M u v))
      (-M.smear f false (D1.mixedCurrent M (swapPair u) (swapPair v))) := by
  have h := (M.fz f).reality u.1 u.2
  have h₁ := pair_double (S.adj v.1) (S.adj_bar v.2) h
  have h₂ := pair_double (S.adj_bar v.2) (S.adj v.1) h
  simp only [D1.mixedCurrent,D1.J,swapPair,map_smul,map_sub,M.hQ,M.hbar,M.hJ,
    Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,Superalgebra.undotted,
    Superalgebra.dotted]
  simpa only [map_div₀,map_one,map_ofNat,smul_sub,neg_sub] using pair_scale (h₁.sub h₂) (1/2)

#print axioms XuGap.Compose.pair_sum
#print axioms XuGap.Compose.pair_scale
#print axioms XuGap.Compose.pair_odd
#print axioms XuGap.Compose.pair_double
#print axioms XuGap.Compose.pair_mixed
end XuGap
