import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NoncommRing

/-! Literal transverse inverse covariance (November 8.11–12) at the
actual punctured real momentum chart. The longitudinal rank-one
subtraction is not an independent gauge inverse. -/
noncomputable section
namespace XuGap
open Matrix
open scoped Matrix BigOperators
variable {F S:Type*} [Fintype F] [Fintype S] [DecidableEq F] [DecidableEq S]

def originalFlatPrecision944 (Gi:Matrix F F ℂ) (q:Matrix F S ℂ)
    (r:Matrix S S ℂ):Matrix F F ℂ:=Gi-Gi*q*r*qᴴ*Gi

omit [DecidableEq F] in
theorem originalFlatPrecisionKills944 (Gi:Matrix F F ℂ) (q:Matrix F S ℂ)
    (r:Matrix S S ℂ) (hr:r*(qᴴ*Gi*q)=1)
    (hs:(qᴴ*Gi*q)*r=1):
    originalFlatPrecision944 Gi q r*q=0 ∧ qᴴ*originalFlatPrecision944 Gi q r=0:=by
  constructor
  · unfold originalFlatPrecision944
    calc
      _=Gi*q-(Gi*q)*(r*(qᴴ*Gi*q)):=by simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
      _=0:=by rw [hr,Matrix.mul_one,sub_self]
  · unfold originalFlatPrecision944
    calc
      _=qᴴ*Gi-((qᴴ*Gi*q)*r)*(qᴴ*Gi):=by simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
      _=0:=by rw [hs,Matrix.one_mul,sub_self]

omit [DecidableEq S] in
theorem originalFlatPrecisionCovariance944 (G Gi:Matrix F F ℂ) (q:Matrix F S ℂ)
    (r:Matrix S S ℂ) (hG:G*Gi=1) (hGi:Gi*G=1):
    G*originalFlatPrecision944 Gi q r=1-q*r*qᴴ*Gi ∧
      originalFlatPrecision944 Gi q r*G=1-Gi*q*r*qᴴ:=by
  constructor
  · unfold originalFlatPrecision944
    calc
      _=G*Gi-(G*Gi)*q*r*qᴴ*Gi:=by simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
      _=_:=by rw [hG,Matrix.one_mul]
  · unfold originalFlatPrecision944
    calc
      _=Gi*G-Gi*q*r*qᴴ*(Gi*G):=by simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
      _=_:=by rw [hGi,Matrix.mul_one]

#print axioms originalFlatPrecisionKills944
#print axioms originalFlatPrecisionCovariance944
end XuGap
