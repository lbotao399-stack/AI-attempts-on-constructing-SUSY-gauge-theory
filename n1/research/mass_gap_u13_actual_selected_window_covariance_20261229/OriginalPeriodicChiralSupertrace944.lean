import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Finite positive-energy block of the literal periodic supertrace.
The actual temporal twist together with fermion parity is Gamma.
A contracting charge on this block and exact chiral closure force
its marked supertrace to vanish. No global trace cyclicity. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem originalPeriodicChiralTerm944
    (Gamma T Q h:Matrix ι ι ℂ)
    (hGamma:Gamma*Q=-(Q*Gamma)) (hT:T*Q=Q*T) :
    trace (Gamma*T*(Q*h+h*Q))=0 := by
  calc
    _=trace (Gamma*Q*T*h)+trace ((Gamma*T*h)*Q):=by
      rw [mul_add,trace_add]
      congr 1
      · rw [←mul_assoc, mul_assoc Gamma T Q, hT]
        simp only [mul_assoc]
      · simp only [mul_assoc]
    _=0:=by
      rw [hGamma,neg_mul,neg_mul,trace_neg,trace_mul_comm (Gamma*T*h) Q]
      simp only [mul_assoc,neg_add_cancel]

theorem originalPeriodicChiralSupertrace944
    (Gamma T Q h:Matrix ι ι ℂ)
    (hGamma:Gamma*Q=-(Q*Gamma)) (hT:T*Q=Q*T) (hHom:Q*h+h*Q=1) :
    trace (Gamma*T)=0 := by
  have hh:=originalPeriodicChiralTerm944 Gamma T Q h hGamma hT
  rwa [hHom,mul_one] at hh

theorem originalPeriodicChiralMany944 {κ:Type*} [Fintype κ]
    (Gamma T:Matrix ι ι ℂ) (Q h:κ→Matrix ι ι ℂ)
    (hGamma:∀ i,Gamma*Q i=-(Q i*Gamma)) (hT:∀ i,T*Q i=Q i*T)
    (hHom:(∑ i:κ,(Q i*h i+h i*Q i))=1) :
    trace (Gamma*T)=0 := by
  calc
    _=trace (Gamma*T*(∑ i:κ,(Q i*h i+h i*Q i))):=by rw [hHom,mul_one]
    _=∑ i:κ,trace (Gamma*T*(Q i*h i+h i*Q i)):=by rw [Finset.mul_sum,Matrix.trace_sum]
    _=0:=Finset.sum_eq_zero (fun i _=>originalPeriodicChiralTerm944 _ _ _ _ (hGamma i) (hT i))

#print axioms originalPeriodicChiralTerm944
#print axioms originalPeriodicChiralSupertrace944
#print axioms originalPeriodicChiralMany944
end XuGap
