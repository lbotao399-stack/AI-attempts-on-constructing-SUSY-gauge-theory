import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Interval.Set.Infinite
namespace XuGap.ActualU2PositivePolynomialIdentity
noncomputable section
open MvPolynomial
theorem positive_eval_zero {n:ℕ} (P:MvPolynomial (Fin n) ℂ)
    (h:∀ x:Fin n→ℝ,(∀ i,0<x i)→eval (fun i=>(x i:ℂ)) P=0):P=0 := by
  induction n with
  | zero =>
    apply (MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)).injective
    rw [RingEquiv.map_zero]
    obtain ⟨a,rfl⟩:=(MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)).symm.surjective P
    simp only [RingEquiv.apply_symm_apply]
    have hh:=h finZeroElim (fun i=>Fin.elim0 i)
    simpa using hh
  | succ n ih =>
    apply (finSuccEquiv ℂ n).injective
    rw [map_zero]
    letI : Infinite ℂ := Infinite.of_injective Complex.ofReal Complex.ofReal_injective
    letI : Infinite (MvPolynomial (Fin n) ℂ) := Infinite.of_injective MvPolynomial.C (MvPolynomial.C_injective _ _)
    apply Polynomial.funext
    intro q
    rw [Polynomial.eval_zero]
    apply ih
    intro x hx
    let E:=eval (fun i=>(x i:ℂ))
    let R:Polynomial ℂ:=(finSuccEquiv ℂ n P).map E
    have hR:R=0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply ((Set.Ioi_infinite (0:ℝ)).image Complex.ofReal_injective.injOn).mono
      intro z hz
      obtain ⟨a,ha,rfl⟩:=hz
      change R.eval (a:ℂ)=0
      have hh:=eval_polynomial_eval_finSuccEquiv (x:=fun i=>(x i:ℂ)) P (C (a:ℂ))
      have he:eval (Fin.cases (a:ℂ) (fun i=>(x i:ℂ))) P=0 := by
        let y:Fin (n+1)→ℝ:=Fin.cons a x
        have hfun:Fin.cases (a:ℂ) (fun i=>(x i:ℂ))=fun i=>(y i:ℂ) := by
          funext i; refine Fin.cases rfl (fun j=>rfl) i
        rw [hfun]
        exact h y (by intro i; refine Fin.cases ha hx i)
      simp only [eval_C] at hh
      have hz:E (Polynomial.eval (C (a:ℂ)) (finSuccEquiv ℂ n P))=0 := by
        simpa [E] using hh.trans he
      unfold R
      rw [Polynomial.eval_map]
      change Polynomial.eval₂ E (a:ℂ) (finSuccEquiv ℂ n P)=0
      have hq:E (C (a:ℂ))=(a:ℂ):=eval_C _
      rw [←hq,Polynomial.eval₂_at_apply]
      exact hz
    have hh:=congrArg (Polynomial.eval (E q)) hR
    rw [Polynomial.eval_zero] at hh
    change E (Polynomial.eval q (finSuccEquiv ℂ n P))=0
    rw [←Polynomial.eval₂_at_apply E q,Polynomial.eval₂_eq_eval_map]
    exact hh
theorem positive_eval_eq {n:ℕ} (P Q:MvPolynomial (Fin n) ℂ)
    (h:∀ x:Fin n→ℝ,(∀ i,0<x i)→eval (fun i=>(x i:ℂ)) P=eval (fun i=>(x i:ℂ)) Q):
    P=Q := by
  apply sub_eq_zero.mp
  apply positive_eval_zero
  intro x hx
  rw [map_sub,h x hx,sub_self]
#print axioms positive_eval_zero
#print axioms positive_eval_eq
end
end XuGap.ActualU2PositivePolynomialIdentity
