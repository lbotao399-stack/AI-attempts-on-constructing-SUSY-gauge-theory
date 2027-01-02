import TargetBareCloverActualFirstPrincipalColumnsThin432
import TargetBareCloverLiteralSpinFrame432

/-! Literal actual target principal first exterior matrix on every six
ordered pair and 24 odd curvature-spin directions, before corrected
interacting error. The four-spin basis is the identical old/Paper gamma
frame; the additional physical Majorana phase/reference normalization
and t'/t units are not identified here. Every entry is an actual first
open-pair or radial/open-strength read, not a fitted diagonal. -/
namespace TargetBareClover
open TargetReconstruction Paper TargetLabelMotion TargetFree
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped Classical
noncomputable section

abbrev ActualFirstPrincipalLabel432 := Plane ⊕ (Plane × Axis)

theorem actualFirstPrincipalLabelCard432 : Fintype.card ActualFirstPrincipalLabel432=30:=by decide

variable (s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
variable (hm:1≤s.J-1)(hAd:ActualOldOrdinarySpinAdmitted432 (s::tail))
variable (hodd:∀x∈s::tail,x.L%2=1)

def actualFirstOddScale432 : ℂ := actualFirstSpinPhysicalConstant432 s *
  ((-(1/(8*(s.L:ℝ)^2)):ℝ):ℂ)

def actualFirstPrincipalDiag432 : ActualFirstPrincipalLabel432 → ℂ
  | .inl _ => ((s.L:ℂ)^3)⁻¹
  | .inr _ => actualFirstOddScale432 s

def actualFirstPrincipalReadMatrix432 (r:HistAlias s.L) :
    Matrix ActualFirstPrincipalLabel432 ActualFirstPrincipalLabel432 ℂ :=
  fun a b=>match a,b with
  | .inl p,.inl q => second p.val.1 p.val.2 (actualFirstOpenPair s tail r q)
  | .inl p,.inr (q,β) => second p.val.1 p.val.2
      (actualFirstRadialOpenStrength s tail r q.val.1 q.val.2 q.val.1 q.val.2 β 0)
  | .inr (p,α),.inl q => deriv (fun _ : ℝ=>first α 2 (actualFirstOpenPair s tail r q)) 0
  | .inr (p,α),.inr (q,β) => deriv (fun t : ℝ=>first α 2
      (actualFirstRadialOpenStrength s tail r p.val.1 p.val.2 q.val.1 q.val.2 β t)) 0

theorem actualTargetSecondSpinPair432 (p q:Plane)(U:Links) :
    second p.val.1 p.val.2 (evaluate U (spinPair q))=if q=p then 1 else 0:=by
  rcases p with ⟨⟨i,j⟩,hij⟩
  rcases q with ⟨⟨k,l⟩,hkl⟩
  simp only [spinPair,map_sum,map_mul,read_letter,as_psi,second_product]
  rw [Finset.sum_eq_single 0]
  · have hn:¬(l=i∧k=j):=by
      rintro ⟨rfl,rfl⟩; exact (not_lt_of_ge hij.le) hkl
    simp only [and_true,eq_self]
    have hcross:(if l=i then (if k=j then (1:ℂ) else 0) else 0)=0:=by
      by_cases a:l=i
      · have b:k≠j:=fun b=>hn ⟨a,b⟩
        simp [a,b]
      · simp [a]
    rw [hcross,sub_zero]
    by_cases hk:k=i <;> by_cases hl:l=j <;>
      simp [hk,hl,Subtype.ext_iff,Prod.ext_iff]
  · intro a _ ha;simp [ha]
  · simp

include hm hAd hodd in
theorem actualFirstPrincipalReadMatrixDiag432 (r:HistAlias s.L) :
    actualFirstPrincipalReadMatrix432 s tail r = Matrix.diagonal (actualFirstPrincipalDiag432 s):=by
  classical
  ext a b
  cases a with
  | inl p =>
    cases b with
    | inl q =>
      change second p.val.1 p.val.2 (actualFirstOpenPair s tail r q)=_
      rw [actualFirstOpenPairScale s tail hm hAd hodd r q (fun _=>1),map_smul,
        actualTargetSecondSpinPair432]
      by_cases e:p=q <;> simp [Matrix.diagonal_apply,actualFirstPrincipalDiag432,e,eq_comm]
    | inr z =>
      rcases z with ⟨q,β⟩
      change second p.val.1 p.val.2
        (actualFirstRadialOpenStrength s tail r q.val.1 q.val.2 q.val.1 q.val.2 β 0)=_
      simp [actualFirstRadialOpenStrength,actualFirstOpenLetter_apply s tail hm hAd hodd,
        as_psi,second_psi,Matrix.diagonal_apply]
  | inr z =>
    rcases z with ⟨p,α⟩
    cases b with
    | inl q => simp [actualFirstPrincipalReadMatrix432,Matrix.diagonal_apply]
    | inr z =>
      rcases z with ⟨q,β⟩
      change deriv (fun t : ℝ=>first α 2
        (actualFirstRadialOpenStrength s tail r p.val.1 p.val.2 q.val.1 q.val.2 β t)) 0=_
      rw [(actualFirstRadialOpenStrengthDerivative s tail hm hAd hodd r p.property q.property α β).deriv]
      have he:(α=β∧q.val.1=p.val.1∧q.val.2=p.val.2) ↔ (p,α)=(q,β):=by
        simp [Prod.ext_iff,Subtype.ext_iff,eq_comm,and_comm,and_left_comm,and_assoc]
      simp [Matrix.diagonal_apply,actualFirstPrincipalDiag432,actualFirstOddScale432,he]

theorem actualFirstPrincipalDiagNonzero432 (l:ActualFirstPrincipalLabel432):
    actualFirstPrincipalDiag432 s l≠0:=by
  have hL:(s.L:ℂ)≠0:=by exact_mod_cast s.hL.ne'
  have hR:0<(s.L:ℝ):=by exact_mod_cast s.hL
  have hS:((Real.sqrt (s.L:ℝ):ℝ):ℂ)≠0:=by
    exact_mod_cast (Real.sqrt_pos.2 hR).ne'
  cases l with
  | inl _=>exact inv_ne_zero (pow_ne_zero 3 hL)
  | inr _=>
    apply mul_ne_zero
    · unfold actualFirstSpinPhysicalConstant432
      exact div_ne_zero hS (pow_ne_zero 2 hL)
    · have hden:(8*(s.L:ℝ)^2)≠0:=mul_ne_zero (by norm_num) (pow_ne_zero 2 hR.ne')
      have hn:-(1/(8*(s.L:ℝ)^2))≠0:=neg_ne_zero.mpr (one_div_ne_zero hden)
      exact Complex.ofReal_ne_zero.mpr hn

include hm hAd hodd in
theorem actualFirstPrincipalReadMatrixUnit432 (r:HistAlias s.L) :
    IsUnit (actualFirstPrincipalReadMatrix432 s tail r).det:=by
  classical
  rw [actualFirstPrincipalReadMatrixDiag432 s tail hm hAd hodd,Matrix.det_diagonal]
  apply isUnit_iff_ne_zero.mpr
  exact Finset.prod_ne_zero_iff.mpr fun l _=>actualFirstPrincipalDiagNonzero432 s l

end
end TargetBareClover
#print axioms TargetBareClover.actualFirstPrincipalReadMatrixDiag432
#print axioms TargetBareClover.actualFirstPrincipalReadMatrixUnit432
#print axioms TargetBareClover.actualFirstPrincipalLabelCard432
