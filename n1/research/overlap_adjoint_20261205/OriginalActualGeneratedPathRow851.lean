import OriginalActualWholeMatchingAggregate851Port
import Mathlib.Tactic

/-! Original Regions (2): literal path occurrences, not already
cancelled numerical entries. A slot's roster has every open kernel
occurrence, every target-key and contraction occurrence, and one
literal accept. The price is derived from its two actual absolute
kernel rows. -/
namespace XuGap.ActualGeneratedPathRow851
open XuGap.MagneticGrid
noncomputable section
open scoped BigOperators
variable {K O:Type}[Fintype O][Fintype K]
  {P:K→Type}[∀ k,Fintype (P k)]

abbrev PathChoice := Sum O (Sum (Sigma P) Unit)

def actualPathChoiceKey : PathChoice (O:=O) (P:=P)→ActualChoice851 K
  | .inl _=>.inl ()
  | .inr (.inl v)=>.inr (.inl v.1)
  | .inr (.inr _)=>.inr (.inr ())

def actualPathChoiceCoeff (opn:O→ℂ)(pair:∀k,P k→ℂ)(h:ℝ):
    PathChoice (O:=O) (P:=P)→ℂ
  | .inl v=>opn v
  | .inr (.inl v)=>pair v.1 v.2/(h:ℂ)^2
  | .inr (.inr _)=>1

def actualPathChoiceWeight (opn:O→ℝ)(pair:∀k,P k→ℝ)(h:ℝ):
    PathChoice (O:=O) (P:=P)→ℝ
  | .inl v=>opn v
  | .inr (.inl v)=>pair v.1 v.2/h^2
  | .inr (.inr _)=>1

omit [Fintype O] [Fintype K] [(k : K) → Fintype (P k)] in
theorem actualPathWeightNonneg (opn:O→ℝ)(pair:∀k,P k→ℝ)(h:ℝ)
    (ho:∀ v,0≤opn v)(hp:∀ k v,0≤pair k v):
    ∀ d:PathChoice (O:=O) (P:=P),0≤actualPathChoiceWeight opn pair h d:=by
  intro d
  rcases d with v|⟨v|v⟩
  · exact ho v
  · exact div_nonneg (hp v.1 v.2) (sq_nonneg h)
  · norm_num [actualPathChoiceWeight]

omit [Fintype O] [Fintype K] [(k : K) → Fintype (P k)] in
theorem actualPathCoeffDominated (opn:O→ℂ)(pair:∀k,P k→ℂ)(wo:O→ℝ)(wp:∀k,P k→ℝ)
    (h:ℝ)(ho:∀v,‖opn v‖≤wo v)(hp:∀k v,‖pair k v‖≤wp k v):
    ∀ d:PathChoice (O:=O) (P:=P),‖actualPathChoiceCoeff opn pair h d‖≤actualPathChoiceWeight wo wp h d:=by
  intro d
  rcases d with v|⟨v|v⟩
  · exact ho v
  · simp only [actualPathChoiceCoeff,actualPathChoiceWeight,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact div_le_div_of_nonneg_right (hp v.1 v.2) (sq_nonneg h)
  · norm_num [actualPathChoiceCoeff,actualPathChoiceWeight]

theorem actualGeneratedPathPriceExact (opn:O→ℝ)(pair:∀k,P k→ℝ)(h u:ℝ):
    (∑ d:PathChoice (O:=O) (P:=P),actualPathChoiceWeight opn pair h d*
      actualPathAux851 u (actualPathChoiceKey d))=
      (∑ v:O,opn v)+(∑ k:K,∑ v:P k,pair k v)/(u*h^2)+u:=by
  classical
  simp only [PathChoice,Fintype.sum_sum_type,Fintype.sum_sigma,
    actualPathChoiceWeight,actualPathChoiceKey,actualPathAux851,mul_one,one_mul,Fintype.sum_unique]
  rw [show (∑ k:K,∑ v:P k,pair k v/h^2*(1/u))=(∑ k:K,∑ v:P k,pair k v)/(u*h^2) by
    simp only [div_eq_mul_inv,mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro v _
    ring]
  ring

theorem actualGeneratedPathRow (opn:O→ℝ)(pair:∀k,P k→ℝ)(h b a:ℝ)
    (hh:0<h)(hb:0<b)(ho:∑v,opn v≤a)(hp:∑k,∑v,pair k v≤b):
    let u:=Real.sqrt b/h
    (∑ d:PathChoice (O:=O) (P:=P),actualPathChoiceWeight opn pair h d*
      actualPathAux851 u (actualPathChoiceKey d))≤a+2*u:=by
  dsimp
  have hu:0<Real.sqrt b/h:=div_pos (Real.sqrt_pos.2 hb) hh
  rw [actualGeneratedPathPriceExact opn pair h _]
  have hb' : b/((Real.sqrt b/h)*h^2)=Real.sqrt b/h:=by
    field_simp [hh.ne', (Real.sqrt_pos.2 hb).ne']
    nlinarith [Real.sq_sqrt hb.le]
  have hden:0≤(Real.sqrt b/h)*h^2:=mul_nonneg hu.le (sq_nonneg h)
  linarith [div_le_div_of_nonneg_right hp hden]

end
end XuGap.ActualGeneratedPathRow851
#print axioms XuGap.ActualGeneratedPathRow851.actualPathWeightNonneg
#print axioms XuGap.ActualGeneratedPathRow851.actualPathCoeffDominated
#print axioms XuGap.ActualGeneratedPathRow851.actualGeneratedPathPriceExact
#print axioms XuGap.ActualGeneratedPathRow851.actualGeneratedPathRow
