import Step05ActualFirstSelectedGramRowEnergyUnified432
import OriginalActualPrincipalPathPower851

/-! Literal selected actual full Gram weighted row/column upper
from same mixed physical row→column anchors. This formula has
no affine constant/source f and no M/N/pull dependency. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPrincipalPathPower851
open scoped BigOperators Matrix
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]

def actualFirstMixedRowWeight432 (w:Windows I G)(A:Rows G R)
    (dR:R→G→ℝ)(ρ:ℝ)(r:R)(q:G):ℝ:=
  |w.coeff A r q| *Real.exp (ρ*dR r q)

theorem actualFirstSelectedWeightedGramEntry432
    (w:Windows I G)(A:Rows G R)(d:G→G→ℝ)(dR:R→G→ℝ)(ρ:ℝ)
    (hρ:0≤ρ)(hz:∀i,d i i=0)
    (htri:∀r i j,d i j≤dR r i+dR r j)(i j:G):
    weightAbs d ρ (fullSelectedGram w A) i j≤
      (∑r:R,actualFirstMixedRowWeight432 w A dR ρ r i*
        actualFirstMixedRowWeight432 w A dR ρ r j)+
      (if i∉w.active ∧ i=j then 1 else 0):=by
  classical
  unfold weightAbs fullSelectedGram
  have hd:|(if i∉w.active ∧ i=j then (1:ℝ) else 0)| *
      Real.exp (ρ*d i j)=(if i∉w.active ∧ i=j then (1:ℝ) else 0):=by
    split_ifs with h
    · obtain ⟨_,rfl⟩:=h
      simp [hz]
    · simp
  calc
    _≤((∑r:R,|w.coeff A r i*w.coeff A r j|)+
        |if i∉w.active ∧ i=j then (1:ℝ) else 0|)*Real.exp (ρ*d i j):=
      mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
        (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)) (Real.exp_nonneg _)
    _=(∑r:R,|w.coeff A r i*w.coeff A r j| *Real.exp (ρ*d i j))+
        (if i∉w.active ∧ i=j then 1 else 0):=by
      rw [add_mul,Finset.sum_mul,hd]
    _≤_:=add_le_add_left (Finset.sum_le_sum (fun r _=>by
      unfold actualFirstMixedRowWeight432
      rw [abs_mul]
      have he:Real.exp (ρ*d i j)≤Real.exp (ρ*dR r i)*Real.exp (ρ*dR r j):=by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left (htri r i j) hρ]
      calc
        _≤(|w.coeff A r i| *|w.coeff A r j|)*
          (Real.exp (ρ*dR r i)*Real.exp (ρ*dR r j)):=
            mul_le_mul_of_nonneg_left he (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _=_:=by ring)) _

theorem actualFirstSelectedWeightedGramUpper432
    (w:Windows I G)(A:Rows G R)(d:G→G→ℝ)(dR:R→G→ℝ)(ρ B:ℝ)
    (hρ:0≤ρ)(hB:0≤B)(hz:∀i,d i i=0)
    (htri:∀r i j,d i j≤dR r i+dR r j)
    (hRow:∀r,∑q:G,actualFirstMixedRowWeight432 w A dR ρ r q≤B)
    (hCol:∀q,∑r:R,actualFirstMixedRowWeight432 w A dR ρ r q≤B):
    (∀i,∑j:G,weightAbs d ρ (fullSelectedGram w A) i j≤B^2+1) ∧
    (∀j,∑i:G,weightAbs d ρ (fullSelectedGram w A) i j≤B^2+1):=by
  classical
  let W:=actualFirstMixedRowWeight432 w A dR ρ
  have hpos:∀r q,0≤W r q:=fun r q=>mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have hsum:∀i,∑j:G,((∑r:R,W r i*W r j)+(if i∉w.active ∧ i=j then 1 else 0))≤B^2+1:=by
    intro i
    rw [Finset.sum_add_distrib,Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
    have hfirst:(∑r:R,W r i*(∑j:G,W r j))≤B^2:=by
      calc
        _≤∑r:R,W r i*B:=Finset.sum_le_sum (fun r _=>mul_le_mul_of_nonneg_left (hRow r) (hpos _ _))
        _=(∑r:R,W r i)*B:=by rw [Finset.sum_mul]
        _≤B^2:=by simpa [pow_two] using mul_le_mul_of_nonneg_right (hCol i) hB
    have hsecond:(∑j:G,if i∉w.active ∧ i=j then (1:ℝ) else 0)≤1:=by
      by_cases hi:i∈w.active <;> simp [hi]
    linarith only [hfirst,hsecond]
  constructor
  · intro i
    exact (Finset.sum_le_sum (fun j _=>actualFirstSelectedWeightedGramEntry432 w A d dR ρ hρ hz htri i j)).trans (hsum i)
  · intro j
    calc
      _≤∑i:G,((∑r:R,W r i*W r j)+(if i∉w.active ∧ i=j then (1:ℝ) else 0)):=
        Finset.sum_le_sum (fun i _=>actualFirstSelectedWeightedGramEntry432 w A d dR ρ hρ hz htri i j)
      _=∑i:G,((∑r:R,W r j*W r i)+(if j∉w.active ∧ j=i then (1:ℝ) else 0)):=by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h:i=j
        · simp [h]
        · simp [h,Ne.symm h,mul_comm]
      _≤_:=hsum j

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSelectedWeightedGramUpper432
