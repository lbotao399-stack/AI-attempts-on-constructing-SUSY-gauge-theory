import ActualOldOrdinaryOriginalBudgetLinear432
noncomputable section
namespace Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432
open scoped ENNReal
def Finite (A : ActualOldOrdinaryOriginalBudget432) : Prop := A.raw ≠ ∞ ∧ A.group ≠ ∞
theorem finiteProductLinear (r:ℝ≥0∞) (S P B H A:ActualOldOrdinaryOriginalBudget432)(ζ:ℂ)
    (hr:r≠∞)(hS:Finite S)(hP:Finite P)(hB:Finite B)(hH:Finite H)(hA:Finite A) :
    Finite (productLinear r S P B H A ζ) := by
  have hm (X Y:ActualOldOrdinaryOriginalBudget432)(hx:Finite X)(hy:Finite Y):Finite (mulLinear r X Y):=by
    obtain ⟨hx1,hx2⟩:=hx; obtain ⟨hy1,hy2⟩:=hy
    dsimp [Finite,mulLinear]
    constructor <;> finiteness
  have hd (X:ActualOldOrdinaryOriginalBudget432)(hx:Finite X):Finite (adjLinear r X):=by
    obtain ⟨hx1,hx2⟩:=hx
    dsimp [Finite,adjLinear]
    constructor <;> finiteness
  have hAF:Finite (AFLinear r S):=by
    obtain ⟨hx1,hx2⟩:=hS
    dsimp [Finite,AFLinear]
    constructor <;> finiteness
  have hAG:Finite (AGLinear S):=by
    obtain ⟨hx1,hx2⟩:=hS
    dsimp [Finite,AGLinear]
    constructor <;> finiteness
  have hone:Finite one:=by simp [Finite,one]
  have hscale (z:ℂ)(X:ActualOldOrdinaryOriginalBudget432)(hx:Finite X):Finite (scale z X):=by
    obtain ⟨hx1,hx2⟩:=hx
    dsimp [Finite,scale]
    constructor <;> finiteness
  have hadd (X Y:ActualOldOrdinaryOriginalBudget432)(hx:Finite X)(hy:Finite Y):Finite (X.add Y):=by
    obtain ⟨hx1,hx2⟩:=hx; obtain ⟨hy1,hy2⟩:=hy
    dsimp [Finite,add]
    constructor <;> finiteness
  unfold productLinear
  let RF:=mulLinear r (AFLinear r S) B
  have hRF:Finite RF:=hm _ _ hAF hB
  exact hm _ _ (hadd _ _ (hadd _ _ (hm _ _ (hm _ _ hRF hP) (hd _ hRF))
    (hm _ _ (hm _ _ hAG (hadd _ _ hone (hscale (-1) _ hH))) (hd _ hAG))) (hscale (-ζ) _ hone)) hA

theorem finiteSlopeHalf (C:ℝ≥0∞)(hC:C≠∞):
    ∃ε:ℝ,0<ε ∧ ε≤1 ∧ C*ENNReal.ofReal ε≤(2:ℝ≥0∞)⁻¹ := by
  let q:ℝ:=C.toReal
  have hq:0≤q:=ENNReal.toReal_nonneg
  let ε:ℝ:=(2*(q+1))⁻¹
  have hε:0<ε:=by dsimp [ε]; positivity
  refine ⟨ε,hε,?_,?_⟩
  · dsimp [ε]; apply inv_le_one_of_one_le₀; linarith
  · rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul hq]
    have hf:q*ε≤1/2:=by
      dsimp [ε]; rw [←div_eq_mul_inv]
      apply (div_le_iff₀ (show 0<2*(q+1) by positivity)).2; linarith
    exact (ENNReal.ofReal_le_ofReal hf).trans (by norm_num [ENNReal.ofReal_div_of_pos])
theorem finiteProductHalf (r:ℝ≥0∞) (S P B H A:ActualOldOrdinaryOriginalBudget432)(ζ:ℂ)
    (hr:r≠∞)(hS:Finite S)(hP:Finite P)(hB:Finite B)(hH:Finite H)(hA:Finite A) :
    ∃ε:ℝ,0<ε ∧ ε≤1 ∧ (productLinear r S P B H A ζ).group*ENNReal.ofReal ε≤(2:ℝ≥0∞)⁻¹ :=
  finiteSlopeHalf _ (finiteProductLinear r S P B H A ζ hr hS hP hB hH hA).2
end Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432.finiteProductLinear
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432.finiteProductHalf
