import B7ActualOldOneUsedRatio432
import B7ActualOldPositiveRootHitSubsetPresum432
import B7ActualOldWeightedComplexMayerMajorant432
import ActualOldRatioActualWeightedEndpointTrace432

/-! Actual one-Used selected original ratio subset positive
root-hit price. True distinct selected labels, exact original
same signed Mayer and exponent; structural cover weights
only in positive majorant. Same actual full Gram/window,
Used endpoint restriction before exponent, no new Gaussian.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRatioEndpointEnvelope851
  XuGap.ActualSelectedWindowMean851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{I R Γ:Type}[Fintype I][DecidableEq I][Fintype R]
  [Fintype Γ][DecidableEq Γ]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)(L:ℕ)(r:ℝ)
local notation "Gram"=>fullSelectedGram A.w A.rows
local notation "Src"=>fullSelectedSource A.w A.rows
local notation "Win"=>actualOldReversePhysicalAllWindows432 (N:=N) L r
local notation "g"=>(Real.sqrt A.y)⁻¹
local notation "Used"=>A.used
variable (lab:Γ↪RatioLabel Col I)(hEnds:∀γ i,i∈ratioEndpoints (lab γ)→i∈Used)
local notation "Labs"=>actualOldOneUsedRatioLabels432 A lab hEnds
local notation "loc"=>actualOldRatioUsedLoc432 A
variable (β:ℂ)

def actualOldOneUsedRatioExponent432(γ:Γ)(z:Used→ℝ):ℂ:=
  ratioExponent Gram Win Src β g loc z (Labs γ)

theorem actualOldOneUsedRatioMayerExponent432(γ:Γ)(z:Used→ℝ):
    actualOldOneUsedRatioMayer432 A L r lab hEnds β γ z=
      Complex.exp (actualOldOneUsedRatioExponent432 A L r lab hEnds β γ z)-1:=rfl

variable (w:Γ→ℝ)(T:Finset Γ)
local notation "wT"=>fun γ:Γ=>if γ∈T then w γ else 0
local notation "Bv" v=>actualOldRatioWeightedTraceConstant432 Gram Win Src β g loc Labs v
local notation "Dv" v=>actualOldRatioWeightedTraceDiag432 Gram Win Src β g loc Labs v
local notation "exp0" γ z=>actualOldOneUsedRatioExponent432 A L r lab hEnds β γ z

def actualOldOneUsedRatioWeightedRootHit432(z:Used→ℝ):ℝ:=
  ∑S∈(Finset.univ:Finset Γ).powerset.filter (fun S=>¬Disjoint S T),
    ∏γ∈S,w γ*‖actualOldOneUsedRatioMayer432 A L r lab hEnds β γ z‖

theorem actualOldOneUsedRatioWeightedRootHitNonneg432(hw:∀γ,1≤w γ)(z:Used→ℝ):
    0≤actualOldOneUsedRatioWeightedRootHit432 A L r lab hEnds β w T z:=by
  unfold actualOldOneUsedRatioWeightedRootHit432
  exact Finset.sum_nonneg (fun S _=>Finset.prod_nonneg (fun γ _=>mul_nonneg
    ((by norm_num:0≤(1:ℝ)).trans (hw γ)) (norm_nonneg _)))

theorem actualOldOneUsedRatioWeightedRootHitPointwise432(hw:∀γ,1≤w γ)(z:Used→ℝ):
    actualOldOneUsedRatioWeightedRootHit432 A L r lab hEnds β w T z≤
      (Bv wT+∑i:Used,Dv wT i*(z i)^2)*
        Real.exp (Bv w+∑i:Used,Dv w i*(z i)^2):=by
  let a:=fun γ=>w γ*‖exp0 γ z‖
  let b:=fun γ=>w γ*‖actualOldOneUsedRatioMayer432 A L r lab hEnds β γ z‖
  have hW:∀γ,0≤w γ:=fun γ=>(by norm_num:0≤(1:ℝ)).trans (hw γ)
  have hWT:∀γ,0≤wT γ:=by intro γ;dsimp;split <;> simp [hW]
  have hA:∀γ∈(Finset.univ:Finset Γ),0≤a γ:=fun γ _=>mul_nonneg (hW γ) (norm_nonneg _)
  have hB:∀γ∈(Finset.univ:Finset Γ),0≤b γ∧b γ≤Real.exp(a γ)-1:=by
    intro γ _
    refine ⟨mul_nonneg (hW γ) (norm_nonneg _),?_⟩
    dsimp [a,b]
    rw [actualOldOneUsedRatioMayerExponent432]
    exact actualOldWeightedComplexMayerNorm432 _ _ (hw γ)
  have h:=actualOldPositiveRootHitSubsetsBound432 (Finset.univ:Finset Γ) T a b
    (Finset.subset_univ _) hA hB
  have hTotal:=actualOldRatioWeightedTraceExponentBound432 Gram Win Src β g loc Labs w hW z
  have hRoot:=actualOldRatioWeightedTraceExponentBound432 Gram Win Src β g loc Labs wT hWT z
  have hRoot':(∑γ∈T,a γ)≤Bv wT+∑i:Used,Dv wT i*(z i)^2:=by
    simpa [a,actualOldOneUsedRatioExponent432,ite_mul,Finset.sum_ite_mem] using hRoot
  have hTotal':(∑γ:Γ,a γ)≤Bv w+∑i:Used,Dv w i*(z i)^2:=hTotal
  have hP:0≤Bv wT+∑i:Used,Dv wT i*(z i)^2:=
    (Finset.sum_nonneg (fun γ hγ=>hA γ (Finset.mem_univ _))).trans hRoot'
  exact h.trans (mul_le_mul hRoot' (Real.exp_le_exp.mpr hTotal') (Real.exp_nonneg _) hP)

end
end Step17Source.Occupied.Marked
