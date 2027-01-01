import ActualOldHistoryFourierPhysicalCompletePrice432

/-! Literal actual contour row/column L^14 positive price,
from the genuine pointwise Fourier coefficient bound
C L² exp(−c |Y|/L²) and fine-unit a≤c/(2L³).
No scalar summability or separate L14 premise. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section

theorem actualOldHistoryContourScalarL10Bound432
    (s:ActualSmoothOccupiedStep)(C c a:ℝ)(hC:0≤C)(hc:0<c)
    (ha:0≤a)(haw:a*(s.L:ℝ)≤c/(2*(s.L:ℝ)^2)):
    (∑'d,actualOldContourCorrectorScalarPrice432 s a
      (actualOldHistoryStripProfile432 (C*(s.L:ℝ)^2) (c/(s.L:ℝ)^2)) d)≤
      C*Real.exp(2*c)*(2*Real.exp(c/2)/(c/2))^4*(s.L:ℝ)^10:=by
  let L:ℝ:=s.L
  have hL:1≤L:=by dsimp [L];exact_mod_cast (show 1≤s.L from s.positive)
  have hL0:0<L:=by linarith
  let σ:=c/L^2
  let w:=a*L
  have hgap:0<σ-w:=by
    have hh:0<c/(2*L^2):=by positivity
    dsimp [σ,w] at *
    linarith
  have hrate:(c/2)/L^2≤σ-w:=by
    dsimp [σ,w] at *
    linarith
  have hws:4*w≤2*c:=by
    have hw:w≤c/2:=calc
      _≤c/(2*L^2):=haw
      _≤c/2:=by
        apply (div_le_iff₀ (show 0<2*L^2 by positivity)).2
        nlinarith
    linarith
  let F:=actualOldContourCorrectorScalarPrice432 s a
      (actualOldHistoryStripProfile432 (C*L^2) σ)
  let D:=fun d:LiftVector=>(C*L^2*Real.exp(2*c))*
    Real.exp (-((c/2)/L^2)*(actualOldLiftNormOne432 d:ℝ))
  have hF:∀d,F d=actualOldLiftWeightedExponential432 (C*L^2) σ w 4 d:=by intro d;rfl
  have hS:Summable F:=(actualOldContourFourierStripScalar432 s a (C*L^2) σ hgap).1
  have hD:Summable D:=(actualOldLiftExpGeometricSummable432 ((c/2)/L^2) (by positivity)).mul_left _
  have hle:∀d,F d≤D d:=by
    intro d
    rw [hF,actualOldLiftWeightedExponentialEq432]
    unfold D
    apply mul_le_mul
    · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hws) (by positivity)
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg hrate) (by positivity)
    · positivity
    · positivity
  calc
    _≤∑'d,D d:=hS.tsum_le_tsum hle hD
    _≤_:=by
      unfold D
      rw [tsum_mul_left]
      have hh:=actualOldScaledExpLiftSumBound432 (c/2) L (by positivity) hL
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

theorem actualOldHistoryContourScalarL10Summable432
    (s:ActualSmoothOccupiedStep)(C c a:ℝ)(hc:0<c)
    (haw:a*(s.L:ℝ)≤c/(2*(s.L:ℝ)^2)):
    Summable(actualOldContourCorrectorScalarPrice432 s a
      (actualOldHistoryStripProfile432 (C*(s.L:ℝ)^2) (c/(s.L:ℝ)^2))):=by
  have hδ:0<c/(2*(s.L:ℝ)^2):=by positivity
  exact (actualOldContourFourierStripScalar432 s a (C*(s.L:ℝ)^2) (c/(s.L:ℝ)^2)
    (by linarith)).1

variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (hNM:N.val=s.L*M.val)
variable (U:Paper.GaugeField N)(cut:Paper.Lattice N)(r:(Paper.Lattice N×Fin 4)→List Read)
variable (a:ℝ)(ha:0≤a)(C c:ℝ)(hC:0≤C)(hc:0<c)
variable (haw:a*(s.L:ℝ)≤c/(2*(s.L:ℝ)^2))(ζ:ℂ)
local notation "F"=>actualOldHistoryStripProfile432 (C*(s.L:ℝ)^2) (c/(s.L:ℝ)^2)
local notation "B"=>C*Real.exp(2*c)*(2*Real.exp(c/2)/(c/2))^4*(s.L:ℝ)^10
variable (hA:∀d i j,‖actualFreeEndFourier (actualOldHistoryCellResolvent432 hs s ζ) d i j‖≤F d)
local notation "A"=>actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ U cut r a
local notation "I"=>SpinCompression N M
theorem actualOldHistoryContourDirectL14RowPrice432(i:I)(ca cb:Fin 3):
    Summable(fun d:LiftVector=>∑j:I,‖(A).coeff i j d ca cb‖*(A).weight i j d)∧
      (∑'d:LiftVector,∑j:I,‖(A).coeff i j d ca cb‖*(A).weight i j d)≤
        8*C*Real.exp(2*c)*(2*Real.exp(c/2)/(c/2))^4*(s.L:ℝ)^14:=by
  have hS:=actualOldHistoryContourScalarL10Summable432 s C c a hc haw
  have hB:=actualOldHistoryContourScalarL10Bound432 s C c a hC hc ha haw
  have h:=actualOldHistoryCorrectorCompleteRowPrice432 hs s hNM U cut r a ha ζ F
    (actualOldHistoryStripProfileNonnegative432 _ _ (by positivity)) hA B hS hB i ca cb
  refine ⟨h.1,h.2.trans ?_⟩
  have hL:1≤(s.L:ℝ):=by exact_mod_cast (show 1≤s.L from s.positive)
  have hp:1≤(s.L:ℝ)^4:=by exact one_le_pow₀ hL
  have hcard:4*(s.L:ℝ)^4+4≤8*(s.L:ℝ)^4:=by linarith
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤B)).trans_eq (by ring)

theorem actualOldHistoryContourDirectL14ColumnPrice432(j:I)(ca cb:Fin 3):
    Summable(fun d:LiftVector=>∑i:I,‖(A).coeff i j d ca cb‖*(A).weight i j d)∧
      (∑'d:LiftVector,∑i:I,‖(A).coeff i j d ca cb‖*(A).weight i j d)≤
        8*C*Real.exp(2*c)*(2*Real.exp(c/2)/(c/2))^4*(s.L:ℝ)^14:=by
  have hS:=actualOldHistoryContourScalarL10Summable432 s C c a hc haw
  have hB:=actualOldHistoryContourScalarL10Bound432 s C c a hC hc ha haw
  have h:=actualOldHistoryCorrectorCompleteColumnPrice432 hs s hNM U cut r a ha ζ F
    (actualOldHistoryStripProfileNonnegative432 _ _ (by positivity)) hA B hS hB j ca cb
  refine ⟨h.1,h.2.trans ?_⟩
  have hL:1≤(s.L:ℝ):=by exact_mod_cast (show 1≤s.L from s.positive)
  have hcard:4*(s.L:ℝ)^4+4≤8*(s.L:ℝ)^4:=by nlinarith
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤B)).trans_eq (by ring)

end
end Step17Source.Occupied.Marked
