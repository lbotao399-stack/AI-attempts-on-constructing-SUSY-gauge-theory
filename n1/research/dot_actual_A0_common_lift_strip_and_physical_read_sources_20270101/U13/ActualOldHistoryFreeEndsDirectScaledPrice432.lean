import ActualOldHistoryFourierPhysicalCompletePrice432

/-! Actual free-end weighted path price at scaled distance.
Given the original pointwise Fourier coefficient strip with
C/(L^(i+1) sqrt L), fine-unit a L≤σ/2, the scalar price
is explicit and the true physical incidence gives
L^(-3/2-i) or L^(5/2-i), without a period factor.
The actual undifferentiated bank uses i=0; any i>0 is
conditional on its literal displayed coefficient estimate,
not an inferred differentiated bank identity. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section

def actualOldFreeEndStripConstant432(σ:ℝ):ℝ:=
  Real.exp σ*((1+Real.exp (-(σ/2)))/(1-Real.exp (-(σ/2))))^4

def actualOldFreeEndAmplitude432(s:ActualSmoothOccupiedStep)(C:ℝ)(i:ℕ):ℝ:=
  C/((s.L:ℝ)^(i+1)*Real.sqrt s.L)

theorem actualOldHistoryFreeEndsScalarScaledBound432
    (s:ActualSmoothOccupiedStep)(C σ a:ℝ)(i:ℕ)(hC:0≤C)(hσ:0<σ)
    (ha:0≤a)(haw:a*(s.L:ℝ)≤σ/2):
    (∑'d,actualOldFreeEndWeightedScalarPrice432 s a
      (actualOldHistoryStripProfile432 (actualOldFreeEndAmplitude432 s C i) σ) d)≤
    actualOldFreeEndAmplitude432 s C i*actualOldFreeEndStripConstant432 σ:=by
  let C0:=actualOldFreeEndAmplitude432 s C i
  let w:=a*(s.L:ℝ)
  have hC0:0≤C0:=by unfold C0 actualOldFreeEndAmplitude432;positivity
  have hgap:0<σ-w:=by dsimp [w];linarith
  have hrate:σ/2≤σ-w:=by dsimp [w];linarith
  let F:=actualOldFreeEndWeightedScalarPrice432 s a (actualOldHistoryStripProfile432 C0 σ)
  let D:=fun d:LiftVector=>(C0*Real.exp σ)*Real.exp (-(σ/2)*(actualOldLiftNormOne432 d:ℝ))
  have hF:∀d,F d=actualOldLiftWeightedExponential432 C0 σ w 2 d:=by intro d;rfl
  have hS:Summable F:=(actualOldFreeEndFourierStripScalar432 s a C0 σ hgap).1
  have hD:Summable D:=(actualOldLiftExpGeometricSummable432 (σ/2) (by positivity)).mul_left _
  have hle:∀d,F d≤D d:=by
    intro d
    rw [hF,actualOldLiftWeightedExponentialEq432]
    unfold D
    apply mul_le_mul
    · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show w*2≤σ by dsimp [w];linarith)) hC0
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrate) (by positivity))
    · positivity
    · positivity
  calc
    _≤∑'d,D d:=hS.tsum_le_tsum hle hD
    _=_:=by unfold D actualOldFreeEndStripConstant432;rw [tsum_mul_left,actualOldLiftExpGeometricSum432 _ (by positivity)];ring

theorem actualOldHistoryFreeEndsScalarScaledSummable432
    (s:ActualSmoothOccupiedStep)(C σ a:ℝ)(i:ℕ)(hσ:0<σ)
    (haw:a*(s.L:ℝ)≤σ/2):
    Summable(actualOldFreeEndWeightedScalarPrice432 s a
      (actualOldHistoryStripProfile432 (actualOldFreeEndAmplitude432 s C i) σ)):=
  (actualOldFreeEndFourierStripScalar432 s a (actualOldFreeEndAmplitude432 s C i) σ (by linarith)).1

theorem actualOldFreeEndFineEndpointScale432(s:ActualSmoothOccupiedStep)(C:ℝ)(i:ℕ):
    (4*(s.L:ℝ)^4)*actualOldFreeEndAmplitude432 s C i=
      4*C*(s.L:ℝ)^2*Real.sqrt s.L/(s.L:ℝ)^i:=by
  have hL:0<(s.L:ℝ):=by exact_mod_cast s.positive
  have hs:Real.sqrt (s.L:ℝ)≠0:=ne_of_gt (Real.sqrt_pos.2 hL)
  unfold actualOldFreeEndAmplitude432
  rw [pow_succ]
  field_simp [hL.ne',hs]
  nlinarith [Real.sq_sqrt hL.le]

variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (hNM:N.val=s.L*M.val)
variable (U:Paper.GaugeField N)(cut:Paper.Lattice N)(r:(Paper.Lattice N×Fin 4)→List Read)
variable (a:ℝ)(ha:0≤a)(C σ:ℝ)(i:ℕ)(hC:0≤C)(hσ:0<σ)
variable (haw:a*(s.L:ℝ)≤σ/2)
local notation "F"=>actualOldHistoryStripProfile432 (actualOldFreeEndAmplitude432 s C i) σ
local notation "B"=>actualOldFreeEndAmplitude432 s C i*actualOldFreeEndStripConstant432 σ
variable (hEp:∀d j k,‖actualFreeEndFourier (actualOldHistoryCellEp432 hs s) d j k‖≤F d)
variable (hEh:∀d j k,‖actualFreeEndFourier (actualOldHistoryCellEh432 hs s) d j k‖≤F d)
local notation "Ep"=>actualOldHistoryFreeParticleEndBank432 (M:=M) hs s U cut r a
local notation "Eh"=>actualOldHistoryFreeHoleEndBank432 (M:=M) hs s U cut r a
theorem actualOldHistoryFreeParticleDirectScaledRowPrice432(j:SpinSite M)(ca cb:Fin 3):
    Summable(fun d:LiftVector=>∑k:SpinSite N,‖(Ep).coeff j k d ca cb‖*(Ep).weight j k d)∧
      (∑'d:LiftVector,∑k:SpinSite N,‖(Ep).coeff j k d ca cb‖*(Ep).weight j k d)≤
        4*C*(s.L:ℝ)^2*Real.sqrt s.L/(s.L:ℝ)^i*actualOldFreeEndStripConstant432 σ:=by
  have hS:=actualOldHistoryFreeEndsScalarScaledSummable432 s C σ a i hσ haw
  have hB:=actualOldHistoryFreeEndsScalarScaledBound432 s C σ a i hC hσ ha haw
  have hh:=actualOldHistoryFreeParticleRowPrice432 hs s U cut r a ha F
    (actualOldHistoryStripProfileNonnegative432 _ _ (by unfold actualOldFreeEndAmplitude432;positivity))
    hEp B hS hB j ca cb
  refine ⟨hh.1,hh.2.trans_eq ?_⟩
  rw [←mul_assoc,actualOldFreeEndFineEndpointScale432]

theorem actualOldHistoryFreeParticleDirectScaledColumnPrice432(k:SpinSite N)(ca cb:Fin 3):
    Summable(fun d:LiftVector=>∑j:SpinSite M,‖(Ep).coeff j k d ca cb‖*(Ep).weight j k d)∧
      (∑'d:LiftVector,∑j:SpinSite M,‖(Ep).coeff j k d ca cb‖*(Ep).weight j k d)≤
        4*B:=by
  have hS:=actualOldHistoryFreeEndsScalarScaledSummable432 s C σ a i hσ haw
  have hB:=actualOldHistoryFreeEndsScalarScaledBound432 s C σ a i hC hσ ha haw
  have hh:=actualOldHistoryFreeParticleColumnPrice432 hs s hNM U cut r a ha F
    (actualOldHistoryStripProfileNonnegative432 _ _ (by unfold actualOldFreeEndAmplitude432;positivity))
    hEp B hS hB k ca cb
  exact hh

theorem actualOldHistoryFreeHoleDirectScaledRowPrice432(j:SpinSite N)(ca cb:Fin 3):
    Summable(fun d:LiftVector=>∑k:SpinSite M,‖(Eh).coeff j k d ca cb‖*(Eh).weight j k d)∧
      (∑'d:LiftVector,∑k:SpinSite M,‖(Eh).coeff j k d ca cb‖*(Eh).weight j k d)≤
        4*B:=by
  have hS:=actualOldHistoryFreeEndsScalarScaledSummable432 s C σ a i hσ haw
  have hB:=actualOldHistoryFreeEndsScalarScaledBound432 s C σ a i hC hσ ha haw
  have hh:=actualOldHistoryFreeHoleRowPrice432 hs s hNM U cut r a ha F
    (actualOldHistoryStripProfileNonnegative432 _ _ (by unfold actualOldFreeEndAmplitude432;positivity))
    hEh B hS hB j ca cb
  exact hh

theorem actualOldHistoryFreeHoleDirectScaledColumnPrice432(k:SpinSite M)(ca cb:Fin 3):
    Summable(fun d:LiftVector=>∑j:SpinSite N,‖(Eh).coeff j k d ca cb‖*(Eh).weight j k d)∧
      (∑'d:LiftVector,∑j:SpinSite N,‖(Eh).coeff j k d ca cb‖*(Eh).weight j k d)≤
        4*C*(s.L:ℝ)^2*Real.sqrt s.L/(s.L:ℝ)^i*actualOldFreeEndStripConstant432 σ:=by
  have hS:=actualOldHistoryFreeEndsScalarScaledSummable432 s C σ a i hσ haw
  have hB:=actualOldHistoryFreeEndsScalarScaledBound432 s C σ a i hC hσ ha haw
  have hh:=actualOldHistoryFreeHoleColumnPrice432 hs s U cut r a ha F
    (actualOldHistoryStripProfileNonnegative432 _ _ (by unfold actualOldFreeEndAmplitude432;positivity))
    hEh B hS hB k ca cb
  refine ⟨hh.1,hh.2.trans_eq ?_⟩
  rw [←mul_assoc,actualOldFreeEndFineEndpointScale432]

end
end Step17Source.Occupied.Marked
