import ActualOldHistoryFourierPhysicalScalarReentry432

/-! Direct actual physical row/column bounds from the
original scalar Fourier pointwise strip receipt. The explicit
signed-lift sum supplies summability and its value, rather
than a second caller estimate. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (hNM:N.val=s.L*M.val)
variable (U:Paper.GaugeField N)(cut:Paper.Lattice N)(r:(Paper.Lattice N×Fin 4)→List Read)
variable (a:ℝ)(ha:0≤a)(C σ:ℝ)(hC:0≤C)(hσ:0<σ-a*s.L)
local notation "F"=>actualOldHistoryStripProfile432 C σ
local notation "B4"=>actualOldHistoryStripScalarSum432 C σ (a*s.L) 4
local notation "B2"=>actualOldHistoryStripScalarSum432 C σ (a*s.L) 2
section Contour
variable (ζ:ℂ)
variable (hA:∀d i j,‖actualFreeEndFourier (actualOldHistoryCellResolvent432 hs s ζ) d i j‖≤F d)
local notation "A"=>actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ U cut r a
local notation "I"=>SpinCompression N M

theorem actualOldHistoryCorrectorFourierRowPrice432(i:I)(c e:Fin 3):
    Summable(fun d:LiftVector=>∑j:I,‖(A).coeff i j d c e‖*(A).weight i j d)∧
      (∑'d:LiftVector,∑j:I,‖(A).coeff i j d c e‖*(A).weight i j d)≤
        (4*(s.L:ℝ)^4+4)*B4:=by
  have h:=actualOldContourFourierStripScalar432 s a C σ hσ
  exact actualOldHistoryCorrectorCompleteRowPrice432 hs s hNM U cut r a ha ζ F
    (actualOldHistoryStripProfileNonnegative432 C σ hC) hA B4 h.1 h.2.le i c e

theorem actualOldHistoryCorrectorFourierColumnPrice432(j:I)(c e:Fin 3):
    Summable(fun d:LiftVector=>∑i:I,‖(A).coeff i j d c e‖*(A).weight i j d)∧
      (∑'d:LiftVector,∑i:I,‖(A).coeff i j d c e‖*(A).weight i j d)≤
        (4*(s.L:ℝ)^4+4)*B4:=by
  have h:=actualOldContourFourierStripScalar432 s a C σ hσ
  exact actualOldHistoryCorrectorCompleteColumnPrice432 hs s hNM U cut r a ha ζ F
    (actualOldHistoryStripProfileNonnegative432 C σ hC) hA B4 h.1 h.2.le j c e

end Contour
section Ends
variable (hEp:∀d i j,‖actualFreeEndFourier (actualOldHistoryCellEp432 hs s) d i j‖≤F d)
variable (hEh:∀d i j,‖actualFreeEndFourier (actualOldHistoryCellEh432 hs s) d i j‖≤F d)
local notation "Ep"=>actualOldHistoryFreeParticleEndBank432 (M:=M) hs s U cut r a
local notation "Eh"=>actualOldHistoryFreeHoleEndBank432 (M:=M) hs s U cut r a

theorem actualOldHistoryFreeParticleFourierRowPrice432(i:SpinSite M)(c e:Fin 3):
    Summable(fun d:LiftVector=>∑j:SpinSite N,‖(Ep).coeff i j d c e‖*(Ep).weight i j d)∧
      (∑'d:LiftVector,∑j:SpinSite N,‖(Ep).coeff i j d c e‖*(Ep).weight i j d)≤
        (4*(s.L:ℝ)^4)*B2:=by
  have h:=actualOldFreeEndFourierStripScalar432 s a C σ hσ
  exact actualOldHistoryFreeParticleRowPrice432 hs s U cut r a ha F
    (actualOldHistoryStripProfileNonnegative432 C σ hC) hEp B2 h.1 h.2.le i c e

theorem actualOldHistoryFreeParticleFourierColumnPrice432(j:SpinSite N)(c e:Fin 3):
    Summable(fun d:LiftVector=>∑i:SpinSite M,‖(Ep).coeff i j d c e‖*(Ep).weight i j d)∧
      (∑'d:LiftVector,∑i:SpinSite M,‖(Ep).coeff i j d c e‖*(Ep).weight i j d)≤
        4*B2:=by
  have h:=actualOldFreeEndFourierStripScalar432 s a C σ hσ
  exact actualOldHistoryFreeParticleColumnPrice432 hs s hNM U cut r a ha F
    (actualOldHistoryStripProfileNonnegative432 C σ hC) hEp B2 h.1 h.2.le j c e

theorem actualOldHistoryFreeHoleFourierRowPrice432(i:SpinSite N)(c e:Fin 3):
    Summable(fun d:LiftVector=>∑j:SpinSite M,‖(Eh).coeff i j d c e‖*(Eh).weight i j d)∧
      (∑'d:LiftVector,∑j:SpinSite M,‖(Eh).coeff i j d c e‖*(Eh).weight i j d)≤
        4*B2:=by
  have h:=actualOldFreeEndFourierStripScalar432 s a C σ hσ
  exact actualOldHistoryFreeHoleRowPrice432 hs s hNM U cut r a ha F
    (actualOldHistoryStripProfileNonnegative432 C σ hC) hEh B2 h.1 h.2.le i c e

theorem actualOldHistoryFreeHoleFourierColumnPrice432(j:SpinSite M)(c e:Fin 3):
    Summable(fun d:LiftVector=>∑i:SpinSite N,‖(Eh).coeff i j d c e‖*(Eh).weight i j d)∧
      (∑'d:LiftVector,∑i:SpinSite N,‖(Eh).coeff i j d c e‖*(Eh).weight i j d)≤
        (4*(s.L:ℝ)^4)*B2:=by
  have h:=actualOldFreeEndFourierStripScalar432 s a C σ hσ
  exact actualOldHistoryFreeHoleColumnPrice432 hs s U cut r a ha F
    (actualOldHistoryStripProfileNonnegative432 C σ hC) hEh B2 h.1 h.2.le j c e

end Ends
end
end Step17Source.Occupied.Marked
