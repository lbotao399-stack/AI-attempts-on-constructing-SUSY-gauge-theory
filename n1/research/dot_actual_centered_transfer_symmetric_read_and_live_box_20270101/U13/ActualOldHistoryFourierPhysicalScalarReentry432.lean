import ActualOldFourierLiftWeightedScalarBudget432
import ActualOldHistoryFreeEndCompleteRowColumnPrice432

/-! Exact substitution of the actual scalar strip profile
into the two physical weighted path banks. The independent
hS/hB scalar premises of the original physical row/column
price theorem are now supplied by the actual Fourier
geometric sum. No assertion of the analytic strip itself.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
noncomputable section

def actualOldHistoryStripProfile432(C σ:ℝ)(d:LiftVector):ℝ:=
  C*Real.exp (-σ*(actualOldLiftNormOne432 d:ℝ))

theorem actualOldHistoryStripProfileNonnegative432(C σ:ℝ)(hC:0≤C)(d:LiftVector):
    0≤actualOldHistoryStripProfile432 C σ d:=
  mul_nonneg hC (Real.exp_pos _).le

def actualOldHistoryStripScalarSum432(C σ w b:ℝ):ℝ:=
  C*Real.exp(w*b)*((1+Real.exp(-(σ-w)))/(1-Real.exp(-(σ-w))))^4

theorem actualOldContourFourierStripScalar432
    (s:ActualSmoothOccupiedStep)(a C σ:ℝ)(hσ:0<σ-a*s.L):
    Summable(actualOldContourCorrectorScalarPrice432 s a
      (actualOldHistoryStripProfile432 C σ)) ∧
    (∑'d,actualOldContourCorrectorScalarPrice432 s a
      (actualOldHistoryStripProfile432 C σ) d)=
    actualOldHistoryStripScalarSum432 C σ (a*s.L) 4:=by
  have h:actualOldContourCorrectorScalarPrice432 s a
      (actualOldHistoryStripProfile432 C σ)=
      actualOldLiftWeightedExponential432 C σ (a*s.L) 4:=by
    funext d
    rfl
  rw [h]
  exact ⟨actualOldLiftWeightedExponentialSummable432 C σ (a*s.L) 4 hσ,
    actualOldLiftWeightedExponentialSum432 C σ (a*s.L) 4 hσ⟩

theorem actualOldFreeEndFourierStripScalar432
    (s:ActualSmoothOccupiedStep)(a C σ:ℝ)(hσ:0<σ-a*s.L):
    Summable(actualOldFreeEndWeightedScalarPrice432 s a
      (actualOldHistoryStripProfile432 C σ)) ∧
    (∑'d,actualOldFreeEndWeightedScalarPrice432 s a
      (actualOldHistoryStripProfile432 C σ) d)=
    actualOldHistoryStripScalarSum432 C σ (a*s.L) 2:=by
  have h:actualOldFreeEndWeightedScalarPrice432 s a
      (actualOldHistoryStripProfile432 C σ)=
      actualOldLiftWeightedExponential432 C σ (a*s.L) 2:=by
    funext d
    rfl
  rw [h]
  exact ⟨actualOldLiftWeightedExponentialSummable432 C σ (a*s.L) 2 hσ,
    actualOldLiftWeightedExponentialSum432 C σ (a*s.L) 2 hσ⟩

end
end Step17Source.Occupied.Marked
