import WindowJets.Control

/-! Weighted estimates on the covariance and its difference from the full inverse follow from the same column error. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {d : G → G → ℝ} {ρ σ m M P Q B : ℝ} {A R : Matrix G G ℝ}
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D : ℝ} {f g : E → ℝ}

variable {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}

variable (h : Family K u t D d ρ m M P U L)

variable (O : NativeWindowRoster G) {v : ℝ} (hv : 0 ≤ v)

variable {r : ℝ}

variable (l : Locality O d ρ m M P σ r Q)


include h l in
theorem Family.inverse_control :
    Control K u t (K*D) d σ (budget K ρ m M P Q) (fun w => (U w)⁻¹) :=
  ⟨_,(window_prices h O l).1.shrink h.spec.geometry (by linarith [l.pos]),h.whole⟩

include h l in
theorem Family.covariance :
    Control K u t (K*D) d σ (budget K ρ m M P Q) (fun w => actualSymCovariance (U w) O) := by
  have b := (window_prices h O l).1.shrink h.spec.geometry (show σ ≤ 2*σ by linarith [l.pos])
  have p : Control K u t (K*D) d σ (budget K ρ m M P Q) (fun w => actualRtilde (U w) O 0) :=
    ⟨_,b,fun i j => h.unshifted O j i⟩
  exact p.sym h.ht h.spec.geometry

include h l in
theorem Family.defect_control :
    Control K u t (D+K*D) d σ (loss σ r P (budget K ρ m M P Q))
      (fun w => actualDefect (U w) O 0) :=
  ⟨_,(window_prices h O l).2,h.zero O⟩

def discrepancy (σ r P B : ℝ) := B * loss σ r P B

include h l in
theorem Family.difference :
    Control K u t (K*D+(D+K*D)) d σ (discrepancy σ r P (budget K ρ m M P Q))
      (fun w => actualSymCovariance (U w) O - (U w)⁻¹) := by
  simp only [actualSymErrorIdentity _ (h.positive _) O]
  exact ((h.inverse_control O l).times (h.defect_control O l) h.spec.geometry
    l.pos.le).sym h.ht h.spec.geometry

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Family.inverse_control
#print axioms XuGap.WindowJets.Family.covariance
#print axioms XuGap.WindowJets.Family.defect_control
#print axioms XuGap.WindowJets.discrepancy
#print axioms XuGap.WindowJets.Family.difference
