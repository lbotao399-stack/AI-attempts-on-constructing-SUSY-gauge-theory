import WindowJets.Compare

/-! The precision times the symmetrized columns gives the physical residual in (10.19), with an exponentially small row and column majorant even before contraction. -/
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


theorem inverse_right (p : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp p.isUnit)

include h l in
theorem Family.gram_control : Control K u t D d σ P U :=
  ⟨_,h.price.shrink h.spec.geometry (by linarith [l.pos,l.small]),h.jets⟩

include h l in
theorem Family.residual :
    Control K u t (D+(K*D+(D+K*D))) d σ (P*discrepancy σ r P (budget K ρ m M P Q))
      (fun w => U w * actualSymCovariance (U w) O - 1) := by
  have a := (h.gram_control O l).times (h.difference O l) h.spec.geometry l.pos.le
  simpa only [Matrix.mul_sub,inverse_right (h.positive _)] using a

include h l in
theorem Family.reverse_error :
    Control K u t (K*D+(D+K*D)) d σ (discrepancy σ r P (budget K ρ m M P Q))
      (fun w => (actualRtilde (U w) O 0)ᵀ - (U w)⁻¹) := by
  have p := (h.inverse_control O l).times (h.defect_control O l) h.spec.geometry l.pos.le
  have s (w : E) : ((U w)⁻¹)ᵀ = (U w)⁻¹ := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using (h.positive w).inv.1
  simpa only [discrepancy,actualWindowErrorIdentity _ (h.positive _) O,Matrix.transpose_sub,s] using
    p.flip h.spec.geometry

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.inverse_right
#print axioms XuGap.WindowJets.Family.gram_control
#print axioms XuGap.WindowJets.Family.residual
#print axioms XuGap.WindowJets.Family.reverse_error
