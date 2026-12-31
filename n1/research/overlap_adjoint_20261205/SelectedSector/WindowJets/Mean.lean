import WindowJets.Transport

/-! The physical mean uses the transpose of the unsymmetrized columns. Its residual contains the transpose error, not the covariance error. -/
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


open WickJets
variable (z : E → G → ℝ) {T : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ T)
    (s : ∀ i, priced K u B (t*T) (fun w => z w i))

include h l in
theorem Family.columns :
    Control K u t (K*D) d σ (budget K ρ m M P Q) (fun w => actualRtilde (U w) O 0) :=
  ⟨_,(window_prices h O l).1.shrink h.spec.geometry (by linarith [l.pos]),
    fun i j => h.unshifted O j i⟩

include h l hb hc s in
theorem Family.mean (i : G) :
    priced K u (K*D+B) (t*(budget K ρ m M P Q*T)) (fun w => center U O z w i) := by
  have g := h.spec.geometry
  exact negative (((h.columns O l).flip g).vector z g l.pos.le
    (mul_nonneg (Nat.cast_nonneg _) h.hd) hb hc h.ht s i)

include h l hb hc s in
theorem Family.mean_residual (i : G) :
    priced K u (D+(K*D+(D+K*D))+B) (t*((P*discrepancy σ r P (budget K ρ m M P Q))*T))
      (fun w => (U w *ᵥ center U O z w + z w) i) := by
  have g := h.spec.geometry
  have a := (h.gram_control O l).times (h.reverse_error O l) g l.pos.le
  have hd := h.hd
  simp only [center,mean_eq O (h.positive _)]
  exact negative (a.vector z g l.pos.le (by positivity) hb hc h.ht s i)

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Family.columns
#print axioms XuGap.WindowJets.Family.mean
#print axioms XuGap.WindowJets.Family.mean_residual
