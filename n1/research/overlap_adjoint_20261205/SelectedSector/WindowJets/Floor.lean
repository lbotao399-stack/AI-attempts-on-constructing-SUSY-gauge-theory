import WindowJets.Residual

/-! Positivity costs only the order zero inverse estimate, independently of the order through which the marked comparison is made. -/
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


include h in
theorem Family.ground : Family 0 u t D d ρ m M P U L := by
  refine ⟨h.spec,h.positive,h.lower,h.upper,h.ht,h.lt,h.hd,h.price,fun i j => ?_⟩
  exact base ((h.jets i j).plain.1.of_le (by simp))
    (cost (f := fun w => U w i j) (h.jets i j).plain)

def ceiling (σ r P B : ℝ) := B + discrepancy σ r P B

include h l in
theorem Family.floor
    (ok : discrepancy σ r P (mass ρ m M P Q) ≤ 1/(2*M)) :
    (actualSymCovariance (U u) O - (1/(2*M):ℝ) • (1 : Matrix G G ℝ)).PosSemidef ∧
    (ceiling σ r P (mass ρ m M P Q) • (1 : Matrix G G ℝ) -
      actualSymCovariance (U u) O).PosSemidef := by
  have a := h.ground
  obtain ⟨hn,hr,hc⟩ := (a.inverse_control O l).caps h.spec.geometry l.pos.le
  obtain ⟨he,er,ec⟩ := (a.defect_control O l).caps h.spec.geometry l.pos.le
  exact actualCovarianceFullBounds _ m M (mass ρ m M P Q) _ h.spec.gap h.spec.high
    hn he h.lower h.upper O hr hc er ec ok

omit [Fintype I] in
include h l in
theorem Family.restrict (e : I ↪ G)
    (ok : discrepancy σ r P (mass ρ m M P Q) ≤ 1/(2*M)) :
    let C := actualWindow (actualSymCovariance (U u) O) e
    C.PosDef ∧ (C - (1/(2*M):ℝ) • (1 : Matrix I I ℝ)).PosSemidef ∧
      (ceiling σ r P (mass ρ m M P Q) • (1 : Matrix I I ℝ) - C).PosSemidef := by
  have b := h.floor O l ok
  have a := actualPrincipalBounds _ e _ _ b.1 b.2
  have hm := h.spec.gap.trans h.spec.high
  exact ⟨actualPositiveFromFloor _ _ (by positivity) a.1,a⟩

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Family.ground
#print axioms XuGap.WindowJets.ceiling
#print axioms XuGap.WindowJets.Family.floor
#print axioms XuGap.WindowJets.Family.restrict
