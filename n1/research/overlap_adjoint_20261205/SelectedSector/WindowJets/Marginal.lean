import WindowJets.Precision

/-! First compress the full symmetrization, then multiply by y. The inverse entry bound applies to this exact marginal. -/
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
variable (e : I ↪ G) {y : ℝ} (hy : 0 < y)
  (ok : discrepancy σ r P (mass ρ m M P Q) ≤ 1/(2*M))

def marginal (U : E → Matrix G G ℝ) (O : NativeWindowRoster G) (e : I ↪ G)
    (y : ℝ) (w : E) := y • actualWindow (actualSymCovariance (U w) O) e

include h l hy ok in
theorem Family.precision (i j : I) :
    ‖(marginal U O e y u)⁻¹ i j‖ ≤ (y*(1/(2*M)))⁻¹ := by
  have p := h.restrict O l e ok
  have hm := h.spec.gap.trans h.spec.high
  have a := p.2.1.smul hy.le
  rw [smul_sub,smul_smul] at a
  exact inverse_entry (by positivity) (p.1.smul hy) a i j

omit [Fintype I] [DecidableEq I] in
include h l hy in
theorem Family.marginal_entry (i j : I) :
    marked K u t (K*D) (y*budget K ρ m M P Q) (fun w => marginal U O e y w i j) := by
  obtain ⟨A,p,v⟩ := h.covariance O l
  have b := (v (e i) (e j)).expand h.ht (mul_nonneg (Nat.cast_nonneg _) h.hd)
    le_rfl (p.entry h.spec.geometry l.pos.le (e i) (e j))
  exact b.scale h.ht hy.le

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.marginal
#print axioms XuGap.WindowJets.Family.precision
#print axioms XuGap.WindowJets.Family.marginal_entry
