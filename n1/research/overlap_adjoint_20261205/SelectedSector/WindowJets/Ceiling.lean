import WindowJets.Supply
import KernelJets.Marginal

/-! The same floor comparison gives the required upper bound for the positive real Gaussian law in the absolute integral. No second covariance is introduced. -/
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
    {K : ℕ} {u : E} {t D : ℝ}

variable {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}

open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851 WickJets
variable {F : Type} [Fintype F] (W : Windows I G) {V : E → Rows G F}
    {J : F → G → ℝ} {a : F → G} {T H N y r : ℝ}

variable (O : NativeWindowRoster G) (same : ∀ i, O.patch (W.loc i) = W.patch i)

variable (b : Prices d ρ a J H N) (p : RowsAt K u t D V J T)
    (g : Geometry d) (hp : 0 < ρ) (hm : 0 < m) (le : m < 1+N*H)
    (lower : (fullSelectedGram W (V u)-m•(1 : Matrix G G ℝ)).PosSemidef)
    (l : Locality O d ρ m (1+N*H) (1+N*H) σ r Q)
    (ok : discrepancy σ r (1+N*H) (mass ρ m (1+N*H) (1+N*H) Q) ≤ 1/(2*(1+N*H)))

variable (pg : ∀ w, (fullSelectedGram W (V w)).PosDef)
    (hy : 0 < y)


variable {β : ℂ} {Kc : ℝ}

omit [Fintype I] in
include b p g hp hm le lower l ok same pg hy in
theorem cap (hb : 0 < β.re)
    (above : y/β.re*ceiling σ r (1+N*H) (mass ρ m (1+N*H) (1+N*H) Q) ≤ Kc) :
    (Kc • (1 : Matrix I I ℝ) - β.re⁻¹ • (y • W.cov (V u))).PosSemidef := by
  have h := p.family W b g hp hm le lower pg
  have v := h.restrict O l W.loc ok
  have k := v.2.2.smul (div_nonneg hy.le hb.le)
  rw [smul_sub,smul_smul] at k
  have change := (Matrix.PosSemidef.one (n := I) (R := ℝ)).smul (sub_nonneg.mpr above)
  have q := change.add k
  rw [sub_smul,← add_sub_assoc,sub_add_cancel,div_eq_inv_mul,← smul_smul] at q
  rw [actualSelectedCovSubmatrix W _ O same]
  exact q

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.cap
