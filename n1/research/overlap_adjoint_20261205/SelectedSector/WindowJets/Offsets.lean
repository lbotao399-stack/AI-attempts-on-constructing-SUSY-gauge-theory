import WindowJets.Supply
import HeldChart.Variation

/-! Each color triple of the actual selected mean supplies a held displacement. The factor t at every order is kept outside the growth bound. -/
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


variable {X : Type} (order : X × Fin 3 ≃ I)

def offsets (W : Windows I G) (V : E → Rows G F) (order : X × Fin 3 ≃ I)
    (w : E) (j : X) (i : Fin 3) := W.mean (V w) (order (j,i))

omit [Fintype I] [DecidableEq I] in
include b p g hp hm le lower l same pg in
theorem mean_price (j : X) :
    priced K u (K*(D+D)+(D+D)) (t*(budget K ρ m (1+N*H) (1+N*H) Q*(N*T)))
      (fun w => offsets W V order w j) := by
  have h := p.family W b g hp hm le lower pg
  have nn := (window_prices h O l).1.cost
  have ht := p.ht
  have hn := b.hc
  have hf := p.hf
  have hd := p.hd
  refine coordinates (fun i => ?_) (by positivity) (by positivity)
  simp only [offsets,read_mean W O same]
  exact h.mean O l (fun w => fullSelectedSource W (V w)) (add_nonneg hd hd)
    (mul_nonneg hn hf) (p.source W b g hp.le) (W.loc (order (j,i)))

theorem velocity {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E → Y}
    (ht : 0 < t) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (q : priced K u D (t*B) z) :
    ∀ᶠ w in 𝓝 u, HeldChart.speed K w t ((D+1)*(B+1)) z := by
  have lt : t*B < t*(B+1) := mul_lt_mul_of_pos_left (lt_add_one _) ht
  filter_upwards [nearby q hd (by positivity) lt] with w hw
  refine ⟨hw.1,fun i lo hi => (hw.2 i hi).trans ?_⟩
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (le_add_of_nonneg_left hb) (show i ≠ 0 by omega)) (by positivity)) ht.le

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.offsets
#print axioms XuGap.WindowJets.mean_price
#print axioms XuGap.WindowJets.velocity
