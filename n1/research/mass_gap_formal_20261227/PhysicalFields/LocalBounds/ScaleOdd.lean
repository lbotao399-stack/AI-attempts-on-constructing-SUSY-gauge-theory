import LocalBounds.ScaleBox
import LocalBounds.ScaleCharge
import LocalBounds.UnitTransfer
import LocalBounds.LinearGrowth

/-!
# A single constant for all scaled odd words

The numerical data are fixed before the word, its scaling exponent,
and the physical separation. Locality and the boost law are those of
the physical word. They are transported, together with the test,
through the same change of units.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}

open UniformGradient

variable {w : Momentum} {r e Δ M : ℝ} {N : ℕ} {P : ℕ → Ops D}

theorem Compose.unit_test_word (m : Motion s) (h : wholeBounds s P M N)
    (hr : 0 < r) (he : 0 < e) (Δ : ℝ) (f : CompactTransfer) :
    ‖operatorTest (unitMotion m hr) e (dilate f r⁻¹ (inv_ne_zero hr.ne'))
      (wordValue (unitSector s hr) (scaleWord r Δ P) e)‖ =
      r^Δ * ‖operatorTest m (e/r) f (wordValue s P (e/r))‖ := by
  rw [scale_value hr he Δ h,map_smul,unit_operator,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le Δ)]

include unit mul strong motion in
theorem Compose.scale_odd (loc : F.Local g pos t) (hn : ‖n‖ = 1) (j : ℝ)
    (hv : v ≠ 0) (hw : ‖w‖ ≤ 1) (f : CompactTransfer) (N : ℕ) (M R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (r : ℝ) (hr : 0 < r) (Δ : ℝ) (P : ℕ → Ops D) {N₀ : ℕ} {M₀ : ℝ},
      wholeBounds s P M₀ N₀ → wholeBounds (unitSector s hr) (scaleWord r Δ P) M N →
      (∀ i, LinePoly F g pos (diamond 0 (r*R)) true (P i)) →
      wordBoost T n j P → ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      r^Δ * ‖operatorTest m (e/r) (undo hv w (atScale f (e/r) ρ)) (wordValue s P (e/r))‖ ≤
        K * (‖packetWeight j e‖ * e) * (ρ * Real.sqrt ρ) := by
  obtain ⟨A,C,hA,hC,hf⟩ := unit_cover hv hw f hn
  let D₁ := unitBoxCost N M (R+outerTime.rOut) outerTime spatialKernel
  have hD : 0 ≤ D₁ := by unfold D₁ unitBoxCost oddConstant; positivity
  have hk := kernel_nonneg f
  have hu := kernel_nonneg (rootMultiplier hv w)
  refine ⟨kernelNorm f * kernelNorm (rootMultiplier hv w) * D₁ * (C * Real.sqrt C),
    by positivity,?_⟩
  intro r hr Δ P N₀ M₀ h hs hp wt e he ρ hρ
  have hd := boost_widths_pos he.1 (mul_pos hC hρ)
  have wl : wordBoost T n j (scaleWord r Δ P) := scale_boost T wt _
  have bd := local_boost_box (unitGenerators g hr) (unit_positive s hr pos)
    T unit mul strong (scale_motion T motion hr) hs (R:=R)
    (fun i => scale_locality g pos loc hr (.scale _ (hp i))) hn
    (word_weight T (unitMotion m hr) hs wl) e he A hA _ hd 0
  rw [← unit_test_word m h hr he.1 Δ,wordValue,limit_point_value (unitMotion m hr) hs he.1]
  refine (covered_test _ _ _ hd (hf r hr e he ρ hρ)).trans ?_
  rw [kernel_dilation]
  refine (mul_le_mul (undo_cost hv hw f (e/r) ρ) bd
    (norm_nonneg _) (mul_nonneg hk hu)).trans_eq ?_
  have vol := boost_volume he.1 hC hρ
  dsimp only at vol
  rw [vol]
  unfold D₁
  ring

#print axioms XuGap.Compose.unit_test_word
#print axioms XuGap.Compose.scale_odd
end XuGap
