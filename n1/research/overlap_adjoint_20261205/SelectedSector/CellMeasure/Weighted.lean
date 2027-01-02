import CellMeasure.Integrated

/-! Optimize the word first and integrate the resulting spectral product. Every row price may be verified only where the original gauge density is nonzero. -/
namespace XuGap.CellMeasure
noncomputable section
open scoped BigOperators

section
open Matrix MeasureTheory Filter ActualFiniteSU2OverlapU01 ActualU2GaugeMass
open scoped Matrix Matrix.Norms.L2Operator
open PairedCells (cell component count)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
variable {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
    (hκ : ∀ c, MeasurableSet {x | κ x = c})
variable {k : ℕ} (F : Config n → Fin k → Slot n → ℂ)
    (b : ∀ i j, Measurable (fun A => F A i j))
local notation "law" => linkMeasure n
variable [Fintype ι] (even : Even n)
    (s : Finset (Fin k)) (B : Fin k → ℝ)
    (bound : ∀ A, gaugeDensity β A ≠ 0 → ∀ z : ℝ, 0 < z → ∀ i,
      OrderedBound.length (F A i ᵥ* ModeProduct.changeBasis (overlap A) z)
        ≤ (ite (i ∈ s) z⁻¹ 1) * B i)
local notation "V" => fun A : Config n => variation β A κ F
local notation "C" => count k * ∏ i, B i
local notation "G" => fun A : Config n => ModeProduct.density β A s.card
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ d H : Config n → Y → ℝ} (L : PathMaximum.Law μ ρ d H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ x ∈ E, t ≤ H x.1 x.2)
local notation "joint" => Measure.prod (linkMeasure n) μ

include even bound

theorem optimized : V U ≤ G U * C := by
  dsimp only
  rw [factor,ModeProduct.density,mul_assoc]
  by_cases g : gaugeDensity β U = 0
  · simp [g]
  exact mul_le_mul_of_nonneg_left
    (PairedCells.optimized β U g even κ (F U) s B (bound U g))
    (gauge_density_nonnegative β U)

include hκ b

theorem price (S : Set (Config n)) :
    (∫ A in S, V A ∂law) ≤ (∫ A in S, G A ∂law) * C := by
  rw [← integral_mul_const]
  exact restricted β κ hκ F b _ ((ModeProduct.integrable β _).mul_const _)
    (fun A => optimized β A κ F even s B bound) S

include L hE forced in
theorem path :
    (∫ x in E, ρ x.1 x.2 * V x.1 ∂joint) ≤ Real.exp (-t) * ((∫ A, G A ∂law) * C) := by
  rw [← integral_mul_const]
  exact crossing β κ hκ F b _ ((ModeProduct.integrable β _).mul_const _)
    (fun A => optimized β A κ F even s B bound) L E hE forced

end

/-! All spectral assignments of a physical request, with any joint grouping of equal Gram eigenvalues. At most k original gluino rows are unrestricted. -/
section
open Matrix MeasureTheory Filter ActualFiniteSU2OverlapU01 ActualU2GaugeMass ActualU2GWAlgebra
open scoped Matrix Matrix.Norms.L2Operator
open PairedCells (count)
open OrderedBound (length)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n)
variable {ι : Type} [DecidableEq ι] [Fintype ι] (κ : ℝ → ι)
    (hκ : ∀ c, MeasurableSet {x | κ x = c})
local notation "law" => linkMeasure n
local notation "base" => Complex.re (denominator (n:=n) β masslessTuning)
variable (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩)
    (r : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
    (B : Fin q.degree → ℝ)
    (s : Finset (Fin q.degree))
    (b : ∀ U i, i ∈ s → ∃ f : Slot n → ℂ,
      q.rows U i = smearedGluinoRow a f ∧ a^2 * length f ≤ B i)
    (e : ∀ U i, i ∉ s → ∃ f : Slot n → ℂ,
      q.rows U i = equationRow a masslessTuning U f ∧ a * Real.sqrt a * length f ≤ B i)
local notation "price" => fun i => (ite (i ∈ s) (Real.sqrt a) 1) * B i
variable (k : ℕ) (hk : s.card ≤ k)
local notation "V" => fun A : Config n => variation β A κ (ActualU1FiniteSourceRequest.rows q)
local notation "G" => fun A : Config n => CappedModes.density β A (Real.sqrt a) k
local notation "M" => CappedModes.total (n:=n) β (Real.sqrt a) k
local notation "R" => count (ActualU1FiniteSourceRequest.degree q) * ∏ i, B i
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ d H : Config n → Y → ℝ} (L : PathMaximum.Law μ ρ d H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ x ∈ E, t ≤ H x.1 x.2)
local notation "joint" => Measure.prod (linkMeasure n) μ

include b e hk

theorem domination : V U ≤ G U * R := by
  have w : V U ≤ ModeProduct.density β U s.card * (count q.degree * ∏ i, price i) := by
    dsimp only
    rw [factor,ModeProduct.density,mul_assoc]
    by_cases z : gaugeDensity β U = 0
    · simp [z]
    refine mul_le_mul_of_nonneg_left (PairedCells.mixed β U z even κ (q.rows U) s price
      (BalancedMass.gluino_bound β U lo even a ha hβ q B s b) ?_)
      (gauge_density_nonnegative β U)
    intro i d
    obtain ⟨f,u,c⟩ := BalancedMass.equation_bound β U lo even a ha hβ q B s e i d
    refine ⟨fun j => ((a*Real.sqrt a:ℝ):ℂ) * f j,?_,?_⟩
    · rw [u]
      change _ = ((((a*Real.sqrt a:ℝ):ℂ) • f) ᵥ* overlap U)
      rw [smul_vecMul]
      unfold equationRow
      rw [massive_zero]
      rfl
    · rwa [OrderedBound.scalar,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have y := BalancedMass.product_price β lo even a ha hβ q B s
  rw [div_eq_iff (pow_pos (Real.sqrt_pos.mpr ha) _).ne',mul_comm] at y
  rw [y,mul_left_comm (count q.degree),← mul_assoc,ModeProduct.density,
    mul_assoc (gaugeDensity β U)] at w
  exact w.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (CappedModes.slot _ _ _ _ hk) (gauge_density_nonnegative β U))
    (mul_nonneg (PairedCells.count_nonneg _)
      (CappedModes.row_product β lo even a ha hβ q B s b e)))

include hκ r ha₁

theorem physical : (∫ A, V A ∂law) ≤ M * R := by
  rw [CappedModes.total,← integral_mul_const]
  exact absolute β κ hκ q.rows (fun i => (r i).1) _
    ((CappedModes.integrable β _ (Real.sqrt_pos.mpr ha) (by simpa using Real.sqrt_le_sqrt ha₁) k).mul_const _)
    (fun A => domination β A lo even κ a ha hβ q B s b e k hk)

include L hE forced in
theorem forcing :
    (∫ x in E, ρ x.1 x.2 * V x.1 ∂joint) ≤ Real.exp (-t) * (M * R) := by
  rw [CappedModes.total,← integral_mul_const]
  exact crossing β κ hκ q.rows (fun i => (r i).1) _
    ((CappedModes.integrable β _ (Real.sqrt_pos.mpr ha) (by simpa using Real.sqrt_le_sqrt ha₁) k).mul_const _)
    (fun A => domination β A lo even κ a ha hβ q B s b e k hk) L E hE forced

end

/-! Joint restrictions or bounded complex phases may depend on the complete assignment and the gauge field. The same integral dominates their absolute values. -/
section
open Matrix MeasureTheory Filter ActualFiniteSU2OverlapU01 ActualU2GaugeMass
open scoped Matrix Matrix.Norms.L2Operator
open PairedCells (cell component count)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
variable {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
    (hκ : ∀ c, MeasurableSet {x | κ x = c})
variable {k : ℕ} (F : Config n → Fin k → Slot n → ℂ)
    (b : ∀ i j, Measurable (fun A => F A i j))
local notation "law" => linkMeasure n
variable [Fintype ι]
local notation "V" => fun A : Config n => variation β A κ F
variable (G : Config n → ℝ) (iG : Integrable G (linkMeasure n))
    (dom : ∀ A, variation β A κ F ≤ G A)
variable (z : Config n → (Fin k → ι) → ℂ)
    (m : ∀ f, Measurable (fun A => z A f)) (c : ∀ A f, ‖z A f‖ ≤ 1)
local notation "Z" => fun A : Config n => ∑ f, z A f * source β A κ F f

include c in
theorem comparison : ‖Z U‖ ≤ V U := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun f _ => ?_))
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (c U f)

include hκ b iG dom m c

theorem weighted : Integrable Z law := by
  refine iG.mono' (Finset.measurable_fun_sum _ (fun f _ =>
    (m f).mul (borel β κ hκ F b f))).aestronglyMeasurable ?_
  exact Eventually.of_forall (fun A => (comparison β A κ F z c).trans (dom A))

theorem tested (S : Set (Config n)) :
    (∫ A in S, ‖Z A‖ ∂law) ≤ ∫ A in S, G A ∂law :=
  integral_mono (weighted β κ hκ F b G iG dom z m c).norm.integrableOn iG.integrableOn
    (fun A => (comparison β A κ F z c).trans (dom A))

theorem integral (S : Set (Config n)) :
    ‖∫ A in S, Z A ∂law‖ ≤ ∫ A in S, G A ∂law :=
  (norm_integral_le_integral_norm _).trans (tested β κ hκ F b G iG dom z m c S)

end

end
end XuGap.CellMeasure
#print axioms XuGap.CellMeasure.optimized
#print axioms XuGap.CellMeasure.price
#print axioms XuGap.CellMeasure.path
#print axioms XuGap.CellMeasure.domination
#print axioms XuGap.CellMeasure.physical
#print axioms XuGap.CellMeasure.forcing
#print axioms XuGap.CellMeasure.comparison
#print axioms XuGap.CellMeasure.weighted
#print axioms XuGap.CellMeasure.tested
#print axioms XuGap.CellMeasure.integral
