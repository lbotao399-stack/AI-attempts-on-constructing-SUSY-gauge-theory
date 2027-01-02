import HeightLabels.Measure

/-! Realize a bounded or unbounded joint multiplier on the massless ordered word before integration. Include the original gauge factor in the complex value and the absolute variation. -/
namespace XuGap.HeightLabels
noncomputable section
open scoped BigOperators

section
open Matrix MeasureTheory Filter Topology ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
open PairedCells (component cell)
open SharpVariation (separates mesh)
variable {n : ℕ} [NeZero n] (U : Config n)
    {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
    (h : separates U κ)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "L" => star (overlap U) * overlap U
open ActualU2GaugeMass
variable (β : ℝ) {k : ℕ} (F : Config n → Fin k → Slot n → ℂ)
    (p : ∀ i j, Measurable (fun A => F A i j))
    (w : Config n → (Fin k → ℝ) → ℂ)
    (b : Measurable (fun y : Config n × (Fin k → ℝ) => w y.1 y.2))
local notation "u" => fun (x : Fin k → ℝ) (y : ℂ) => w U x * y
local notation "a₀" => gaugeDensity β U

def joint : ℂ := (a₀:ℂ) * sharp U (F U) u
def mass : ℝ := a₀ * sharp U (F U) (fun x y => ‖w U x * y‖)

include p b

theorem joint_measurable : Measurable (fun A => joint A β F w) := by
  refine (Complex.measurable_ofReal.comp
    (ActualU1GaugeContinuityU01.gaugeDensity_continuous β).measurable).mul
      (measurable F p (fun A x y => w A x * y) (by simp) ?_)
  exact (b.comp (measurable_fst.prodMk measurable_snd.fst)).mul measurable_snd.snd

theorem mass_measurable : Measurable (fun A => mass A β F w) := by
  refine (ActualU1GaugeContinuityU01.gaugeDensity_continuous β).measurable.mul
    (measurable F p (fun A x y => ‖w A x * y‖) (by simp) ?_)
  exact ((b.comp (measurable_fst.prodMk measurable_snd.fst)).mul measurable_snd.snd).norm

end

/-! The unit multiplier returns the original gauge-weighted word. The modulus of the sharp reading is bounded by the total variation of its weighted assignments. -/
section
open Matrix MeasureTheory Filter Topology ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
open PairedCells (component cell)
open SharpVariation (separates mesh)
variable {n : ℕ} [NeZero n] (U : Config n)
    {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
    (h : separates U κ)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "L" => star (overlap U) * overlap U
open ActualU2GaugeMass
variable (β : ℝ) {k : ℕ} (F : Config n → Fin k → Slot n → ℂ)
    (p : ∀ i j, Measurable (fun A => F A i j))
    (w : Config n → (Fin k → ℝ) → ℂ)
    (b : Measurable (fun y : Config n × (Fin k → ℝ) => w y.1 y.2))
local notation "u" => fun (x : Fin k → ℝ) (y : ℂ) => w U x * y
local notation "a₀" => gaugeDensity β U
variable [Fintype ι]
local notation "tests" => fun f : Fin k → ι => w U (height U κ ∘ f) * component U κ (F U) f

include h in
theorem joint_sum :
    joint U β F w = (a₀:ℂ) * ∑ f, tests f := by
  rw [joint,compute U κ h _ _ (by simp)]
  rfl

include h in
theorem mass_sum :
    mass U β F w = a₀ * ∑ f, ‖tests f‖ := by
  rw [mass,compute U κ h _ _ (by simp)]
  rfl

theorem value_le : ‖joint U β F w‖ ≤ mass U β F w := by
  rw [joint_sum U _ (resolutionAt U),mass_sum U _ (resolutionAt U),
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (gauge_density_nonnegative β U)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (gauge_density_nonnegative β U)

theorem nonnegative : 0 ≤ mass U β F w := (norm_nonneg _).trans (value_le U β F w)

theorem unit : joint U β F (fun _ _ => 1) =
    (a₀:ℂ) * fieldWord U masslessTuning k (F U) := by
  rw [joint_sum U _ (resolutionAt U),PairedCells.expansion U (mesh (resolutionStage U))]
  simp

theorem unit_mass :
    mass U β F (fun _ _ => 1) = SharpVariation.sharp U β F := by
  rw [mass_sum U _ (resolutionAt U),SharpVariation.greatest U β F _ (resolutionAt U),
    CellMeasure.factor]
  simp

theorem bounded (e : ∀ x, ‖w U x‖ ≤ 1) :
    mass U β F w ≤ SharpVariation.sharp U β F := by
  rw [mass_sum U _ (resolutionAt U),SharpVariation.greatest U β F _ (resolutionAt U),
    CellMeasure.factor]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => ?_)
    (gauge_density_nonnegative β U)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (e _)

end

/-! For any joint test with integrable absolute majorant, the weighted original integral and its absolute variation are well defined, also over a gauge event or finite forcing event. -/
section
open Matrix MeasureTheory Filter Topology ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
open PairedCells (component cell)
open SharpVariation (separates mesh)
variable {n : ℕ} [NeZero n] (U : Config n)
    {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
    (h : separates U κ)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "L" => star (overlap U) * overlap U
open ActualU2GaugeMass
variable (β : ℝ) {k : ℕ} (F : Config n → Fin k → Slot n → ℂ)
    (p : ∀ i j, Measurable (fun A => F A i j))
    (w : Config n → (Fin k → ℝ) → ℂ)
    (b : Measurable (fun y : Config n × (Fin k → ℝ) => w y.1 y.2))
local notation "u" => fun (x : Fin k → ℝ) (y : ℂ) => w U x * y
local notation "a₀" => gaugeDensity β U
variable (G : Config n → ℝ) (iG : Integrable G (linkMeasure n))
    (dG : ∀ A, mass A β F w ≤ G A)
local notation "law" => linkMeasure n
local notation "V" => fun A : Config n => mass A β F w
local notation "J" => fun A : Config n => joint A β F w
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ drift H : Config n → Y → ℝ} (pathLaw : PathMaximum.Law μ ρ drift H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ x ∈ E, t ≤ H x.1 x.2)
local notation "paths" => Measure.prod (linkMeasure n) μ

include p b iG dG

theorem integrable : Integrable V law := by
  refine iG.mono' (mass_measurable β F p w b).aestronglyMeasurable
    (Eventually.of_forall (fun A => ?_))
  rw [Real.norm_of_nonneg (nonnegative A β F w)]
  exact dG A

theorem joint_integrable : Integrable J law :=
  (integrable β F p w b G iG dG).mono' (joint_measurable β F p w b).aestronglyMeasurable
    (Eventually.of_forall (fun A => value_le A β F w))

theorem absolute (S : Set (Config n)) :
    (∫ A in S, V A ∂law) ≤ ∫ A in S, G A ∂law :=
  integral_mono (integrable β F p w b G iG dG).integrableOn iG.integrableOn dG

theorem test (S : Set (Config n)) :
    ‖∫ A in S, J A ∂law‖ ≤ ∫ A in S, V A ∂law :=
  (norm_integral_le_integral_norm _).trans (integral_mono
    (joint_integrable β F p w b G iG dG).norm.integrableOn
    (integrable β F p w b G iG dG).integrableOn (fun A => value_le A β F w))

include pathLaw hE forced in
theorem path : (∫ x in E, ρ x.1 x.2 * V x.1 ∂paths) ≤
    Real.exp (-t) * ∫ A, G A ∂law := by
  haveI := BlockNoise.finite n
  exact (PathMaximum.weighted pathLaw E hE forced (integrable β F p w b G iG dG)
    (fun A => nonnegative A β F w)).trans (mul_le_mul_of_nonneg_left
      (integral_mono (integrable β F p w b G iG dG) iG dG) (Real.exp_pos _).le)

end

end
end XuGap.HeightLabels
#print axioms XuGap.HeightLabels.joint
#print axioms XuGap.HeightLabels.mass
#print axioms XuGap.HeightLabels.joint_measurable
#print axioms XuGap.HeightLabels.mass_measurable
#print axioms XuGap.HeightLabels.joint_sum
#print axioms XuGap.HeightLabels.mass_sum
#print axioms XuGap.HeightLabels.value_le
#print axioms XuGap.HeightLabels.nonnegative
#print axioms XuGap.HeightLabels.unit
#print axioms XuGap.HeightLabels.unit_mass
#print axioms XuGap.HeightLabels.bounded
#print axioms XuGap.HeightLabels.integrable
#print axioms XuGap.HeightLabels.joint_integrable
#print axioms XuGap.HeightLabels.absolute
#print axioms XuGap.HeightLabels.test
#print axioms XuGap.HeightLabels.path
