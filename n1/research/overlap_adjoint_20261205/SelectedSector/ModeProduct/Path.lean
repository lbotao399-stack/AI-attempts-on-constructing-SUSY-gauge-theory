import ModeProduct.Word

/-! The infimum over all positive scales is Borel measurable. Its gauge-weighted integral exists on the original configuration space. -/
namespace XuGap.ModeProduct
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
local notation "D" => overlap U
open MeasureTheory Filter ActualU2GaugeMass
variable (k : ℕ)
local notation "law" => linkMeasure n
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local instance (k : ℕ) : MeasurableSpace (Op k) := borel _
local instance (k : ℕ) : BorelSpace (Op k) := ⟨rfl⟩
local instance (k : ℕ) : SecondCountableTopology (Op k) :=
  inferInstanceAs (SecondCountableTopology (Slot k → Slot k → ℂ))
local instance (k : ℕ) : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Op k) :=
  inferInstanceAs (TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Slot k → Slot k → ℂ))


def density := gaugeDensity β U * leading D k

theorem borel : Measurable (fun A : Config n => density β A k) := by
  have a : Measurable (fun M : Op n => leading M k) :=
    measurable_of_Iio (fun b => (sublevel k (ι:=Slot n) b).measurableSet)
  exact (ActualU1GaugeContinuityU01.gaugeDensity_continuous β).measurable.mul
    (a.comp MassPair.overlap_borel)

theorem nonnegative_density : 0 ≤ density β U k :=
  mul_nonneg (gauge_density_nonnegative β U) (leading_nonneg _ _)

theorem dominated : density β U k ≤ ‖gaugeDensity β U‖ :=
  (mul_le_of_le_one_right (gauge_density_nonnegative β U)
    (leading_le D k (dirac U))).trans (le_abs_self _)

theorem integrable : Integrable (fun A : Config n => density β A k) law := by
  refine (BareBound.gauge_integrable β).mono' (borel β k).aestronglyMeasurable
    (Eventually.of_forall (fun A => ?_))
  rw [Real.norm_of_nonneg (nonnegative_density β A k)]
  exact dominated β A k

theorem density_zero (lo : 2 ≤ n) (even : Even n) :
    density β U 0 = BlockNoise.vacuum β masslessTuning U := by
  rw [MassPair.weight,density]
  by_cases z : gaugeDensity β U = 0
  · simp [z]
  rw [vacuum_zero β U z lo even]

theorem partition (lo : 2 ≤ n) (even : Even n) :
    (∫ A : Config n, density β A 0 ∂law) = Z := by
  simp only [fun A : Config n => density_zero β A lo even]
  exact BlockNoise.vacuum_total β masslessTuning

end

/-! Integrate at exactly zero mass. For any mixed request there is one common spectral factor, and the original massless denominator remains unchanged. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
local notation "D" => overlap U
open MeasureTheory Filter ActualU2GaugeMass
variable (k : ℕ)
local notation "law" => linkMeasure n
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
open Matrix
open OrderedBound (length)
variable (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩)
    (r : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
    (B : Fin q.degree → ℝ)
local notation "W" => BlockNoise.word lo even a ha β hβ q
variable (s : Finset (Fin q.degree))
    (b : ∀ U i, i ∈ s → length (q.rows U i) ≤ B i)
    (e : ∀ U i, i ∉ s → ∃ f : Slot n → ℂ,
      q.rows U i = equationRow a masslessTuning U f ∧ a * Real.sqrt a * length f ≤ B i)
local notation "total" => ∫ A : Config n, density β A s.card ∂law
local notation "bound" => ∏ i, B i

include b e

theorem point : ‖W U‖ ≤ density β U s.card * bound := by
  rw [BlockNoise.word,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (gauge_density_nonnegative β U),density,mul_assoc]
  by_cases z : gaugeDensity β U = 0
  · simp [z]
  refine mul_le_mul_of_nonneg_left (mixed β U z (q.rows U) s B (b U) ?_)
    (gauge_density_nonnegative β U)
  intro i d
  obtain ⟨f,u,c⟩ := e U i d
  refine ⟨fun k => ((a*Real.sqrt a:ℝ):ℂ) * f k,?_,?_⟩
  · rw [u]
    change _ = ((((a*Real.sqrt a:ℝ):ℂ) • f) ᵥ* D)
    rw [smul_vecMul]
    unfold equationRow
    rw [massive_zero]
    rfl
  · rwa [OrderedBound.scalar,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

include r

theorem absolute : (∫ A, ‖W A‖ ∂law) ≤ total * bound := by
  have i := BlockNoise.request_integrable lo even a ha β hβ q r
  have d := integral_mono i.norm ((integrable β s.card).mul_const _)
    (fun U => point β U lo even a ha hβ q B s b e)
  rwa [integral_mul_const] at d

theorem normalized :
    ‖actualU1SourceFunctional _ q‖ ≤ total * bound / Z := by
  have hn := BareBound.zero_mass β lo even
  change ‖(∫ A, W A ∂law) / denominator (n:=n) β masslessTuning‖ ≤ _
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg hn.le]
  exact div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans
    (absolute β lo even a ha hβ q r B s b e)) hn.le

end

/-! The absolute variation over any measurable forcing event uses the same optimized factor. The cost does not count levels. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
local notation "D" => overlap U
open MeasureTheory Filter ActualU2GaugeMass
variable (k : ℕ)
local notation "law" => linkMeasure n
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
open Matrix
open OrderedBound (length)
variable (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩)
    (r : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
    (B : Fin q.degree → ℝ)
local notation "W" => BlockNoise.word lo even a ha β hβ q
variable (s : Finset (Fin q.degree))
    (b : ∀ U i, i ∈ s → length (q.rows U i) ≤ B i)
    (e : ∀ U i, i ∉ s → ∃ f : Slot n → ℂ,
      q.rows U i = equationRow a masslessTuning U f ∧ a * Real.sqrt a * length f ≤ B i)
local notation "total" => ∫ A : Config n, density β A s.card ∂law
local notation "bound" => ∏ i, B i
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ d H : Config n → Y → ℝ} (L : PathMaximum.Law μ ρ d H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ x ∈ E, t ≤ H x.1 x.2)
local notation "joint" => Measure.prod (linkMeasure n) μ

include b e r L hE forced

theorem crossing :
    (∫ x in E, ‖ρ x.1 x.2 • W x.1‖ ∂joint) / Z ≤
      Real.exp (-t) * (total * bound) / Z := by
  haveI := BlockNoise.finite n
  have z := BareBound.zero_mass β lo even
  have i := (BlockNoise.request_integrable lo even a ha β hβ q r).norm
  refine div_le_div_of_nonneg_right (le_trans ?_
    (mul_le_mul_of_nonneg_left (absolute β lo even a ha hβ q r B s b e)
      (Real.exp_pos (-t)).le)) z.le
  refine le_trans (le_of_eq ?_) (PathMaximum.weighted L E hE forced i
    (fun _ => norm_nonneg _))
  exact integral_congr_ae (Eventually.of_forall (fun x => by
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg (L.positive _ _)]))

theorem restricted :
    ‖(∫ x in E, ρ x.1 x.2 • W x.1 ∂joint) /
      denominator (n:=n) β masslessTuning‖ ≤
      Real.exp (-t) * (total * bound) / Z := by
  have z := BareBound.zero_mass β lo even
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg z.le]
  exact (div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) z.le).trans
    (crossing β lo even a ha hβ q r B s b e L E hE forced)

end

end
end XuGap.ModeProduct
#print axioms XuGap.ModeProduct.density
#print axioms XuGap.ModeProduct.borel
#print axioms XuGap.ModeProduct.nonnegative_density
#print axioms XuGap.ModeProduct.dominated
#print axioms XuGap.ModeProduct.integrable
#print axioms XuGap.ModeProduct.density_zero
#print axioms XuGap.ModeProduct.partition
#print axioms XuGap.ModeProduct.point
#print axioms XuGap.ModeProduct.absolute
#print axioms XuGap.ModeProduct.normalized
#print axioms XuGap.ModeProduct.crossing
#print axioms XuGap.ModeProduct.restricted
