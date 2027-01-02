import CellMeasure.Borel

/-! Apply the Borel cells to the actual overlap operator and the original ordered integral. Keep the gauge factor inside the absolute value. -/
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
local instance (k : ℕ) : MeasurableSpace (Op k) := borel _
local instance (k : ℕ) : BorelSpace (Op k) := ⟨rfl⟩
local instance (k : ℕ) : SecondCountableTopology (Op k) :=
  inferInstanceAs (SecondCountableTopology (Slot k → Slot k → ℂ))
local instance (k : ℕ) : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Op k) :=
  inferInstanceAs (TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Slot k → Slot k → ℂ))

include hκ in
theorem matrix (c : ι) : Measurable (fun A : Config n => cell A κ c) := by
  have e : (fun x => if κ x = c then (1:ℝ) else 0) =
      Set.indicator {x | κ x = c} (fun _ => (1:ℝ)) := by
    funext x
    by_cases h : κ x = c <;> simp [Set.indicator,h]
  unfold cell
  rw [e]
  exact (projection (ι:=Slot n) _ (hκ c)).comp MassPair.overlap_borel

include hκ b in
theorem row (i : Fin k) (c : ι) (j : Slot n) :
    Measurable (fun A => (F A i ᵥ* cell A κ c) j) := by
  refine Finset.measurable_fun_sum _ (fun l _ => (b i l).mul ?_)
  have a : Continuous (fun M : Op n => M l j) :=
    continuous_apply_apply (ρ:=fun _ _ : Slot n => ℂ) l j
  exact a.measurable.comp (matrix κ hκ c)

def source (f : Fin k → ι) : ℂ := (gaugeDensity β U : ℂ) * component U κ (F U) f

include hκ b in
theorem borel (f : Fin k → ι) : Measurable (fun A => source β A κ F f) :=
  (Complex.measurable_ofReal.comp
    (ActualU1GaugeContinuityU01.gaugeDensity_continuous β).measurable).mul
    (WeightedTree.word_measurable masslessTuning (fun i => row κ hκ F b i (f i)))

variable [Fintype ι]
def variation := ∑ f, ‖source β U κ F f‖

include hκ b in
theorem measurable : Measurable (fun A => variation β A κ F) :=
  Finset.measurable_fun_sum _ (fun f _ => (borel β κ hκ F b f).norm)

theorem nonnegative : 0 ≤ variation β U κ F :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem factor : variation β U κ F =
    gaugeDensity β U * ∑ f, ‖component U κ (F U) f‖ := by
  simp only [variation,source,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (gauge_density_nonnegative β U),Finset.mul_sum]

theorem exact_sum : (gaugeDensity β U : ℂ) * fieldWord U masslessTuning k (F U) =
    ∑ f, source β U κ F f := by
  rw [PairedCells.expansion U κ,Finset.mul_sum]
  rfl

end

/-! The sum over all spectral tuples is integrable before cancellations. Restricting the gauge field or the noisy finite history preserves the same domination. -/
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
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ d H : Config n → Y → ℝ} (L : PathMaximum.Law μ ρ d H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ x ∈ E, t ≤ H x.1 x.2)
local notation "joint" => Measure.prod (linkMeasure n) μ

include hκ b iG dom

theorem integrable : Integrable V law := by
  refine iG.mono' (measurable β κ hκ F b).aestronglyMeasurable
    (Eventually.of_forall (fun A => ?_))
  rw [Real.norm_of_nonneg (nonnegative β A κ F)]
  exact dom A

theorem restricted (S : Set (Config n)) :
    (∫ A in S, V A ∂law) ≤ ∫ A in S, G A ∂law :=
  integral_mono (integrable β κ hκ F b G iG dom).integrableOn iG.integrableOn dom

theorem absolute : (∫ A, V A ∂law) ≤ ∫ A, G A ∂law :=
  integral_mono (integrable β κ hκ F b G iG dom) iG dom

include L hE forced in
theorem crossing : (∫ x in E, ρ x.1 x.2 * V x.1 ∂joint) ≤
    Real.exp (-t) * ∫ A, G A ∂law := by
  haveI := BlockNoise.finite n
  exact (PathMaximum.weighted L E hE forced (integrable β κ hκ F b G iG dom)
    (fun A => nonnegative β A κ F)).trans (mul_le_mul_of_nonneg_left
      (absolute β κ hκ F b G iG dom) (Real.exp_pos _).le)

theorem pieces (f : Fin k → ι) : Integrable (fun A => source β A κ F f) law :=
  (integrable β κ hκ F b G iG dom).mono' (borel β κ hκ F b f).aestronglyMeasurable
    (Eventually.of_forall (fun A => Finset.single_le_sum (f:=fun j => ‖source β A κ F j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ f)))

theorem sum (S : Set (Config n)) :
    (∫ A in S, (gaugeDensity β A : ℂ) * fieldWord A masslessTuning k (F A) ∂law) =
      ∑ f, ∫ A in S, source β A κ F f ∂law := by
  simp only [fun A => exact_sum β A κ F]
  exact integral_finsetSum _ (fun f _ => (pieces β κ hκ F b G iG dom f).integrableOn)

end

end
end XuGap.CellMeasure
#print axioms XuGap.CellMeasure.matrix
#print axioms XuGap.CellMeasure.row
#print axioms XuGap.CellMeasure.source
#print axioms XuGap.CellMeasure.borel
#print axioms XuGap.CellMeasure.variation
#print axioms XuGap.CellMeasure.measurable
#print axioms XuGap.CellMeasure.nonnegative
#print axioms XuGap.CellMeasure.factor
#print axioms XuGap.CellMeasure.exact_sum
#print axioms XuGap.CellMeasure.integrable
#print axioms XuGap.CellMeasure.restricted
#print axioms XuGap.CellMeasure.absolute
#print axioms XuGap.CellMeasure.crossing
#print axioms XuGap.CellMeasure.pieces
#print axioms XuGap.CellMeasure.sum
