import HeightLabels.Support

/-! Any function of all ordered heights and the full component, vanishing at zero component, gives the same sum on all separating labellings. -/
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
variable {k : ℕ} (F : Fin k → Slot n → ℂ)
    {E : Type} [AddCommMonoid E] (g : (Fin k → ℝ) → ℂ → E)
    (z : ∀ x, g x 0 = 0)
local notation "λ₀" => eigenvalue U κ

def term (f : Fin k → ι) := g (height U κ ∘ f) (component U κ F f)

include z in
theorem used (f : Fin k → ι) (u : term U κ F g f ≠ 0) : component U κ F f ≠ 0 := by
  intro y
  exact u (by rw [term,y,z])

variable {ξ : Type} [DecidableEq ξ] (τ : ℝ → ξ) (b : separates U τ)

include h z b in
theorem agree (f : Fin k → ι) (u : term U κ F g f ≠ 0) :
    term U τ F g (rename U κ f τ) = term U κ F g f ∧
      rename U τ (rename U κ f τ) κ = f := by
  obtain ⟨v,t,e⟩ := transport U κ h F f τ b (used U κ F g z f u)
  have w : height U τ ∘ rename U κ f τ = height U κ ∘ f :=
    congrArg (fun q : Fin k → ℝ => Real.sqrt ∘ q) v
  exact ⟨by rw [term,term,w,t],e⟩

variable [Fintype ι]

def read := ∑ f, term U κ F g f

include h z b in
theorem independent [Fintype ξ] : read U κ F g = read U τ F g := by
  unfold read
  refine Finset.sum_bij_ne_zero (fun f _ _ => rename U κ f τ)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro f _ u j _ v a
    exact (agree U κ h F g z τ b f u).2.symm.trans
      ((congrArg (fun w => rename U τ w κ) a).trans (agree U κ h F g z τ b j v).2)
  · intro j _ v
    obtain ⟨a,c⟩ := agree U τ b F g z κ h j v
    exact ⟨_,Finset.mem_univ _,(fun t => v (a.symm.trans t)),c⟩
  exact fun f _ u => (agree U κ h F g z τ b f u).1.symm

def resolutionStage := (SharpVariation.resolution U).exists.choose

theorem resolutionAt : separates U (mesh (resolutionStage U)) :=
  (SharpVariation.resolution U).exists.choose_spec

def sharp := read U (mesh (resolutionStage U)) F g

include z h in
theorem compute : sharp U F g = read U κ F g :=
  independent U _ (resolutionAt U) F g z κ h

end

/-! The labelled trace and the sharp sum are Borel, even with degeneracies and configuration-dependent joint observables. Choose no eigenvectors or eigenbasis measurably. -/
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
local instance (k : ℕ) : MeasurableSpace (Op k) := borel _
local instance (k : ℕ) : BorelSpace (Op k) := ⟨rfl⟩
local instance (k : ℕ) : SecondCountableTopology (Op k) :=
  inferInstanceAs (SecondCountableTopology (Slot k → Slot k → ℂ))
local instance (k : ℕ) : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Op k) :=
  inferInstanceAs (TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Slot k → Slot k → ℂ))
variable {k : ℕ} (F : Config n → Fin k → Slot n → ℂ)
    (p : ∀ i j, Measurable (fun A => F A i j))
    {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (g : Config n → (Fin k → ℝ) → ℂ → E)
    (z : ∀ A x, g A x 0 = 0)
    (b : Measurable (fun y : Config n × (Fin k → ℝ) × ℂ => g y.1 y.2.1 y.2.2))
    (hκ : ∀ c, MeasurableSet {x | κ x = c})

include hκ in
theorem measurable_height (c : ι) : Measurable (fun A : Config n => height A κ c) := by
  have a := CellMeasure.matrix (n:=n) κ hκ c
  have dirac := MassPair.overlap_borel (n:=n)
  have e : Continuous (fun M : Op n => (trace M).re) := by
    unfold trace
    fun_prop
  exact Real.continuous_sqrt.measurable.comp
    ((e.measurable.comp (a.mul ((continuous_star.measurable.comp dirac).mul dirac))).div
      (e.measurable.comp a))

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
include p b hκ in
theorem measurable_term (f : Fin k → ι) :
    Measurable (fun A => term A κ (F A) (g A) f) := by
  have w : Measurable (fun A => component A κ (F A) f) :=
    WeightedTree.word_measurable masslessTuning (fun i => CellMeasure.row κ hκ F p i (f i))
  have u : Measurable (fun A : Config n => height A κ ∘ f) :=
    measurable_pi_lambda _ (fun i => measurable_height κ hκ (f i))
  exact b.comp (measurable_id.prodMk (u.prodMk w))

include p b z in
theorem measurable : Measurable (fun A => sharp A (F A) (g A)) := by
  refine measurable_of_tendsto_metrizable
    (f:=fun m A => read A (mesh m) (F A) (g A))
    (fun m => Finset.measurable_fun_sum _
      (fun f _ => measurable_term _ F p g b (SharpVariation.measurable m) f)) ?_
  refine tendsto_pi_nhds.mpr fun A => tendsto_const_nhds.congr' ?_
  filter_upwards [SharpVariation.resolution A] with m a using compute A _ a (F A) (g A) (z A)

end

end
end XuGap.HeightLabels
#print axioms XuGap.HeightLabels.term
#print axioms XuGap.HeightLabels.used
#print axioms XuGap.HeightLabels.agree
#print axioms XuGap.HeightLabels.read
#print axioms XuGap.HeightLabels.independent
#print axioms XuGap.HeightLabels.resolutionStage
#print axioms XuGap.HeightLabels.resolutionAt
#print axioms XuGap.HeightLabels.sharp
#print axioms XuGap.HeightLabels.compute
#print axioms XuGap.HeightLabels.measurable_height
#print axioms XuGap.HeightLabels.measurable_term
#print axioms XuGap.HeightLabels.measurable
