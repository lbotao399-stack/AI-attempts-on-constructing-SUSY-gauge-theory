import ChargeLimit.ProbeTransfer

/-! An undivided numerator permits derivatives of a cutoff even at its zeros. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

variable {g : Fields N → ℝ}

def numerator (β : ℝ) (g : Fields N → ℝ) (V : GaugeField N) :=
  ∫ F, g (point (fill V F)) * Real.exp (-β * action V F) ∂law (Free N)

def normalized (β : ℝ) (c : SU2 → ℝ) (g : Fields N → ℝ) (V : GaugeField N) :=
  numerator β g V / partition β c V

lemma weighted (hg : Continuous g) (β : ℝ) (V : GaugeField N) :
    Continuous (fun F => g (point (fill V F)) * Real.exp (-β * action V F)) :=
  (hg.comp ((Laplace.point_cont _).comp (TreeHaar.section_cont V))).mul
    (Real.continuous_exp.comp (continuous_const.mul (Laplace.action_cont _)))

lemma numerator_shift (hg : Continuous g) (P : ℝ → GaugeField N) (A : Tree.Links N) (β t : ℝ) :
    numerator β g (P t) =
      ∫ F, g (point (field P A t F)) * Real.exp (-β * action (P t) (shift A t * F))
        ∂law (Free N) := by
  rw [numerator,← (Haar.left (shift A t)).map_eq,
    integral_map (Haar.left (shift A t)).measurable.aemeasurable
      (weighted hg β (P t)).aestronglyMeasurable,(Haar.left (shift A t)).map_eq]
  rfl

variable (K : Force.Collar c) (hP : Smooth P) (k : Tangent P A)

lemma marked_entry (g : Fields N → ℝ) (β t : ℝ) (F : Space N) :
    deform P A g t F * Real.exp ((expansion K hP k).increment β t F) * heat β F =
      Real.exp (Tree.effective A/16 * size β t) *
        (g (point (field P A t F)) * Real.exp (-β * action (P t) (shift A t * F))) := by
  change deform P A g t F * Real.exp (-β * (phase hP k).change t F) * heat β F = _
  rw [deform_eq,heat,shift_eq hP k,mul_assoc,← Real.exp_add,mul_left_comm
    (Real.exp _) (g _),← Real.exp_add,size]
  congr 2
  ring

lemma normalized_eq (hg : Continuous g) (β t : ℝ) :
    normalized β c g (P t) =
      Insertion.ratio (expansion K hP k) (deform P A g) β t := by
  rw [normalized,numerator_shift hg P A,Insertion.ratio,represents K hP k β t,Laplace.mean]
  simp only [marked_entry K hP k,integral_const_mul]
  rw [div_div_div_cancel_right₀ (Laplace.positive _ K.valid N).ne',
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

end Model

end ChargeLimit.Thermal
