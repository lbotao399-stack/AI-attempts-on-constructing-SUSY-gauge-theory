import ChargeLimit.SlideAmbient
import ChargeLimit.SlideDerivative

/-! Smooth ambient restrictions supply a joint Taylor expansion with a continuous remainder at the cold background. -/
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

def vary (P : ℝ → GaugeField N) (A : Tree.Links N) (g : Fields N → ℝ) (z : ℝ × Fields N) :=
  g (matrices P A z.1 * z.2)

lemma vary_smooth (hP : Smooth P) (A : Tree.Links N) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (vary P A g) :=
  hg.comp (((smooth_matrices hP A).comp contDiff_fst).mul contDiff_snd)

lemma family_eq (P : ℝ → GaugeField N) (A : Tree.Links N) (g : Fields N → ℝ) :
    deform P A g = Taylor.family (vary P A g) base := by
  funext t F
  rfl

lemma joint (hP : Smooth P) (A : Tree.Links N) (hg : ContDiff ℝ 2 g) :
    Joint (deform P A g) := by
  rw [family_eq,Joint]
  have he : Continuous (fun z : ℝ × Space N => (z.1,base z.2)) :=
    continuous_fst.prodMk ((base_cont N).comp continuous_snd)
  simpa only [Function.comp_def,Taylor.family] using (vary_smooth hP A hg).continuous.comp he

lemma first_cont (hP : Smooth P) (A : Tree.Links N) (hg : ContDiff ℝ 2 g) :
    Continuous (Taylor.first (deform P A g)) := by
  rw [family_eq]
  exact Taylor.first_cont (vary_smooth hP A hg) (base_cont N)

lemma rem_cont (hP : Smooth P) (A : Tree.Links N) (hg : ContDiff ℝ 2 g) :
    Joint (Taylor.rem (deform P A g)) := by
  rw [family_eq,Joint]
  exact Taylor.rem_cont (vary_smooth hP A hg) (base_cont N)

lemma a_zero (k : Tangent P A) : deform P A energy 0 = action (1 : GaugeField N) := by
  funext F
  rw [deform_eq,field_zero k,energy_value]
  rfl

lemma q_zero (k : Tangent P A) (K : Force.Collar c) :
    deform P A (cutoff K) 0 = prefactor c (1 : GaugeField N) := by
  funext F
  rw [deform_eq,field_zero k,cutoff_value]
  rfl

lemma minimum (P : ℝ → GaugeField N) (A : Tree.Links N) (t : ℝ) (F : Space N) :
    Optimum.minimum (P t) ≤ 4 * deform P A energy t F := by
  rw [deform_eq,energy_value]
  exact (Optimum.minimize (P t)).choose_spec.2 _ (TreeHaar.product _ _)

end Model

end ChargeLimit.Thermal
