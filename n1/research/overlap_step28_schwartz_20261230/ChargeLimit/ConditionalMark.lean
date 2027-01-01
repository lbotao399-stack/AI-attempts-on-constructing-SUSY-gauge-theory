import ChargeLimit.ConditionalMean

/-! An ordinary smooth insertion has the derivative on the anchored minimizing lift. -/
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

variable {f : GaugeField (N*2) → ℝ} {g : Fields N → ℝ}

lemma with_cutoff (K : Force.Collar c) (hz : Balanced g) :
    Balanced (fun X => cutoff K X * g X) := by
  have h (F : Space N) : cutoff K (base F) = prefactor c 1 F := cutoff_value K _
  intro F
  simp only [h,weight_twist _ K.valid,← mul_add]
  rw [hz F,mul_zero]

lemma initial_value (k : Tangent P A) :
    matrices P A 0 = base (1:Space N) := by
  rw [matrices,(velocity k).cold,base,Laplace.unit]

lemma along_cutoff (K : Force.Collar c) (hP : Smooth P) (k : Tangent P A)
    (hz : Balanced g) {z : ℝ} (hd : HasDerivAt (fun t => g (point (path P A t))) z 0) :
    reading c (fun X => cutoff K X * g X) P A = z := by
  have h := (((cutoff_smooth K N).comp (smooth_matrices hP A)).differentiable
    (by norm_num) 0).hasDerivAt
  apply read_path K.valid
  apply (h.mul hd).congr_deriv
  change _ * g (matrices P A 0) + cutoff K (matrices P A 0) * z = _
  rw [initial_value k,balance_zero hz,mul_zero,zero_add,mul_comm]
  exact congrArg (z * ·) (cutoff_value K _)

theorem average_response (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A)
    (hg : ContDiff ℝ 2 g) (hz : Balanced g) (he : ∀ U, g (point U) = f U)
    {z : ℝ} (hd : HasDerivAt (fun t => f (path P A t)) z 0) :
    Responds (fun β t => average β c f (P t)) z := by
  obtain ⟨K⟩ := Force.collar hc
  have hd' : HasDerivAt (fun t => g (point (path P A t))) z 0 := by simpa only [he] using hd
  have h := responds hc hP k ((cutoff_smooth K N).mul hg) (with_cutoff K hz)
  change Responds (fun β t => normalized β c (fun X => cutoff K X * g X) (P t))
    (reading c (fun X => cutoff K X * g X) P A) at h
  rw [along_cutoff K hP k hz hd'] at h
  simpa only [← multiply K _ _ he] using h

end Model

end ChargeLimit.Thermal
