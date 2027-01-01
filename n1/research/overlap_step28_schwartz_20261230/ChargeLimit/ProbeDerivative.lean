import ChargeLimit.ProbeResponse
import ChargeLimit.ProbeMarked

/-! An exact derivative at every fixed temperature and its joint low-temperature limit. -/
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

lemma normalized_zero (hg : Continuous g) (hz : Balanced g) (β : ℝ) (c : SU2 → ℝ) :
    normalized β c g 1 = 0 := Model.cancelled β c
      (hg.comp (base_cont N)) hz

theorem exact_derivative (K : Force.Collar c) (hP : Smooth P) (k : Tangent P A)
    (hg : ContDiff ℝ 2 g) (hz : Balanced g) (β : ℝ) :
    HasDerivAt (fun t => normalized β c g (P t))
      (mean β c (Insertion.difference (expansion K hP k) (deform P A g) β 0)) 0 := by
  have he : deform P A g 0 = fun F => g (base F) := by
    funext F
    rw [deform_eq,field_zero k]
    rfl
  have hz' : Insertion.Balanced (deform P A g 0) := he.symm ▸ (show Insertion.Balanced _ from hz)
  have h := Insertion.fixed (expansion K hP k) K.valid (joint hP A hg)
    (first_cont hP A hg) (rem_cont hP A hg) hz' β
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add,k.cold,normalized_zero hg.continuous hz,sub_zero,smul_eq_mul,
    normalized_eq K hP k hg.continuous,div_eq_inv_mul] using h

theorem responds (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A)
    (hg : ContDiff ℝ 2 g) (hz : Balanced g) :
    Responds (fun β t => normalized β c g (P t)) (reading c g P A) := by
  obtain ⟨K⟩ := Force.collar hc
  exact ⟨fun β => by rw [k.cold,normalized_zero hg.continuous hz],
    fun β => (exact_derivative K hP k hg hz β).differentiableAt,marked hc hP k hg hz⟩

end Model

end ChargeLimit.Thermal
