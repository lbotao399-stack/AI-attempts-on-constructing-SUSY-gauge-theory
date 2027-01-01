import ChargeLimit.ProbeTranslate
import ChargeLimit.ProbeLipschitz

/-! Simultaneous weak-field and low-temperature response for color-balanced marks on the genuine finite Haar fiber. -/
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

def Balanced (g : Fields N → ℝ) := Insertion.Balanced (fun F => g (base F))

def reading (c : SU2 → ℝ) (g : Fields N → ℝ) (P : ℝ → GaugeField N) (A : Tree.Links N) :=
  Taylor.first (deform P A g) 1 / prefactor c (1:GaugeField N) 1

theorem marked (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A)
    (hg : ContDiff ℝ 2 g) (hz : Balanced g) :
    Tendsto (fun p : ℝ × ℝ => normalized p.1 c g (P p.2) / p.2)
      punctured (𝓝 (reading c g P A)) := by
  obtain ⟨K⟩ := Force.collar hc
  let m := reading c g P A
  let D := expansion K hP k
  let u := fun t F => Taylor.first (deform P A g) F + t * Taylor.rem (deform P A g) t F - m*D.q t F
  have hu : Joint u :=
    ((Joint.const (first_cont hP A hg)).add ((Joint.id N).mul (rem_cont hP A hg))).sub
      ((Joint.const (continuous_const (y:=m))).mul D.cutoff)
  have hu0 : u 0 1 = 0 := by
    unfold u m reading
    rw [D.initial,zero_mul,add_zero,div_mul_cancel₀ _ (Laplace.pre_pos hc N).ne',sub_self]
  obtain ⟨C,hC,hv⟩ := probe_bound hg hz
  simp only [normalized_eq K hP k hg.continuous]
  apply Insertion.transfer D hc hu hu0 (hg.continuous.comp (base_cont N)) hz hC hv
  intro t F
  have he : deform P A g 0 F = g (base F) := by rw [deform_eq,field_zero k]; rfl
  rw [Taylor.exact_eq (deform P A g) t F,he]
  change g (base F) + _ + _ = g (base F) + _ + t*m*D.q t F
  unfold u
  ring

theorem read_path (hc : IsCutoff c) (P : ℝ → GaugeField N) (A : Tree.Links N)
    (g : Fields N → ℝ) {z : ℝ}
    (h : HasDerivAt (fun t => g (point (path P A t))) (z * prefactor c (1:GaugeField N) 1) 0) :
    reading c g P A = z := by
  simp only [reading,Taylor.first,deform_eq,field_one,h.deriv,
    mul_div_cancel_right₀ _ (Laplace.pre_pos hc N).ne']

end Model

end ChargeLimit.Thermal
