import ChargeLimit.BornParts
import ChargeLimit.BornPositive

/-! Contraction with the actual derivative profiles at the second
slot. The test sign is opposite to differentiation of the kernel. -/
noncomputable section
open Paper Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
namespace ChargeLimit.Born
open Cube Tubes
variable {g : Test} {F : Field} {G : Space → Mat} {p : Space × Space}
variable {k l α b μ : Fin 4}
open Physical (partialTest)

def smear (F : Field) (μ α b : Fin 4) (f g : Test) :=
  ∫ p : Space × Space, f p.1 * g p.2 * value (F μ) α b p

def tested (F : Field) (α b : Fin 4) (g : Test) :=
  ∑ μ, smear F μ α b (reflect g) (partialTest g μ)

theorem Diverges.test (h : Diverges F G) (hg : Free.Probe g) (α b : Fin 4) :
    tested F α b g = -(∫ p, Free.weight g p * value G α b p) := by
  simp only [tested,smear,h.by_parts hg,Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun μ _ => h.right_integrable hg μ α b)]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards with p
  rw [← Finset.mul_sum]
  by_cases hp : p ∈ Free.region g
  · rw [h.read (sep_ne hg hp)]
  rw [Free.weight_support hp,zero_mul,zero_mul]

theorem tested_first (hg : Free.Probe g) (h : k ≠ l) (α b : Fin 4) :
    tested (first (gamma k * gamma l)) α b g = 0 := by
  rw [(first_div h).test hg]
  simp [value]

theorem tested_second (hg : Free.Probe g) (M : Mat) (α b : Fin 4) :
    tested (second M) α b g = (4:ℂ) * M α b * (size g:ℂ) := by
  have e (p : Space × Space) : Free.weight g p *
      value (fun x => (-4 * rad 4 x) • M) α b p =
      (-4 * M α b) * (Free.weight g p * rad 4 (sep p)) := by
    change Free.weight g p * ((-4 * rad 4 (sep p)) * M α b) = _
    ring
  rw [(second_div M).test hg]
  simp_rw [e,integral_const_mul,size_eq hg]
  ring

end ChargeLimit.Born
