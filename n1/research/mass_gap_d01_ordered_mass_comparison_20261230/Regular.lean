import OrderedMass.Short

/-! Reduction of all regularity requirements to the single compensating factor. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Metric
variable {R A B : ℝ} {w : ℂ} {p q : ℂ → ℂ}
variable {χ : ℂ → ℂ}

theorem weighted_regular (hχ : DiffContOnCl ℂ χ (ball 0 R))
    (hq : DiffContOnCl ℂ q (ball 0 R)) :
    DiffContOnCl ℂ (weighted χ q) (ball 0 R) :=
  hχ.smul hq

theorem defect_regular (hχ : DiffContOnCl ℂ χ (ball 0 R))
    (hp : DiffContOnCl ℂ p (ball 0 R)) (hq : DiffContOnCl ℂ q (ball 0 R)) :
    DiffContOnCl ℂ (defect χ p q) (ball 0 R) :=
  hχ.smul (hp.sub (hq.const_smul (p 0 / q 0)))

theorem short_of_averages (hχ : DiffContOnCl ℂ χ (ball 0 2))
    (hp : DiffContOnCl ℂ p (ball 0 2)) (hq : DiffContOnCl ℂ q (ball 0 2))
    (h₀ : χ 0 * q 0 = 1) (hv : angular 2 (departure χ q) ≤ 1/2)
    (ha : angular 2 (defect χ p q) ≤ A) : Short A χ p q :=
  ⟨h₀, ⟨(weighted_regular hχ hq).sub_const 1, hv⟩, ⟨defect_regular hχ hp hq,ha⟩⟩

theorem envelope_of_averages (hχ : DiffContOnCl ℂ χ (ball 0 R))
    (hp : DiffContOnCl ℂ p (ball 0 R)) (hq : DiffContOnCl ℂ q (ball 0 R))
    (h₀ : χ 0 * q 0 = 1) (hv : angular R (weighted χ q) ≤ B)
    (ha : angular R (defect χ p q) ≤ A) : Envelope R A B χ p q :=
  ⟨h₀, ⟨weighted_regular hχ hq, hv⟩, ⟨defect_regular hχ hp hq,ha⟩⟩

#print axioms OrderedMass.weighted_regular
#print axioms OrderedMass.defect_regular
#print axioms OrderedMass.short_of_averages
#print axioms OrderedMass.envelope_of_averages

end OrderedMass
end
