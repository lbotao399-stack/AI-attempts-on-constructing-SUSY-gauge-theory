import ChargeLimit.AdapterSource
import ChargeLimit.CenterSpin

/-! The relative sign of the two responses in a common one-letter convention. -/
noncomputable section
open Paper Matrix
open scoped Topology
namespace ChargeLimit.Adapter
open Equation (Edge Mark flow spot turn score coarse)
variable {N : ℕ+} {x : Lattice N} {i : Fin 4} {a : Fin 3}
  {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

abbrev Colors := Fin 4 → Fin 4 → Fin 3 → ℂ

/-- Color coefficients for T = -iσ/2 on the same averaged fine field. -/
def physical (U : GaugeField (N*2)) (x : Lattice N) : Colors :=
  fun i j a => -2 * Clover.strength U x i j a

def contracted (F : Colors) (α t : Fin 4) (a : Fin 3) :=
  ∑ i, ∑ j, F i j a * (gamma i * gamma j) α t

/-- The one-letter spin equation 2γ(F) Dλ, before projection. -/
def spin (F : Colors) (D : FieldOp N) (x : Lattice N) (α : Fin 4) : Grassmann N :=
  ∑ a, ∑ t, contracted F α t a • Center.row D (x,t,a)

theorem spin_scale (z : ℂ) (F : Colors) (D : FieldOp N) (x : Lattice N) (α : Fin 4) :
    spin (z • F) D x α = z • spin F D x α := by
  simp only [spin,contracted,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,
    Finset.smul_sum,mul_smul]

theorem slot (hb : β ≠ 0) (x : Lattice N) (α t : Fin 4) (a : Fin 3)
    (U : GaugeField (N*2)) :
    (4/(β:ℂ)) * Center.slot β x α t a U = -contracted (physical U x) α t a := by
  have h : (β:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  rw [Center.slot,← mul_assoc,show (4/(β:ℂ)) * (β/2:ℂ) = 2 by field_simp; ring]
  simp only [contracted,physical,mul_assoc,Finset.mul_sum,neg_mul,Finset.sum_neg_distrib,neg_neg]

theorem spin_normalized (hb : β ≠ 0) (x : Lattice N) (α : Fin 4)
    (h : Regular (fermionLinks U)) :
    (4/(β:ℂ)) • Equation.spinRow β x α U =
      -spin (physical U x) (Center.operator U) x α := by
  rw [Center.spin_identity β x α h]
  simp only [Center.spin,spin,Finset.smul_sum,smul_smul,slot hb,neg_smul,
    Finset.sum_neg_distrib]

/-- In the unaveraged paper response the outgoing term has the same
minus. The other summand here uses the literal, non-clover shift. -/
theorem paper (β : ℝ) (hc : IsCutoff c) (x : Lattice N) (α : Fin 4)
    (U : GaugeField (N*2)) :
    Paper.response (opposite N) (wilsonFamily N β hc) β x α U =
      Equation.source false β hc x α U -
        ∑ s, ∑ a, gluinoShift β x α s a U • slopeForm (pairForm (opposite N) U) (x,s,a) := by
  simp only [Paper.response,Equation.source,Equation.force_left,coarse,Clover.ori,
    Bool.false_eq_true,↓reduceIte,one_smul,neg_mul,Finset.sum_neg_distrib,neg_add,sub_eq_add_neg]

end ChargeLimit.Adapter
