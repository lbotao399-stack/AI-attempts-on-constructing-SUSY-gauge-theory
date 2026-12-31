import ChargeLimit.CenterProject
import ChargeLimit.CenterSpin
import ChargeLimit.CenterLink

/-! The complete internal contact is odd. Both centered equation
rows therefore split into precisely the two odd quarter-turn charges. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Equation (Mark Edge)
variable {U : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ} {x : Lattice N}

open Finite (flip flip_gluino)

lemma odd_row (D : FieldOp N) (p : Component N) : flip N (row D p) = -row D p := by
  simp only [row,map_sum,map_smul,flip_gluino,smul_neg,Finset.sum_neg_distrib]

lemma odd_cubic (D : FieldOp N) (p : Component N) :
    flip N (cubic D p) = -cubic D p := by
  have h : flip N (form (C N * D)) = form (C N * D) := even_form _
  rw [cubic,map_sub,map_add,map_mul,h,map_smul,flip_gluino,odd_row,
    mul_neg,smul_neg]
  abel

lemma odd_field (r : Bool) (w : Weight N) (e : Edge N) (a : Fin 3) (x : Lattice N)
    (α j : Fin 4) (U : GaugeField (N*2)) :
    flip N (field r w e a x α j U) = -field r w e a x α j U := by
  simp only [field,map_sum,map_smul,hit,map_neg,map_add,flip_gluino,smul_neg,
    odd_cubic,← neg_add,Finset.sum_neg_distrib]

theorem odd_link (β : ℝ) (hc : IsCutoff c) (x : Lattice N) (α : Fin 4)
    (U : GaugeField (N*2)) : odd (link β hc x α U) := by
  simp only [odd,link,Equation.average,directed,map_sum,map_smul,map_add,
    odd_field,smul_neg,Finset.sum_neg_distrib,← neg_add]

theorem odd_spin (β : ℝ) (x : Lattice N) (α : Fin 4) (U : GaugeField (N*2)) :
    odd (spin β x α U) := by
  simp only [odd,spin,map_sum,map_smul,odd_row,smul_neg,Finset.sum_neg_distrib]

end ChargeLimit.Center
