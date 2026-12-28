import PairReplace

/-!
# Quantitative continuity of the exact six-term polarization
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d}
open Matrix
variable {m : ℕ} {Z : Reading d m}
variable {u v w t : Fields n} {f g : Site n → ℝ}

def creationPair (f g : Site n → ℝ) (u v w t : Fields n) :=
  pairForm f u v * pairForm g w t + pairForm f w t * pairForm g u v -
    (pairForm f u w * pairForm g v t + pairForm f v t * pairForm g u w) +
    (pairForm f u t * pairForm g v w + pairForm f v w * pairForm g u t)

theorem six_changes {a b c d e f u v w x y z : ℂ} {M : ℝ}
    (p : ‖a-u‖ ≤ M) (q : ‖b-v‖ ≤ M) (r : ‖c-w‖ ≤ M)
    (s : ‖d-x‖ ≤ M) (h : ‖e-y‖ ≤ M) (l : ‖f-z‖ ≤ M) :
    ‖(a+b-(c+d)+(e+f))-(u+v-(w+x)+(y+z))‖ ≤ 6*M := by
  rw [show a+b-(c+d)+(e+f)-(u+v-(w+x)+(y+z)) =
    (a-u+(b-v)-(c-w+(d-x)))+(e-y+(f-z)) by abel]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add p q)) ((norm_add_le _ _).trans (add_le_add r s))))
    ((norm_add_le _ _).trans (add_le_add h l))).trans_eq (by ring))

theorem creation_change (p : unitTest f) (q : unitTest g)
    (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (hw : w ∈ missing d.F) (ht : t ∈ missing d.F)
    (a : ‖u‖ = 1) (b : ‖v‖ = 1) (c : ‖w‖ = 1) (e : ‖t‖ = 1) :
    ‖creationPair f g (particle d u) (particle d v) (particle d w) (particle d t) -
      creationPair f g u v w t‖ ≤ 24*B*(n:ℝ)⁻¹^2 :=
  (six_changes (form_product p q hu hv hw ht a b c e) (form_product p q hw ht hu hv c e a b)
    (form_product p q hu hw hv ht a c b e) (form_product p q hv ht hu hw b e a c)
    (form_product p q hu ht hv hw a e b c) (form_product p q hv hw hu ht b c a e)).trans_eq
    (by ring)

omit [NeZero n] in
theorem creation_exact (f g : Site n → ℝ) (a : u ∈ physicalPlus n) (c : w ∈ physicalPlus n) :
    creationPair f g u (gridJ physicalJ u) w (gridJ physicalJ w) =
    slotPair f g (asSite u) (asSite (gridJ physicalJ u)) (asSite w)
      (asSite (gridJ physicalJ w)) := by
  have u₁ : plusProjection n (gridJ physicalJ u) = gridJ physicalJ u :=
    orthogonalProjection_eq_self_iff.mpr (pair_plus _ a)
  have w₀ : plusProjection n w = w := orthogonalProjection_eq_self_iff.mpr c
  have w₁ : plusProjection n (gridJ physicalJ w) = gridJ physicalJ w :=
    orthogonalProjection_eq_self_iff.mpr (pair_plus _ c)
  have e (t : Site n → ℝ) (x y : Fields n) :
      coeff t (asSite x) (asSite (-y)) = -coeff t (asSite x) (asSite y) := by
    simp [coeff,inner_neg_right,sum_neg_distrib]
  simp only [creationPair,pairForm_eq,u₁,w₀,w₁,field_square,e,slotPair]
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.six_changes
#print axioms XuGap.MagneticGrid.creation_change
#print axioms XuGap.MagneticGrid.creation_exact
