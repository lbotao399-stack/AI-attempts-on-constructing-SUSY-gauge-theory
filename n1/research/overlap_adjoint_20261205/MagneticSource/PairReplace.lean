import PairControl

/-!
# Four projected columns versus their unprojected values in a two-root product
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

theorem particle_contract (d : Band U B) (u : Fields n) : ‖particle d u‖ ≤ ‖u‖ := by
  have e := projection_contraction (occupied d.H)ᗮ u
  rw [orthogonalProjection_orthogonal] at e
  unfold particle
  rw [←onFields_projection _ d.hH d.hh]
  exact e

theorem pair_replace (p : unitTest f) (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (a : ‖u‖ = 1) (b : ‖v‖ = 1) :
    ‖pairForm f (particle d u) (particle d v) - pairForm f u v‖ ≤ 2*B*(n:ℝ)⁻¹^2 := by
  have e := particle_difference d u hu
  have l := particle_difference d v hv
  rw [a,mul_one] at e
  rw [b,mul_one] at l
  refine (norm_sub_le_norm_sub_add_norm_sub _ (pairForm f u (particle d v)) _).trans ?_
  rw [←form_sub,form_skew f u (particle d v),form_skew f u v,neg_sub_neg,
    norm_sub_rev (pairForm f v u),←form_sub]
  have j := (particle_contract d v).trans_eq b
  have c := graph_price_nonneg d
  exact (add_le_add ((form_bound p _ _).trans (_root_.mul_le_mul e j (norm_nonneg _) (by positivity)))
    ((form_bound p _ _).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _)))).trans_eq
      (by rw [a]; ring)

theorem form_product (p : unitTest f) (q : unitTest g)
    (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (hw : w ∈ missing d.F) (ht : t ∈ missing d.F)
    (a : ‖u‖ = 1) (b : ‖v‖ = 1) (c : ‖w‖ = 1) (e : ‖t‖ = 1) :
    ‖pairForm f (particle d u) (particle d v) * pairForm g (particle d w) (particle d t) -
      pairForm f u v * pairForm g w t‖ ≤ 4*B*(n:ℝ)⁻¹^2 := by
  have m : ‖pairForm g (particle d w) (particle d t)‖ ≤ 1 := by
    refine (form_bound q _ _).trans ?_
    exact (_root_.mul_le_mul (particle_contract _ _) (particle_contract _ _) (norm_nonneg _)
      (norm_nonneg _)).trans_eq (by rw [c,e,one_mul])
  have l : ‖pairForm f u v‖ ≤ 1 := (form_bound p _ _).trans_eq (by rw [a,b,one_mul])
  have r := norm_sub_le_norm_sub_add_norm_sub
    (pairForm f (particle d u) (particle d v) * pairForm g (particle d w) (particle d t))
    (pairForm f u v * pairForm g (particle d w) (particle d t)) (pairForm f u v * pairForm g w t)
  rw [←sub_mul,←mul_sub,norm_mul,norm_mul] at r
  exact r.trans ((add_le_add ((mul_le_of_le_one_right (norm_nonneg _) m).trans
    (pair_replace p hu hv a b)) ((mul_le_of_le_one_left (norm_nonneg _) l).trans
    (pair_replace q hw ht c e))).trans_eq (by ring))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.particle_contract
#print axioms XuGap.MagneticGrid.pair_replace
#print axioms XuGap.MagneticGrid.form_product
