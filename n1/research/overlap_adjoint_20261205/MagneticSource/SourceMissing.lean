import SourceLetter

/-!
# The small component of every projected creation and its exact replacement cost
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule Finset
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n K : ℕ} [NeZero n] {U : Config n} {D B : ℝ} {s : Selection}

def zeroCost (D B A : ℝ) := (1+A)*(pointCost D*(2*B+1))

theorem graph_price_nonneg (d : Band U B) : 0 ≤ B := by
  have t : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have a := d.ha
  have b := d.hb
  have c : 0 < 1-d.b*d.b := by nlinarith [d.hb']
  exact nonneg_of_mul_nonneg_left (le_trans (by positivity) d.small) (by positivity)

theorem zeroCost_pos (p : 0 ≤ D) (d : Band U B) : 0 < zeroCost D B d.A := by
  have a := graph_price_nonneg d
  have b := d.ha
  have t := pointCost_pos p
  unfold zeroCost
  positivity

theorem birth_missing (d : Band U B) (T : BandSlope d) (z u : Fields n)
    (hu : u ∈ missing d.F) :
    ⟪birth d T z,u⟫_ℂ = ⟪z,particle d u⟫_ℂ := by
  rw [birth,inner_sub_left,particle_star,((physicalPlus n).mem_orthogonal' _).mp
    (T.lower _) _ hu.2,sub_zero]

theorem birth_small (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g : ready s B n K) (d : Band U B) (T : BandSlope d) (z u : Fields n)
    (hu : u ∈ missing d.F) :
    ‖⟪u,birth d T z⟫_ℂ‖ ≤ zeroCost D B d.A*(n:ℝ)⁻¹^2*slotSum z*‖u‖ := by
  rw [norm_inner_symm,birth_missing d T z u hu]
  refine (slot_bound z _ (unoccupied_slot d u
    (fun i => (slot_site u i).trans (point_missing (size_eight g) p h d u hu i.1)))).trans_eq ?_
  unfold zeroCost
  ring

theorem particle_difference (d : Band U B) (u : Fields n) (hu : u ∈ missing d.F) :
    ‖particle d u-u‖ ≤ B*(n:ℝ)⁻¹^2*‖u‖ := by
  have a := (band_graph d).2.2.2 u
  rw [((missing_iff d.F (band_graph d).1 u).mp hu).1,zero_sub,norm_neg] at a
  rwa [particle,sub_right_comm,sub_self,zero_sub,norm_neg]

theorem projected_difference (d : Band U B) (u : Fields n) (hu : u ∈ missing d.F) :
    (∑ i, ‖flatten n (particle d u) i - flatten n u i‖^2) ≤ (B*(n:ℝ)⁻¹^2*‖u‖)^2 := by
  have t := pow_le_pow_left₀ (norm_nonneg _) (particle_difference d u hu) 2
  simpa only [flatten_norm_sq,map_sub,Pi.sub_apply] using t

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.graph_price_nonneg
#print axioms XuGap.MagneticGrid.zeroCost_pos
#print axioms XuGap.MagneticGrid.birth_missing
#print axioms XuGap.MagneticGrid.birth_small
#print axioms XuGap.MagneticGrid.particle_difference
#print axioms XuGap.MagneticGrid.projected_difference
