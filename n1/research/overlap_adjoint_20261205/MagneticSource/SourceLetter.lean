import SourceSlots

/-!
# Columns conjugated by the triangular change of variables on the occupied graph
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule Finset
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n K : ℕ} [NeZero n] {U : Config n} {D B : ℝ} {s : Selection}

def particle (d : Band U B) (z : Fields n) : Fields n := z-onFields d.H z

def hole (d : Band U B) (z : Fields n) : Fields n := onFields d.H z

def birth (d : Band U B) (T : BandSlope d) (z : Fields n) :=
  particle d z - T.X (particle d z)

def removal (d : Band U B) (T : BandSlope d) (z : Fields n) :=
  hole d z + LinearMap.adjoint T.X (hole d z)

theorem particle_star (d : Band U B) (z v : Fields n) :
    ⟪particle d z,v⟫_ℂ = ⟪z,particle d v⟫_ℂ := by
  rw [particle,particle,inner_sub_left,inner_sub_right,onFields_star,d.hH]

theorem birth_star (d : Band U B) (T : BandSlope d) (z v : Fields n) :
    ⟪birth d T z,v⟫_ℂ = ⟪z,particle d (v-LinearMap.adjoint T.X v)⟫_ℂ := by
  rw [birth,inner_sub_left,←LinearMap.adjoint_inner_right,←inner_sub_right,particle_star]

theorem removal_star (d : Band U B) (T : BandSlope d) (z v : Fields n) :
    ⟪removal d T z,v⟫_ℂ = ⟪z,onFields d.H (v+T.X v)⟫_ℂ := by
  rw [removal,inner_add_left,LinearMap.adjoint_inner_left,←inner_add_right,hole,onFields_star,d.hH]

def letterCost (A c : ℝ) := (1+A)*(1+c)

theorem letterCost_one {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : 1 ≤ letterCost a b := by
  unfold letterCost
  nlinarith only [p,q,mul_nonneg p q]

theorem birth_norm (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g : ready s B n K) (d : Band U B) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (T : BandSlope d) (z : Fields n) :
    ‖birth d T z‖ ≤ letterCost d.A (complementCost D s)*slotSum z := by
  have a := letterCost_one d.ha (complementCost_pos p s).le
  apply self_inner_test _ (mul_nonneg (zero_le_one.trans a) (slotSum_nonneg z))
  rw [birth_star]
  let v := birth d T z
  have b (i : Slot n) : ‖flatten n (v-LinearMap.adjoint T.X v) i‖ ≤
      (1+complementCost D s)*‖v‖ := by
    rw [map_sub,Pi.sub_apply,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (slot_field _ _)
      ((slot_site _ _).trans (slope_point p h g d q T v i.1).2))
  exact (slot_bound z _ (unoccupied_slot d _ b)).trans_eq (by unfold letterCost v; ring)

theorem removal_norm (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g : ready s B n K) (d : Band U B) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (T : BandSlope d) (z : Fields n) :
    ‖removal d T z‖ ≤ letterCost d.A (complementCost D s)*slotSum z := by
  have c := complementCost_pos p s
  have a := letterCost_one d.ha c.le
  apply self_inner_test _ (mul_nonneg (zero_le_one.trans a) (slotSum_nonneg z))
  rw [removal_star]
  let v := removal d T z
  have b (i : Slot n) : ‖flatten n (v+T.X v) i‖ ≤ (1+complementCost D s)*‖v‖ := by
    rw [map_add,Pi.add_apply,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add (slot_field _ _)
      ((slot_site _ _).trans (slope_point p h g d q T v i.1).1))
  refine (slot_bound z _ (occupied_slot d _ b)).trans ?_
  change _ ≤ _*‖v‖
  unfold letterCost
  linarith only [show 0 ≤ (1+complementCost D s)*slotSum z*‖v‖ by
    have := slotSum_nonneg z
    positivity]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.particle_star
#print axioms XuGap.MagneticGrid.birth_star
#print axioms XuGap.MagneticGrid.removal_star
#print axioms XuGap.MagneticGrid.letterCost_one
#print axioms XuGap.MagneticGrid.birth_norm
#print axioms XuGap.MagneticGrid.removal_norm
