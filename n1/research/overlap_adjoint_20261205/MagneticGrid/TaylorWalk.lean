import CenteredCost

/-!
# Exact lattice Taylor estimate for arbitrarily winding paths in counting norm
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {h : ℝ} {W : E →ₗ[ℂ] E} {u v : E}
variable {T : Directions E} {G : ℝ}
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index indexLength)
variable {b : ℝ}

def tangent (T : Directions E) (v : E) (l : List Step) :=
  linearSteps (fun i => meanDelta (T i) v) l

theorem tangent_cost (a : secondAt T v b) (s : Step) (l : List Step) :
    ‖delta (moveOne T s) (tangent T v l)‖ ≤ (l.length:ℝ)*(2*b) := by
  induction l with
  | nil => simp [tangent,linearSteps,delta]
  | cons p l ih =>
    have e : delta (moveOne T s) (tangent T v (p::l)) =
        (dir p:ℂ) • delta (moveOne T s) (meanDelta (T p.1) v) +
          delta (moveOne T s) (tangent T v l) := by
      rw [tangent,linearSteps,tangent,delta,delta,delta,map_add,map_smul,smul_sub]
      abel
    have t : ‖(dir p:ℂ)‖ = 1 := by unfold dir; split <;> simp
    rw [e,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_*_) (2*b)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_smul,t,one_mul]
    exact center_cost a s p.1

theorem walk_cost (a : secondAt T v b) (hb : 0 ≤ b) (l : List Step) :
    ‖ride T l v - (v + tangent T v l)‖ ≤ b*(l.length:ℝ)^2 := by
  induction l with
  | nil => simp [tangent,linearSteps,ride_nil]
  | cons s l ih =>
    let S := moveOne T s
    have e : ride T (s::l) v - (v + tangent T v (s::l)) =
        S (ride T l v - (v + tangent T v l)) +
        (delta S v - (dir s:ℂ) • meanDelta (T s.1) v) +
        delta S (tangent T v l) := by
      rw [ride_cons,tangent,linearSteps,map_sub,map_add,delta,delta]
      unfold S tangent
      abel
    rw [e,List.length_cons,Nat.cast_succ]
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl |>.trans ?_)
    rw [S.norm_map]
    exact (add_le_add (add_le_add ih (step_center a s)) (tangent_cost a s l)).trans
      (by linarith only [hb])

theorem offset_cost (a : secondAt T v b) (hb : 0 ≤ b) (z : Index) :
    ‖ride T (readPath z) v - (v + ∑ i, (z i:ℂ) • meanDelta (T i) v)‖ ≤
      b*(1+indexLength z)^2 := by
  have t := walk_cost a hb (readPath z)
  rw [tangent,steps_sum,read_end,read_length] at t
  have hn : 0 ≤ indexLength z := sum_nonneg (fun _ _ => abs_nonneg _)
  exact t.trans (mul_le_mul_of_nonneg_left (by linarith) hb)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.tangent_cost
#print axioms XuGap.MagneticGrid.walk_cost
#print axioms XuGap.MagneticGrid.offset_cost
