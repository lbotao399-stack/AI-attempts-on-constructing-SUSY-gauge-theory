import EdgeEstimates
import XuGap.ActualMagneticPathTransport

/-!
# Both orientations of the physical finite difference
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance)
open XuGap.ActualMagneticSignedPaths (Step stepVector axisBlocks)
open XuGap.ActualMagneticPathTransport (displacement)
variable {n : ℕ} [NeZero n] {A : Config n} {V : Site n → Fiber}
    {W : Fin 4 → Site n → Fiber} {C : ℝ}

def retreat (x : Site n) (i : Fin 4) : Site n :=
  (if i=0 then x.1-1 else x.1,
   if i=1 then x.2.1-1 else x.2.1,
   if i=2 then x.2.2.1-1 else x.2.2.1,
   if i=3 then x.2.2.2-1 else x.2.2.2)

theorem back_forward (x : Site n) (i : Fin 4) : advance (retreat x i) i = x := by
  fin_cases i <;> simp [advance,retreat]

def neighbor (x : Site n) (s : Step) :=
  if s.2 then advance x s.1 else retreat x s.1

def carry (A : Config n) (x : Site n) (s : Step) : SU2 :=
  if s.2 then A (x,s.1) else (A (retreat x s.1,s.1))⁻¹

def dir (s : Step) : ℝ := if s.2 then 1 else -1

theorem act_real (g : SU2) (r : ℝ) (v : Fiber) :
    fiberAct g (r • v) = r • fiberAct g v := by
  rw [←Complex.coe_smul,map_smul,Complex.coe_smul]

theorem reverse_step (g : SU2) (u v w z : Fiber) (t : ℝ) (ht : 0 ≤ t)
    (r : ‖fiberAct g u - v - t • w‖ ≤ C*t^2)
    (b : ‖fiberAct g z - w‖ ≤ C*t) :
    ‖fiberAct g⁻¹ v - u - (-t) • z‖ ≤ 2*C*t^2 := by
  rw [←(fiberAct g).norm_map (fiberAct g⁻¹ v - u - (-t) • z),map_sub,map_sub,
    fiber_cancel,act_real,neg_smul]
  have e : v - fiberAct g u - -(t • fiberAct g z) =
      -(fiberAct g u - v - t • w) + t • (fiberAct g z - w) := by
    rw [smul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  exact (add_le_add r (mul_le_mul_of_nonneg_left b ht)).trans_eq (by ring)

theorem reverse_difference (g : SU2) (u v : Fiber) :
    ‖fiberAct g⁻¹ v-u‖ = ‖fiberAct g u-v‖ := by
  rw [←(fiberAct g).norm_map (fiberAct g⁻¹ v-u),map_sub,fiber_cancel,norm_sub_rev]

theorem signed_step (p : forwardAccurate A V W C) (hc : 0 ≤ C) (x : Site n) (s : Step) :
    ‖fiberAct (carry A x s) (V (neighbor x s)) - V x - (dir s * (n:ℝ)⁻¹) • W s.1 x‖ ≤
      2*C*(n:ℝ)⁻¹^2 ∧
    ∀ i, ‖fiberAct (carry A x s) (W i (neighbor x s)) - W i x‖ ≤ C*(n:ℝ)⁻¹ := by
  rcases s with ⟨j,t⟩
  cases t
  · simp only [carry,neighbor,dir,Bool.false_eq_true,↓reduceIte,neg_mul,one_mul]
    have h := p (retreat x j) j
    rw [back_forward] at h
    refine ⟨reverse_step _ _ _ _ _ _ (mesh_range n).1 h.1 (h.2 j),?_⟩
    intro i
    rw [reverse_difference]
    exact h.2 i
  · simp only [carry,neighbor,dir,↓reduceIte,one_mul]
    exact ⟨(p x j).1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)), (p x j).2⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.back_forward
#print axioms XuGap.MagneticGrid.act_real
#print axioms XuGap.MagneticGrid.reverse_step
#print axioms XuGap.MagneticGrid.reverse_difference
#print axioms XuGap.MagneticGrid.signed_step
