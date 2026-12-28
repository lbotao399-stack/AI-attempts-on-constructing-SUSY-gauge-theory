import ReflectedPath

/-!
# Centered increments for both orientations with a uniform quadratic cost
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

def secondAt (T : Directions E) (v : E) (b : ℝ) : Prop :=
  ∀ i j, ‖delta (T i) (delta (T j) v)‖ ≤ b

theorem lap_delta (S : UnitaryStep E) (u : E) :
    ‖laplace S u‖ = ‖delta S (delta S u)‖ := by
  rw [←S.norm_map (laplace S u)]
  congr 1
  rw [laplace,delta,delta,map_add,map_sub,map_sub,map_smul,S.apply_symm_apply,two_smul]
  abel

theorem center_delta (S : UnitaryStep E) (u : E) :
    delta S u - meanDelta S u = (1/2:ℂ) • laplace S u := by
  rw [delta,meanDelta,laplace]
  module

theorem center_back (S : UnitaryStep E) (u : E) :
    meanDelta S.symm u = -meanDelta S u := by
  rw [meanDelta,meanDelta,←smul_neg,neg_sub,LinearIsometryEquiv.symm_symm]

theorem lap_back (S : UnitaryStep E) (u : E) :
    laplace S.symm u = laplace S u := by
  rw [laplace,laplace,LinearIsometryEquiv.symm_symm]
  abel

theorem step_center (a : secondAt T v b) (s : Step) :
    ‖delta (moveOne T s) v - (dir s:ℂ) • meanDelta (T s.1) v‖ ≤ b/2 := by
  have e : (dir s:ℂ) • meanDelta (T s.1) v = meanDelta (moveOne T s) v := by
    rcases s with ⟨i,w⟩
    cases w <;> simp [dir,moveOne,center_back]
  rw [e,center_delta,norm_smul]
  have r : ‖laplace (moveOne T s) v‖ = ‖delta (T s.1) (delta (T s.1) v)‖ := by
    rw [moveOne]
    split
    · exact lap_delta _ _
    · rw [lap_back,lap_delta]
  rw [r]
  norm_num
  linarith only [a s.1 s.1]

theorem move_cost (T : Directions E) (s : Step) (v : E) :
    ‖delta (moveOne T s) v‖ = ‖delta (T s.1) v‖ := by
  rw [moveOne]
  split
  · rfl
  · exact delta_reverse _ _

theorem center_cost (a : secondAt T v b) (s : Step) (j : Fin 4) :
    ‖delta (moveOne T s) (meanDelta (T j) v)‖ ≤ 2*b := by
  rw [move_cost,←sub_sub_cancel (delta (T j) v) (meanDelta (T j) v),center_delta]
  rw [delta_sub]
  have e (z : E) : ‖delta (T s.1) z‖ ≤ 2*‖z‖ := by
    exact (norm_sub_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map,two_mul])
  refine (norm_sub_le _ _).trans ((add_le_add (a s.1 j) (e _)).trans ?_)
  rw [norm_smul,lap_delta]
  norm_num
  linarith only [a j j]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.lap_delta
#print axioms XuGap.MagneticGrid.center_delta
#print axioms XuGap.MagneticGrid.center_back
#print axioms XuGap.MagneticGrid.lap_back
#print axioms XuGap.MagneticGrid.step_center
#print axioms XuGap.MagneticGrid.move_cost
#print axioms XuGap.MagneticGrid.center_cost
