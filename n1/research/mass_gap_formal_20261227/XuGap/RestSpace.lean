import XuGap.BoostPatch

/-!
# The spatial transfer box in the rest frame

The same frequency controls translations in space and spacetime.
In particular a second spectral expansion is unnecessary.
-/
noncomputable section
open Filter Topology MeasureTheory Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap

def spaceVector : Spatial →L[ℝ] Momentum :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cases 0 (fun i => x i))
      map_add' := by
        intro x y
        ext i
        cases i using Fin.cases
        · exact (add_zero (0:ℝ)).symm
        · rfl
      map_smul' := by
        intro c x
        ext i
        cases i using Fin.cases
        · exact (smul_zero (M := ℝ) c : c • (0:ℝ) = 0).symm
        · rfl }

theorem spaceVector_phase (k x : Momentum) (y : Spatial) :
    offsetPhase k x * spatialPhase (boostSpace 1 k) y = offsetPhase k (x + spaceVector y) := by
  have hp : ⟪spaceVector y,k⟫_ℝ = ⟪y,boostSpace 1 k⟫_ℝ := by
    rw [PiLp.inner_apply,Fin.sum_univ_four,PiLp.inner_apply,Fin.sum_univ_three]
    simp only [RCLike.inner_apply,conj_trivial]
    change k 0 * 0 + k 1 * y 0 + k 2 * y 1 + k 3 * y 2 =
      k 1 * y 0 + k 2 * y 1 + ((k 0+k 3)/1 - 1*(k 0-k 3))/2 * y 2
    ring
  rw [offsetPhase,offsetPhase,spatialPhase,inner_add_left,hp,Complex.ofReal_add,
    add_mul,Complex.exp_add]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {A : Momentum → Y}

def restTransfer (w : FiniteWaves Momentum Y) (M : ℝ)
    (hb : ∀ n x, ‖w.eval n (fun k => offsetPhase k x)‖ ≤ M)
    (hl : ∀ x, Tendsto (fun n => w.eval n (fun k => offsetPhase k x)) atTop (𝓝 (A x))) :
    BoostOrbit 1 (fun x y => A (x + spaceVector y)) where
  axes := LinearIsometryEquiv.refl ℝ _
  time _ := rfl
  waves := w
  bound := M
  bounded n x y := by
    simp only [show ∀ k : Momentum, (LinearIsometryEquiv.refl ℝ Momentum) k = k from fun _ => rfl,spaceVector_phase]
    exact hb _ _
  limit x y := by
    simp only [show ∀ k : Momentum, (LinearIsometryEquiv.refl ℝ Momentum) k = k from fun _ => rfl,spaceVector_phase]
    exact hl _

#print axioms XuGap.spaceVector_phase

end XuGap
