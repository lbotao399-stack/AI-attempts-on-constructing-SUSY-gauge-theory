import OrbitSquare

/-!
# Counting bound for the centered Dirac operator with an explicit error
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {L M : ℕ}
  (p : Orbit ι L) (q : Orbit κ M)

theorem component_laplace (u : Section (ι × κ)) (l : Fin 4) :
    curvaturePrice p q (entry l u) = ∑ i, ‖entry l (laplace (orbitSteps p q i) u)‖^2 := by
  have x (j : κ) : col (entry l (laplace (orbitSteps p q 0) u)) j = secondX p (col (entry l u) j) := by
    apply PiLp.ext
    intro i
    change laplace _ u (i,j) l = _
    rw [lap_x]
    rfl
  have z (i : ι) : row (entry l (laplace (orbitSteps p q 2) u)) i = secondX q (row (entry l u) i) := by
    apply PiLp.ext
    intro j
    change laplace _ u (i,j) l = _
    rw [lap_z]
    rfl
  have y (j : κ) : col (entry l (laplace (orbitSteps p q 1) u)) j = -secondY p (col (entry l u) j) := by
    apply PiLp.ext
    intro i
    change laplace _ u (i,j) l = _
    rw [lap_y,neg_smul]
    rfl
  have t (i : ι) : row (entry l (laplace (orbitSteps p q 3) u)) i = -secondY q (row (entry l u) i) := by
    apply PiLp.ext
    intro j
    change laplace _ u (i,j) l = _
    rw [lap_t,neg_smul]
    rfl
  rw [Fin.sum_univ_four,norm_cols (entry l (laplace (orbitSteps p q 0) u)),
    norm_cols (entry l (laplace (orbitSteps p q 1) u)),
    norm_rows (entry l (laplace (orbitSteps p q 2) u)),
    norm_rows (entry l (laplace (orbitSteps p q 3) u))]
  simp only [curvaturePrice,x,y,z,t,norm_neg,sum_add_distrib,add_assoc]

theorem discrete_charged_bound [NeZero L] [NeZero M]
    (hp : speed L ≤ 1/16) (hq : speed M ≤ 1/16)
    (ep : Even L) (eq : Even M) {s : ℝ} (hs : 0 ≤ s)
    (sp : s ≤ speed L) (sq : s ≤ speed M)
    (u : Section (ι × κ)) (test : readOrbit p q u = 0) :
    s*‖u‖^2 ≤ 2*‖discreteSlash (orbitSteps p q) u‖^2 +
      5000*∑ i, ‖laplace (orbitSteps p q i) u‖^2 := by
  rw [orbit_center]
  have h := charged_bound p q hp hq ep eq hs sp sq u test
  simp_rw [component_laplace] at h
  rw [sum_comm] at h
  simp_rw [←norm_split] at h
  exact h

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.component_laplace
#print axioms XuGap.MagneticGrid.discrete_charged_bound
