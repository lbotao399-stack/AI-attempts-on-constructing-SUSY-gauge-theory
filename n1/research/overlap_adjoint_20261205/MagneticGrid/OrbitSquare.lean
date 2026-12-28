import OrbitSteps

/-!
# Clifford expansion and all four second differences on the full spin array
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

open XuGap.MagneticSpin947 (Spin gamma g1 g2 g3 g4)
open Complex

theorem stack_point {α : Type} [Fintype α] (f : Fin 4 → Line α) (x : α) (l : Fin 4) :
    stack f x l = f l x := rfl

theorem orbit_center (u : Section (ι × κ)) :
    discreteSlash (orbitSteps p q) u = orbitSlash p q u := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  rw [discreteSlash_apply,Fin.sum_univ_four,center_x,center_y,center_z,center_t]
  apply PiLp.ext
  intro l
  have x (b : Bool) (k : Fin 4) : firstPlane p b (entry k u) (i,j) =
      (if b then ((u (p.forward.symm i,j) k - u (p.forward i,j) k)/2)
       else ((u (p.forward i,j) k - u (p.forward.symm i,j) k)/2)) +
       (Real.sin (angle (p.level i)):ℂ)*u (i,j) k := by cases b <;> rfl
  have y (b : Bool) (k : Fin 4) : secondPlane q b (entry k u) (i,j) =
      (if b then ((u (i,q.forward.symm j) k - u (i,q.forward j) k)/2)
       else ((u (i,q.forward j) k - u (i,q.forward.symm j) k)/2)) +
       (Real.sin (angle (q.level j)):ℂ)*u (i,j) k := by cases b <;> rfl
  rw [orbitSlash,stack_point]
  fin_cases l <;> simp [gamma,g1,g2,g3,g4,x,y,←mul_assoc,Complex.I_mul_I] <;> ring

theorem lap_x (u : Section (ι × κ)) (i : ι) (j : κ) :
    laplace (orbitSteps p q 0) u (i,j) =
      u (p.forward i,j)-(2:ℂ) • u (i,j)+u (p.forward.symm i,j) := by
  change (1:ℂ) • u (p.forward i,j) - (2:ℂ) • u (i,j) + (1:ℂ)⁻¹ • u (p.forward.symm i,j) = _
  rw [one_smul,inv_one,one_smul]

theorem lap_z (u : Section (ι × κ)) (i : ι) (j : κ) :
    laplace (orbitSteps p q 2) u (i,j) =
      u (i,q.forward j)-(2:ℂ) • u (i,j)+u (i,q.forward.symm j) := by
  change (1:ℂ) • u (i,q.forward j) - (2:ℂ) • u (i,j) + (1:ℂ)⁻¹ • u (i,q.forward.symm j) = _
  rw [one_smul,inv_one,one_smul]

theorem lap_y (u : Section (ι × κ)) (i : ι) (j : κ) :
    laplace (orbitSteps p q 1) u (i,j) = (-(diagonal (p.level i):ℂ)) • u (i,j) := by
  change turnPhase (p.level i) • u (i,j) - (2:ℂ) • u (i,j) +
    (turnPhase (p.level i))⁻¹ • u (i,j) = _
  rw [←sub_smul,←add_smul,turn_cosine]

theorem lap_t (u : Section (ι × κ)) (i : ι) (j : κ) :
    laplace (orbitSteps p q 3) u (i,j) = (-(diagonal (q.level j):ℂ)) • u (i,j) := by
  change turnPhase (q.level j) • u (i,j) - (2:ℂ) • u (i,j) +
    (turnPhase (q.level j))⁻¹ • u (i,j) = _
  rw [←sub_smul,←add_smul,turn_cosine]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.stack_point
#print axioms XuGap.MagneticGrid.orbit_center
#print axioms XuGap.MagneticGrid.lap_x
#print axioms XuGap.MagneticGrid.lap_z
#print axioms XuGap.MagneticGrid.lap_y
#print axioms XuGap.MagneticGrid.lap_t
