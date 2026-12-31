import ActualSelectedOSCarrier432

/-! Exact two-sided heat and finite compact profile partition
assembly, on the actual selected word carrier. No unheated point
operator. Each local slab map has norm supplied by the actual
dyadic separated-word source. -/
namespace TargetReconstruction.Reconstruction.ActualSelected
open Paper Complex
open scoped BigOperators InnerProductSpace ComplexConjugate
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {J : Type} [Fintype J]

/-- The actual two leftover heat factors have nonnegative times
when the compact profile piece lies within central slab margin.
Physical time convention target y3=-x4: tL=ε−ξ−η/2, tR=ε+ξ−η/2.
Their sum plus the local slab width equals total 2ε. -/
theorem actualSlabMargins (ε η ξ : ℝ) (hε : 0<ε)
    (hη : 0<η) (hwidth : η≤ε/4) (hξ : |ξ|≤ε/2+η/4) :
    0≤ε-ξ-η/2 ∧ 0≤ε+ξ-η/2 ∧
      (ε-ξ-η/2)+(ε+ξ-η/2)+η=2*ε := by
  constructor
  · have h := (le_abs_self ξ).trans hξ
    linarith
  constructor
  · have h := (neg_le_abs ξ).trans hξ
    linarith
  · ring

/-- Exact finite partition operator. A_j is the locally supported
central slab insertion (actual two-sided dyadic source).
L_j and R_j are leftover actual heat contractions. -/
def actualPatchOperator (A L R : J→H→ₗ[ℂ] H) : H→ₗ[ℂ] H :=
  ∑ j,L j * A j * R j

theorem actualPatchOperatorNorm (A L R : J→H→ₗ[ℂ] H)
    (D : J→ℝ) (hD : ∀ j,0≤D j)
    (hA : ∀ j ψ,‖A j ψ‖≤D j*‖ψ‖)
    (hL : ∀ j ψ,‖L j ψ‖≤‖ψ‖)
    (hR : ∀ j ψ,‖R j ψ‖≤‖ψ‖) (ψ : H) :
    ‖actualPatchOperator A L R ψ‖≤(∑ j,D j)*‖ψ‖ := by
  unfold actualPatchOperator
  simp only [LinearMap.sum_apply,LinearMap.mul_apply]
  calc
    _ ≤ ∑ j,‖L j (A j (R j ψ))‖ := norm_sum_le _ _
    _ ≤ ∑ j,D j*‖ψ‖ := Finset.sum_le_sum fun j _ =>
      (hL j _).trans ((hA j _).trans
        (mul_le_mul_of_nonneg_left (hR j ψ) (hD j)))
    _ = _ := by rw [Finset.sum_mul]

/-- Actual finite compact profile matrix rows assemble on the
same selected word Gram carrier. The local source row includes
literal target shifted test and the two leftover heat factors.
No separate Hilbert vector is created per patch. -/
theorem actualPatchOperatorRead (G : Points V) (vec : Word V→H)
    (A L R : J→H→ₗ[ℂ] H) (v : V)
    (f : Test) (part : J→Test) (e e' w u : Word V)
    (actualProfileValue : value G (e++(v,f)::e') =
      ∑ j,value G (e++(v,part j)::e'))
    (localRead : ∀ j,value G (e++(v,part j)::e')=
      ⟪vec w,L j (A j (R j (vec u)))⟫_ℂ) :
    value G (e++(v,f)::e') =
      ⟪vec w,actualPatchOperator A L R (vec u)⟫_ℂ := by
  rw [actualProfileValue]
  unfold actualPatchOperator
  simp only [LinearMap.sum_apply,LinearMap.mul_apply,inner_sum]
  exact Finset.sum_congr rfl fun j _=>localRead j

/-- Literal ε^-N Schwarz seminorm energy estimate after exact
finite local patch sum. The sum of the actual local profile
majorants (spatial summability/time partition derivatives) is
the only geometric profile operand. -/
theorem actualPatchSchwartzBound
    (A L R : J→H→ₗ[ℂ] H) (D : J→ℝ) (hD : ∀ j,0≤D j)
    (hA : ∀ j ψ,‖A j ψ‖≤D j*‖ψ‖)
    (hL : ∀ j ψ,‖L j ψ‖≤‖ψ‖) (hR : ∀ j ψ,‖R j ψ‖≤‖ψ‖)
    (f : Test) (ε C : ℝ) (N : ℕ) (s : Finset (ℕ×ℕ))
    (hprofile : ∑ j,D j ≤ C/ε^N*s.sup (schwartzSeminormFamily ℂ Space ℂ) f) :
    ∀ ψ,‖actualPatchOperator A L R ψ‖≤
      (C/ε^N*s.sup (schwartzSeminormFamily ℂ Space ℂ) f)*‖ψ‖ := by
  intro ψ
  exact (actualPatchOperatorNorm A L R D hD hA hL hR ψ).trans
    (mul_le_mul_of_nonneg_right hprofile (norm_nonneg _))

end
end TargetReconstruction.Reconstruction.ActualSelected
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualSlabMargins
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualPatchOperatorNorm
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualPatchOperatorRead
