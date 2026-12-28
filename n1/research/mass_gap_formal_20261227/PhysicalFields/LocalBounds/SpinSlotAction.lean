import LocalBounds.ParitySamples
/-! Linear and conjugate-linear spin columns. The derivative rule follows
by polarizing the mixed supersymmetry relation in the field space. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}

def Compose.spinTranspose (h : SL2) : SL2 :=
  ⟨(h : Mat2)ᵀ,(Matrix.det_transpose _).trans h.property⟩

theorem Compose.spin_transpose_twice (h : SL2) : spinTranspose (spinTranspose h) = h := rfl

def Compose.matrixColumn (h : SL2) (i : Fin 2) : Z :=
  ((h : Mat2) 0 i,(h : Mat2) 1 i)

def Compose.restrictSpin (A : SL2 →* (V ≃ₗ[ℂ] V)) : SU2 →* (V ≃ₗ[ℂ] V) :=
  A.comp rotationGroup.subtype

theorem Compose.spin_mixed (M : PointMultiplet q.physical V τ) (u z : Z) (x : V) :
    D1.barz M z (D1.mix u M.Q x) + D1.mix u M.Q (D1.barz M z x) =
      (2:ℂ) • D1.mix u (D1.pz M z) x := by
  simp only [D1.barz,D1.mix,D1.pz,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  linear_combination (norm := module)
    (u.1*z.1) • M.mixed 0 0 x + (u.1*z.2) • M.mixed 0 1 x +
    (u.2*z.1) • M.mixed 1 0 x + (u.2*z.2) • M.mixed 1 1 x

theorem Compose.spin_mixed_image
    (left : ∀ h i x, A h (M.Q i x) = D1.mix (matrixColumn h i) M.Q (A h x))
    (right : ∀ h j x, A h (M.bar j x) = D1.barz M (bar (matrixColumn h j)) (A h x))
    (h : SL2) (i j : Fin 2) (x : V) :
    A h (M.deriv i j x) =
      D1.mix (matrixColumn h i) (D1.pz M (bar (matrixColumn h j))) (A h x) := by
  have e := congrArg (A h) (M.mixed i j x)
  rw [map_add,map_smul,right,left,left,right,spin_mixed] at e
  exact smul_right_injective V (by norm_num : (2:ℂ) ≠ 0) e.symm

theorem Compose.spin_action_rotations
    (vector : ∀ h i j, A h (M.J i j) =
      D1.mix (matrixColumn h i) (D1.jz M (bar (matrixColumn h j))))
    (left : ∀ h i x, A h (M.Q i x) = D1.mix (matrixColumn h i) M.Q (A h x))
    (right : ∀ h j x, A h (M.bar j x) = D1.barz M (bar (matrixColumn h j)) (A h x)) :
    pointRotations M (restrictSpin A) :=
  ⟨fun r => vector r.val,fun r => right r.val,fun r => spin_mixed_image left right r.val⟩

#print axioms XuGap.Compose.spin_transpose_twice
#print axioms XuGap.Compose.spin_mixed
#print axioms XuGap.Compose.spin_mixed_image
#print axioms XuGap.Compose.spin_action_rotations
end XuGap
