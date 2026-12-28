import XuGap.WeakOrigin

/-!
# A compressed point operator detected by its original weak smears
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {U : H →ₗ[ℂ] D}
    {a b : SpaceTest → Module.End ℂ D} {A B : H →L[ℂ] H}


def OriginCompression (U : H →ₗ[ℂ] D) (a : SpaceTest → Module.End ℂ D)
    (A : H →L[ℂ] H) : Prop :=
  ∀ x y, OriginValue (fun f => ⟪U x,a f (U y)⟫_ℂ) ⟪x,A y⟫_ℂ

theorem OriginCompression.unique (h : OriginCompression U a A) (g : OriginCompression U b B)
    (e : ∀ f : SpaceTest, HasCompactSupport ⇑f → a f = b f) : A = B := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  exact (h x y).eq (g x y) (fun f hf => by rw [e f hf])

theorem OriginCompression.empty (U : H →ₗ[ℂ] D) : OriginCompression U (fun _ => 0) 0 := by
  intro x y
  simpa only [ContinuousLinearMap.zero_apply,LinearMap.zero_apply,inner_zero_right] using
    OriginValue.empty

theorem OriginCompression.add (h : OriginCompression U a A) (g : OriginCompression U b B) :
    OriginCompression U (fun f => a f + b f) (A+B) := by
  intro x y
  simp only [LinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_right]
  exact (h x y).plus (g x y)

theorem OriginCompression.sub (h : OriginCompression U a A) (g : OriginCompression U b B) :
    OriginCompression U (fun f => a f - b f) (A-B) := by
  intro x y
  simp only [LinearMap.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_right]
  exact (h x y).minus (g x y)

theorem OriginCompression.smul (h : OriginCompression U a A) (c : ℂ) :
    OriginCompression U (fun f => c • a f) (c • A) := by
  intro x y
  simp only [LinearMap.smul_apply,ContinuousLinearMap.smul_apply,inner_smul_right]
  exact (h x y).times c

variable [CompleteSpace H]

/-- A generator and its adjoint preserve the finite band. -/
structure BandGenerator (U : H →ₗ[ℂ] D) (q : Module.End ℂ D) (Q : H →L[ℂ] H) : Prop where
  right : ∀ x, U (Q x) = q (U x)
  left : ∀ x y, ⟪U (ContinuousLinearMap.adjoint Q x),y⟫_ℂ = ⟪U x,q y⟫_ℂ

variable {q : Module.End ℂ D} {Q : H →L[ℂ] H}

theorem OriginCompression.right (h : OriginCompression U a A) (g : BandGenerator U q Q) :
    OriginCompression U (fun f => a f * q) (A*Q) := by
  intro x y
  simpa only [g.right,ContinuousLinearMap.mul_apply,Module.End.mul_apply] using h x (Q y)

theorem OriginCompression.left (h : OriginCompression U a A) (g : BandGenerator U q Q) :
    OriginCompression U (fun f => q * a f) (Q*A) := by
  intro x y
  have t := h (ContinuousLinearMap.adjoint Q x) y
  simp only [g.left,ContinuousLinearMap.adjoint_inner_left] at t
  exact t

#print axioms XuGap.OriginCompression.unique
#print axioms XuGap.OriginCompression.empty
#print axioms XuGap.OriginCompression.add
#print axioms XuGap.OriginCompression.sub
#print axioms XuGap.OriginCompression.smul
#print axioms XuGap.OriginCompression.right
#print axioms XuGap.OriginCompression.left

end XuGap
