import LocalBounds.ScalarAction

/-!
# One vacuum identification fixes every scalar label

Only one real compact smear of unit integral is needed. Its vacuum
expectation selects which root is the physical scalar expectation.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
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
local notation "OpH" => H →L[ℂ] H


def Compose.scalarVacuum (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (v : ℂ) : Prop :=
  ∃ f : hookTests.compact, (∫ x, (hookTests.val f x : ℂ)) = 1 ∧
    ⟪s.Ω,(M.fz (encode f)).scalar s.Ω⟫_ℂ = v

theorem Compose.scalar_center (loc : F.Local g q.positive hookTests)
    (hv : scalarVacuum M encode v)
    {i : Λ} (hs : ∀ f, (F.read g q.positive hookTests i f).act = scalarTest M encode v f) :
    (F.point i).form s.Ω s.Ω = 0 := by
  obtain ⟨f,hf,hv⟩ := hv
  let U := F.build g q.positive hookTests loc
  have he : (F.read g q.positive hookTests i f).act = U.smear i f := by
    change _ = (U.generator i f).act
    rw [PointFamily.generator]
  have ht := U.weak i f s.Ω s.Ω
  have fix (x : Spacetime) : m.move x s.Ω = s.Ω := Subtype.ext (ground_fixed g x)
  rw [← he,hs,scalarTest,hf,mul_one,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    s.unit,hv] at ht
  simp only [fix,integral_mul_const,hf,one_mul,Complex.ofReal_one,one_pow,mul_one,sub_self] at ht
  rw [← (F.point i).regular_fixed (le_refl (0:ℝ)) (s.fix le_rfl) (s.fix le_rfl)]
  simpa using ht.symm

#print axioms XuGap.Compose.scalar_center
end XuGap
