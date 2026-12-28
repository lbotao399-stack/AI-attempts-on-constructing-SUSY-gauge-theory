import LocalBounds.SlotPowers
/-! Spin statistics in the compact tests. The optional sufficient
condition identifies the action of the central matrix on the common
domain with the given Hilbert grading. -/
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
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
variable {n : Spatial} {j : ℝ} {p : Bool}

def Compose.slotStatistics (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (A : SL2 →* (V ≃ₗ[ℂ] V)) : Prop :=
  ∀ (p : Bool) (x : V), A spinCenter x = Continuum.sign p • x → pureSample M encode p x

theorem Compose.center_test (f : Hook.S) : spinTestFunction spinCenter f = f := by
  have fix (x : D2.V) : spinTest spinCenter x = x := by
    apply pauli_injective
    rw [pauli_test]
    simp [spinCenter]
  apply (show Function.Injective Hook.S.val from fun _ _ e => Subtype.ext e)
  funext x
  exact congrArg f.val (fix x)

theorem Compose.center_transpose : spinTranspose spinCenter = spinCenter := by
  apply Subtype.ext
  change (-(1:Mat2))ᵀ = -(1:Mat2)
  simp

theorem Compose.sample_grading (h : sampleLabels M encode label) (p : Bool)
    (x : V) (f : hookTests.compact) (u v : D) :
    ⟪F.grade.core u,M.smear (encode f) p x (F.grade.core v)⟫_ℂ =
      Continuum.sign p * ⟪u,M.smear (encode f) p x v⟫_ℂ := by
  let U := M.smear (encode f) p x
  have b : F.grade.core * U = Continuum.sign p • (U * F.grade.core) := by
    have a := F.grade_smear g q.positive (label p x) (hookTests.schwartz f)
    rw [(h p x).1] at a
    unfold U
    rw [← (h p x).2 f]
    exact a
  have sq : F.grade.core (F.grade.core v) = v :=
    Subtype.ext (DFunLike.congr_fun F.grade.square (v:H))
  have k := DFunLike.congr_fun b (F.grade.core v)
  change F.grade.core (U (F.grade.core v)) = Continuum.sign p • U (F.grade.core (F.grade.core v)) at k
  rw [sq] at k
  have move : ⟪F.grade.core u,U (F.grade.core v)⟫_ℂ =
      ⟪u,F.grade.core (U (F.grade.core v))⟫_ℂ := by
    have a := ContinuousLinearMap.adjoint_inner_right F.grade.Γ (u:H) (U (F.grade.core v) : H)
    rw [F.grade.self] at a
    exact a.symm
  change ⟪F.grade.core u,U (F.grade.core v)⟫_ℂ = _
  rw [move,k,inner_smul_right]

theorem Compose.center_statistics (h : sampleLabels M encode label)
    (cov : slotCovariant T M encode A)
    (center : ∀ y : D, T spinCenter y = F.grade.Γ y) :
    slotStatistics M encode A := by
  intro p x act f
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have a := cov spinCenter (!p) x f u v (F.grade.core u) (F.grade.core v) (center u) (center v)
  rw [center_test,center_transpose,act,map_smul,LinearMap.smul_apply,inner_smul_right,
    sample_grading h] at a
  rw [LinearMap.zero_apply,inner_zero_right]
  cases p
  · simp only [Bool.not_false,Continuum.sign,Bool.false_eq_true,if_true,if_false,neg_mul,one_mul] at a ⊢
    linear_combination -a / 2
  · simp only [Bool.not_true,Continuum.sign,Bool.false_eq_true,if_true,if_false,neg_mul,one_mul] at a ⊢
    linear_combination a / 2

#print axioms XuGap.Compose.center_test
#print axioms XuGap.Compose.center_transpose
#print axioms XuGap.Compose.sample_grading
#print axioms XuGap.Compose.center_statistics
end XuGap
