import LocalBounds.Sector
import LocalBounds.Space

/-!
# Complex compact tests in the same real field algebra

Both the real and the imaginary part are evaluated on spacetime
using the fixed coordinate isomorphism. The closure hypothesis will
only be needed on an open enlargement of their common support.
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose
open Continuum (Ops Sector Motion Represents hookTests space)

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

local notation "Test" => SchwartzMap Momentum ℂ
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : Submodule ℂ H}

def Compose.testPart (ℓ : ℂ →L[ℝ] ℝ) (f : Test) : Hook.S :=
  Hook.mk (fun x => ℓ (f (coordinates.symm x)))
    (ℓ.contDiff.comp (f.smooth'.comp coordinates.symm.contDiff))

theorem Compose.part_compact (ℓ : ℂ →L[ℝ] ℝ) {f : Test} (hf : HasCompactSupport (⇑f)) :
    testPart ℓ f ∈ hookTests.compact :=
  (hf.comp_homeomorph coordinates.symm.toHomeomorph).comp_left (map_zero ℓ)

theorem Compose.part_support (ℓ : ℂ →L[ℝ] ℝ) (f : Test) :
    tsupport (testPart ℓ f).val ⊆ coordinates.symm ⁻¹' tsupport (⇑f) := by
  apply closure_minimal _ ((isClosed_tsupport _).preimage coordinates.symm.continuous)
  intro x hx
  apply subset_closure
  change f (coordinates.symm x) ≠ 0
  change ℓ (f (coordinates.symm x)) ≠ 0 at hx
  exact fun h => hx (by rw [h,map_zero])

theorem Compose.open_room {r : ℝ} {f : Test} (hf : tsupport (⇑f) ⊆ Metric.ball 0 r) :
    coordinates.symm ⁻¹' tsupport (⇑f) ⊆ diamond 0 (2*r) := by
  intro x hx
  have h : ‖coordinates.symm x‖ < r := by simpa [Metric.mem_ball] using hf hx
  have q := covector_norm (x 0,Hook.spatial x)
  change ‖coordinates.symm (merge (x 0,Hook.spatial x))‖^2 = (x 0)^2 + ‖space x‖^2 at q
  rw [merge_split] at q
  change |x 0 - (0:Spacetime) 0| + ‖space x - space 0‖ < _
  rw [Pi.zero_apply,sub_zero,map_zero,sub_zero]
  have l : |x 0| ≤ ‖coordinates.symm x‖ :=
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by rw [sq_abs,q]; exact le_add_of_nonneg_right (sq_nonneg _))
  have u : ‖space x‖ ≤ ‖coordinates.symm x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [q]; exact le_add_of_nonneg_left (sq_nonneg _))
  linarith

def Compose.complexField (A : Hook.S → Ops U) (f : Test) : Ops U :=
  A (testPart Complex.reCLM f) + Complex.I • A (testPart Complex.imCLM f)

variable [CompleteSpace H] {s : Sector U} {m : Motion s}
    {A : Hook.S → Ops U} {D : ℝ → H →L[ℂ] H}

theorem Compose.complex_dagger (rep : Represents m hookTests A D) {f : Test}
    (hf : HasCompactSupport (⇑f)) :
    (complexField A f).dagger =
      A (testPart Complex.reCLM f) - Complex.I • A (testPart Complex.imCLM f) := by
  have hr : (A (testPart Complex.reCLM f)).dagger = A (testPart Complex.reCLM f) :=
    rep.symmetric _ (part_compact _ hf)
  have hi : (A (testPart Complex.imCLM f)).dagger = A (testPart Complex.imCLM f) :=
    rep.symmetric _ (part_compact _ hf)
  apply Subtype.ext
  apply (complexField A f).pair.unique
  intro x y
  let R := A (testPart Complex.reCLM f)
  let J := A (testPart Complex.imCLM f)
  change ⟪R.act x + Complex.I • J.act x,y⟫_ℂ =
    ⟪x,R.act y - Complex.I • J.act y⟫_ℂ
  have er : R.dagger = R := hr
  have ei : J.dagger = J := hi
  rw [inner_add_left,inner_sub_right,inner_smul_left,inner_smul_right,R.pair,J.pair,
    er,ei,Complex.conj_I,neg_mul,sub_eq_add_neg]

#print axioms XuGap.Compose.part_compact
#print axioms XuGap.Compose.part_support
#print axioms XuGap.Compose.open_room
#print axioms XuGap.Compose.complex_dagger
end XuGap
