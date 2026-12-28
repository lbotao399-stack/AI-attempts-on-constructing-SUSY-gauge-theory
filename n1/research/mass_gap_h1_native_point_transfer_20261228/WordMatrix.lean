import D4Bridge.PhysicalStress

/-! Vacuum word pairs detect endomorphisms with a common-domain
adjoint. The extension from word vectors uses only Hilbert-space continuity
of inner products. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : UnitResolution H} (F : ContinuumFields R ι)

theorem matrix_detects (hc : F.cyclic) {x y : H}
    (h : ∀ w, ⟪(F.word w : H),x⟫_ℂ = ⟪(F.word w : H),y⟫_ℂ) : x = y := by
  apply ext_inner_left ℂ
  intro u
  let E := {a : H | ⟪a,x⟫_ℂ = ⟪a,y⟫_ℂ}
  have he : IsClosed E :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  refine (show u ∈ E from closure_minimal ?_ he (F.word_dense hc u))
  intro a ha
  change ⟪a,x⟫_ℂ = ⟪a,y⟫_ℂ
  induction ha using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨w,rfl⟩ := ht
    exact h w
  | zero => rw [inner_zero_left,inner_zero_left]
  | add a b _ _ ha hb => rw [inner_add_left,inner_add_left,ha,hb]
  | smul z a _ ha => rw [inner_smul_left,inner_smul_left,ha]

def wordMatrix (A : Module.End ℂ R.smooth) (u v : List (F.fields univ)) : ℂ :=
  ⟪F.word u,A (F.word v)⟫_ℂ

theorem matrix_ext (hc : F.cyclic)
    {A B A' B' : Module.End ℂ R.smooth} (ha : CoreAdjoint A A') (hb : CoreAdjoint B B')
    (h : ∀ u v, wordMatrix F A u v = wordMatrix F B u v) : A = B := by
  have ket (w) : A (F.word w) = B (F.word w) :=
    Subtype.ext (matrix_detects F hc fun u => h u w)
  have dag (y) : A' y = B' y := by
    apply Subtype.ext
    apply matrix_detects F hc
    intro w
    change ⟪F.word w,A' y⟫_ℂ = ⟪F.word w,B' y⟫_ℂ
    rw [← ha,← hb,ket]
  exact LinearMap.ext fun x => ext_inner_right ℂ fun y => by rw [ha,hb,dag]

#print axioms XuGap.NativeSchwartz.matrix_detects
#print axioms XuGap.NativeSchwartz.wordMatrix
#print axioms XuGap.NativeSchwartz.matrix_ext
end XuGap.NativeSchwartz
