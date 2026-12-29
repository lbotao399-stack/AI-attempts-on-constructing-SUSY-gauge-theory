import CommonRing.ThinCurrent
import CommonRing.SeparatedVariation

/-! The variation in the neutral rank argument is the dotted action of the
current problem. The unit and both scalar insertions live before sector selection. -/
noncomputable section
open MeasureTheory Filter Topology Set
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2000000

variable {E Y V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {A : CurlLine V} (F : ThinCurrent A) (S : NeutralShell E Y) (ξ : ℂ)

structure CommonRead where
  inc : E →ₗ[ℂ] V
  pre : Y →ₗ[ℂ] V
  out : S.F →ₗ[ℂ] V
  faithful : Function.Injective out
  image : ∀ y, inc (S.variation y) = A.bar 1 (pre y)
  next : ∀ x, out (S.q x) = A.bar 1 (inc x)
  nil : ∀ y, A.bar 1 (A.bar 1 (pre y)) = 0
  one : V
  unital : A.bar 1 one = 0
  D : ℝ → E
  W : Type
  word : S.I → W
  vary : S.I → W
  field : W → V →ₗ[ℂ] ℂ
  test : ∀ i z, S.test i z = field (word i) (out z)
  single : ∀ i x, x = one ∨ x ∈ LinearMap.range inc →
    field (word i) (A.bar 1 x) + field (vary i) x = 0
  product : S.G → ℝ → W → V →ₗ[ℂ] V →ₗ[ℂ] ℂ
  ward : ∀ g t i,
    product g t (vary i) F.φ F.φ + product g t (word i) (A.bar 1 F.φ) F.φ +
      product g t (word i) F.φ (A.bar 1 F.φ) = 0
  expansion : ∀ g i, Tendsto (fun t => product g t (vary i) F.φ F.φ -
    ξ * field (vary i) one - field (vary i) (inc (S.act g (D t)))) atTop (𝓝 0)

variable {F S ξ} (C : CommonRead F S ξ)

include C in
omit [FiniteDimensional ℂ E] in
theorem CommonRead.square : (S.q.comp S.N.subtype).comp S.b = 0 := by
  apply LinearMap.ext
  intro y
  change S.q (S.variation y) = 0
  apply C.faithful
  rw [C.next,C.image,C.nil,map_zero]

def CommonRead.separated : SeparatedVariation S ξ where
  square := C.square
  D := C.D
  V := V
  s := F.φ
  q := A.bar 1
  chiral := F.chiral 1
  W := C.W
  word := C.word
  vary := C.vary
  empty w := C.field w C.one
  field w := (C.field w).comp C.inc
  product := C.product
  ward := C.ward
  vacuum i := by
    have h := C.single i C.one (Or.inl rfl)
    rwa [C.unital,map_zero,zero_add] at h
  transfer i x := by
    rw [C.test,C.next]
    exact C.single i _ (Or.inr ⟨x,rfl⟩)
  expansion := C.expansion

#print axioms XuGap.NativeSchwartz.CommonRead
#print axioms XuGap.NativeSchwartz.CommonRead.square
#print axioms XuGap.NativeSchwartz.CommonRead.separated
end XuGap.NativeSchwartz
