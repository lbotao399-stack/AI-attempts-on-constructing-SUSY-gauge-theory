import CommonRing.RotationExact
import XuGap.NativeRingNeutralRank947

/-! The charge-zero block and the two measured shell coefficients, in one common space. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y]

open XuGap.NativeRingNeutralRank947

structure NeutralShell (E Y : Type)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [AddCommGroup Y] [Module ℂ Y] where
  G : Type
  [group : Group G]
  [measurable : MeasurableSpace G]
  [mul : MeasurableMul G]
  μ : Measure G
  [prob : IsProbabilityMeasure μ]
  [invariant : μ.IsMulLeftInvariant]
  act : G →* Module.End ℂ E
  hint : ∀ x, Integrable (fun g => act g x) μ
  N : Submodule ℂ E
  neutral : ∀ x, (∀ g, act g x = x) → x ∈ N
  F : Type
  [fg : AddCommGroup F]
  [fm : Module ℂ F]
  b : Y →ₗ[ℂ] N
  q : E →ₗ[ℂ] F
  I : Type
  test : I → F →ₗ[ℂ] ℂ
  detect : ∀ x, (∀ i, test i x = 0) → x = 0
  E0 : Type
  [freeGroup : AddCommGroup E0]
  [freeModule : Module ℂ E0]
  T : Submodule ℂ (Fin 3 → ℂ)
  rank : Module.finrank ℂ T = 2
  forbidden : ∀ t ∈ T, (-4 : ℂ) * t 1 = 0
  L : (Fin 3 → ℂ) →ₗ[ℂ] E0
  S2 : E0
  B0 : Submodule ℂ E0
  Z0 : Submodule ℂ E0
  B_lim : Submodule ℂ E0
  Z_lim : Submodule ℂ E0
  linear : L pureU = (-6 : ℂ) • S2
  hits : ∀ t ∈ T, L t ∈ B_lim
  free : Z0 = B0 ⊔ ℂ ∙ S2
  image : B0 ≤ B_lim
  chain : B_lim ≤ Z_lim
  cycles : Z_lim ≤ Z0
  bdim : Module.finrank ℂ B_lim = Module.finrank ℂ (LinearMap.range b)
  zdim : Module.finrank ℂ Z_lim = Module.finrank ℂ (LinearMap.ker (q.comp N.subtype))

variable (S : NeutralShell E Y)
attribute [local instance] NeutralShell.fg NeutralShell.fm

omit [FiniteDimensional ℂ E] in
def NeutralShell.variation : Y →ₗ[ℂ] E := S.N.subtype.comp S.b

def NeutralShell.project : Module.End ℂ E := by
  letI := S.group
  letI := S.measurable
  exact commonRotationMean S.μ S.act S.hint

theorem NeutralShell.exactness (square : (S.q.comp S.N.subtype).comp S.b = 0) :
    LinearMap.range S.b = LinearMap.ker (S.q.comp S.N.subtype) := by
  letI := S.freeGroup
  letI := S.freeModule
  exact (actual_neutral_exact_from_shells S.T S.rank S.forbidden S.L S.S2
    S.B0 S.Z0 S.B_lim S.Z_lim S.linear S.hits S.free S.image S.chain S.cycles
    S.b _ square S.bdim S.zdim).1

#print axioms XuGap.NativeSchwartz.NeutralShell
#print axioms XuGap.NativeSchwartz.NeutralShell.variation
#print axioms XuGap.NativeSchwartz.NeutralShell.project
#print axioms XuGap.NativeSchwartz.NeutralShell.exactness
end XuGap.NativeSchwartz
