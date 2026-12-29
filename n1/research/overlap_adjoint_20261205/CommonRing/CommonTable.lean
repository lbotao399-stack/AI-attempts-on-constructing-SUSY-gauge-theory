import CommonRing.BeforeSector

/-! Two separated expansions of the same raw observations. Neither coefficient is assumed convergent. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {S : NeutralShell E Y} {ξ : ℂ}

structure CommonPairTable (P : SeparatedVariation S ξ) where
  U : Type
  [ug : NormedAddCommGroup U]
  [um : NormedSpace ℂ U]
  [uf : FiniteDimensional ℂ U]
  angle : S.G → U
  hint : Integrable angle S.μ
  mean : U
  hmean : (∫ g, angle g ∂S.μ) = mean
  n : ℕ
  a : Fin n → ℝ → ℂ
  op : Fin n → U →ₗ[ℂ] ℂ × E
  J : Type
  test : J → (ℂ × E) →ₗ[ℂ] ℂ
  detect : ∀ v, (∀ i, test i v = 0) → v = 0
  raw : J → S.G → ℝ → ℂ
  canonical : ∀ g i, Tendsto (fun t => raw i g t -
    test i (ξ,S.act g (P.D t))) atTop (𝓝 0)
  modes : ∀ g i, Tendsto (fun t => raw i g t -
    test i ((∑ j, a j t • op j) (angle g))) atTop (𝓝 0)

attribute [local instance] CommonPairTable.ug CommonPairTable.um CommonPairTable.uf
variable {P : SeparatedVariation S ξ} (T : CommonPairTable P)

theorem CommonPairTable.primitive (c : FinitePart) :
    ∃ y : Y, ∀ l : (ℂ × E) →ₗ[ℂ] ℂ,
      c.value (fun t => l (∑ j, T.a j t • T.op j T.mean)) = l (ξ, S.variation y) := by
  let K (t : ℝ) : T.U →ₗ[ℂ] ℂ × E := ∑ j, T.a j t • T.op j
  have h (g : S.G) (i : T.J) : Tendsto (fun t =>
      T.test i (K t (T.angle g)) - T.test i (ξ,S.act g (P.D t))) atTop (𝓝 0) := by
    simpa only [K,sub_sub_sub_cancel_left,sub_zero] using
      (T.canonical g i).sub (T.modes g i)
  simpa only [K,LinearMap.sum_apply,LinearMap.smul_apply] using
    mean_before_sectors T.test T.detect P K T.angle T.hint T.mean T.hmean h c

#print axioms XuGap.NativeSchwartz.CommonPairTable
#print axioms XuGap.NativeSchwartz.CommonPairTable.primitive
end XuGap.NativeSchwartz
