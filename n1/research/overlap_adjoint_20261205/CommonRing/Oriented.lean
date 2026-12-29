import CommonRing.SeparatedVariation

/-! Match the constant and centered coefficient in the common quotient at each direction. The measured probes need only separate points. -/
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

def radialReading {U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (c : FinitePart) (D : ℝ → U →ₗ[ℂ] V)
    (l : V →ₗ[ℂ] ℂ) : U →ₗ[ℂ] ℂ where
  toFun a := c.value (fun t => l (D t a))
  map_add' a b := by
    simp only [map_add]
    exact map_add c.value (fun t => l (D t a)) (fun t => l (D t b))
  map_smul' z a := by
    change c.value (fun t => l (D t (z • a))) = _
    simp only [map_smul,RingHom.id_apply]
    exact map_smul c.value z (fun t => l (D t a))

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    {J : Type} (test : J → (ℂ × E) →ₗ[ℂ] ℂ)
    (detect : ∀ v, (∀ i, test i v = 0) → v = 0)

omit [FiniteDimensional ℂ U] in
include detect in
theorem oriented_agreement (c : FinitePart) (D : ℝ → E)
    (K : ℝ → U →ₗ[ℂ] ℂ × E) (p : U) (g : S.G)
    (h : ∀ i, Tendsto (fun t =>
      test i (K t p) - test i (ξ, S.act g (D t))) atTop (𝓝 0))
    (x : E) (hx : ∀ l : E →ₗ[ℂ] ℂ, c.value (fun t => l (D t)) = l x)
    (l : (ℂ × E) →ₗ[ℂ] ℂ) :
    radialReading c K l p = l (ξ, S.act g x) := by
  obtain ⟨v,hv⟩ := common_finite_part c (fun t => K t p)
  have eq : v = (ξ, S.act g x) := by
    apply sub_eq_zero.mp
    apply detect
    intro i
    rw [map_sub,← hv,sub_eq_zero,equal_part_of_difference c (h i)]
    let a := (test i).comp ((LinearMap.inr ℂ ℂ E).comp (S.act g))
    have aux (w : E) : test i (ξ, S.act g w) = test i (ξ,0) + a w :=
      by simpa only [Prod.mk_add_mk,add_zero,zero_add] using
        map_add (test i) (ξ,0) (0, S.act g w)
    simp_rw [aux]
    exact (map_add c.value (fun _ => test i (ξ,0)) (fun t => a (D t))).trans
      (congrArg₂ (· + ·) (c.limit tendsto_const_nhds) (hx a))
  exact (hv l).trans (congrArg l eq)

#print axioms XuGap.NativeSchwartz.radialReading
#print axioms XuGap.NativeSchwartz.oriented_agreement
end XuGap.NativeSchwartz
