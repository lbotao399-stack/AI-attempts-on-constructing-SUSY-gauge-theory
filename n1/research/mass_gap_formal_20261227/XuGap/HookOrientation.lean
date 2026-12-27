import XuGap.HookAdjoint

/-!
# The second Weyl frame uses the same translations in transposed coordinates
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}
    {P B : ℝ → H →L[ℂ] H} {o : D} {T : ShellTranslations P (o : H)}
    {r : EnergyCut (G.P 0) B} {X : V →ₗ[ℂ] ℝ → H →L[ℂ] H}
    {A A' : CompressedSpinor H} {v : ℂ} {S κ : ℝ} {l : ℂ} {U : SpinStress V}

theorem pauliFlip_ray (u : WeylPair) : pauliFlip (spinRay u) = spinRay (conj u) := by
  apply ext_inner_left ℝ
  intro k
  rw [← pauliFlip_twice k,pauliFlip.inner_map_map,pauliFlip_twice]
  apply Complex.ofReal_injective
  rw [spinRay_pair,spinRay_pair,pauliFlip_symbol,starRingEnd_self_apply]

theorem PointMultiplet.swap_direction (F : PointMultiplet G V τ) (v : V) (u z : WeylPair) :
    F.leftHook.direction v u z = F.rightHook.direction v z u := by
  simp only [HookFrame.direction,PointMultiplet.leftHook,PointMultiplet.rightHook,
    spinColumn,LinearMap.coe_mk,AddHom.coe_mk,spinEval,LinearMap.add_apply,LinearMap.smul_apply]
  module

theorem HookOrbit.other (h : HookOrbit F.rightHook T X A (G.bandQ r) (-1/(2*F.cX)))
    (hc : F.cX ≠ 0)
    (ha : ∀ i z, A' (spinUnit i) z z =
      (-1/(2*conj F.cX)) • X (F.leftHook.q z (F.leftHook.j i z)))
    (hb : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ b z x,
      T.shift E x (X (F.bar b (F.leftHook.currentCurl z)) E) =
        bandAct (G.bandBar r b E) true (T.shift E x (X (F.leftHook.currentCurl z) E))) :
    HookOrbit F.leftHook T.reflect X A' (G.bandBar r) (-1/(2*conj F.cX)) := by
  refine ⟨?_,ha,?_,?_⟩
  · simp [hc]
  · intro E he hu w u x
    have a := h.derivative E he hu w (conj u) (pauliFlip x)
    rw [F.swap_direction]
    unfold HasLineDerivAt at a ⊢
    simpa only [ShellTranslations.reflect,map_add,map_smul,pauliFlip_ray,
      starRingEnd_self_apply] using a
  · intro E he hu b z x
    exact hb E he hu b z (pauliFlip x)

#print axioms XuGap.pauliFlip_ray
#print axioms XuGap.PointMultiplet.swap_direction
#print axioms XuGap.HookOrbit.other

end XuGap
