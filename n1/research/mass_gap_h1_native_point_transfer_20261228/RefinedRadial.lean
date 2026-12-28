import D4Bridge.RefinedSlices
import D4Bridge.FixedIntegral
import XuGap.LineFrame

/-! At a fixed logarithmic radius, the uniform estimate at scale
exp(-t) loses four powers from the normalization of the measured radial
product and gains three from the energy change. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} {x : Spatial} {u z : WeylPair} {f b s : V}
    {χ : CompactTransfer} {R : ℝ} {v : ℂ} {w : Momentum}

omit [CompleteSpace H] in
theorem fine_rescale {E t s K : ℝ} {Y : H →L[ℂ] H}
    (a : ‖(↑(Real.exp t^(4:ℝ)) : ℂ) • Y‖ ≤ K * (Real.exp t*E)^(3:ℝ) * s^((5:ℝ)/2)) :
    ‖Y‖ ≤ K * E^(3:ℝ) * s^((5:ℝ)/2) * Real.exp (-t) := by
  have h := Real.exp_pos t
  rw [norm_smul (↑(Real.exp t^(4:ℝ)) : ℂ) Y,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at a
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos h (4:ℝ))
  refine a.trans_eq ?_
  rw [Real.exp_neg,show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.rpow_natCast,
    show (3:ℝ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  field_simp
  ring

theorem fine_radial (r : fineOdd Z) (hx : x ≠ 0) (hu : spinRay u 0 = 1)
    (p : TransferPatch χ (spinRay u) R)
    (L : LineFrame C x u f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b) :
    sharpRadial (C.outerM χ x f u b) := by
  obtain ⟨K,hK,h⟩ := fine_even_weight r p hu (L.even hx)
  refine ⟨K,hK,fun δ hδ hδ' t ht => ?_⟩
  have k : Tendsto (fun E : ℝ => Real.exp t*E) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := Real.exp t)).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with E he using mul_pos (Real.exp_pos t) he
  filter_upwards [self_mem_nhdsWithin,
    k.eventually (h (scaleOf (Real.exp t)⁻¹) δ hδ hδ')] with E he a
  change ‖shellRead χ.test (δ*(Real.exp t*E))
    (radialTranslate J (C.scaledM x f (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u)) b) t (Real.exp t*E))‖ ≤ _ at a
  rw [Z.radial_read _ _ he ht, C.scaledM_eq _ _ _ _ _ ht,map_smul] at a
  exact fine_rescale a

#print axioms XuGap.NativeSchwartz.fine_rescale
#print axioms XuGap.NativeSchwartz.fine_radial
end XuGap.NativeSchwartz
