import D4Bridge.RatioIntegral

/-! The spatial estimate on the high band suffices for any low transfer orbit related to it by the stated translation identity. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {A : LorentzAction S Λ} {τ L d E b s R : ℝ} {e : GapScale}
    (P : AdaptedBoost A τ)
    {D Y : ℝ → H →L[ℂ] H} {z : ℂ}
variable [CompleteSpace H]
theorem ratio_insert {θ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1) (hθ : 0 < θ)
    (hd : 0 ≤ d) (hi : L/τ ≤ d)
    (hR : 0 < R) {f : 𝓢(Momentum,ℂ)} (hs : ∀ k, f k ≠ 0 → ‖k‖ ≤ R)
    (Q : Momentum → H →L[ℂ] H) (hq : RegularBand Q)
    (ho : BoostOrbit τ (fun x y => Q (x + P.pull y)))
    (T : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) (U : H →L[ℂ] H) (z : ℂ)
    (rel : ∀ x y, T (Q (x+P.pull y)) =
      S.transport x (z • ratioDown P L (S.transport (spaceVector y) U)))
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ v : H, ‖∫ y, boxKernel spatialKernel (boostWidths τ (R*θ)) 0 y •
        S.transport (spaceVector y) U
          (S.read (actualTransverseCropSymbol d hd (-L) L (-L) L) v)‖ ≤ K*‖v‖) :
    ‖T (shellRead f θ Q)‖ ≤ shellCost f * (‖z‖ * K) := by
  let V (x : Momentum) (y : Spatial) := Q (x + P.pull y)
  let B (y : Spatial) := T (V 0 y)
  have hv : Continuous (Function.uncurry V) :=
    hq.cont.comp (continuous_fst.add
      (((A.position P.g).symm.toLinearMap.continuous_of_finiteDimensional.comp
        spaceVector.continuous).comp continuous_snd))
  obtain ⟨M,hM⟩ := hq.bdd
  have hV (x : Momentum) (y : Spatial) : ‖V x y‖ ≤ M := hM _
  have hc : Continuous B :=
    T.continuous.comp (hv.comp ((continuous_const (y:=(0:Momentum))).prodMk continuous_id))
  have hN (y : Spatial) : ‖B y‖ ≤ ‖T‖*M :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hV 0 y) (norm_nonneg _))
  have hB (y : Spatial) : B y = z • ratioDown P L (S.transport (spaceVector y) U) :=
    (rel 0 y).trans (S.transport_zero _)
  have hv' (x : Momentum) (y : Spatial) : T (V x y) = S.transport x (B y) := by
    rw [hB]
    exact rel x y
  have hg := (boxKernel_integrable spatialKernel (boost_widths_pos ht (mul_pos hR hθ)) 0).1
  have hbox := ratio_integral_bound P ht hu hd hi z U _ hg B
    (spatial_smear_integrable hg hc hN) hB hK h
  have he := actualBoostShell_of_box ht hu hθ hR f hs V ho hv M hV T B hc _ hN hv' _ hbox
  have hv0 : (fun x => V x 0) = Q := by
    funext x
    simp only [V,AdaptedBoost.pull,map_zero,add_zero]
  rwa [hv0] at he

#print axioms XuGap.NativeSchwartz.ratio_insert
end XuGap.NativeSchwartz
