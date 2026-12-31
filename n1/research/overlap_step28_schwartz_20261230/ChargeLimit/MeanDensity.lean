import ChargeLimit.IntegralForm

/-! Equality of L¹ representatives on a total set propagates to
arbitrary tests. A separate subsequence for each test is enough.
The probability space has no countability or topology requirement. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Ordered
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [FirstCountableTopology E] {S : Type} [MeasurableSpace S] {P : Measure S}

theorem mean_ext (A : E →L[ℂ] Lp ℂ 1 P) (B : S → E →L[ℂ] ℂ)
    {U : Set E} (hd : Dense (Submodule.span ℂ U : Set E))
    (he : ∀ x ∈ U, (fun s => A x s) =ᵐ[P] (fun s => B s x)) (x : E) :
    (fun s => A x s) =ᵐ[P] (fun s => B s x) := by
  let C : Set E := {y | (fun s => A y s) =ᵐ[P] (fun s => B s y)}
  have hc : IsClosed C := by
    apply IsSeqClosed.isClosed
    intro u v hu hv
    obtain ⟨φ,hφ,hp⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((A.continuous.tendsto _).comp hv)).exists_seq_tendsto_ae
    have ht : ∀ᵐ s ∂P, ∀ n, A (u n) s = B s (u n) := ae_all_iff.mpr hu
    filter_upwards [hp,ht] with s hs he'
    have h := ((B s).continuous.tendsto v).comp (hv.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique hs (h.congr' (Eventually.of_forall fun n => (he' _).symm))
  refine closure_minimal (t:=C) ?_ hc (hd x)
  intro y hy
  induction hy using Submodule.span_induction with
  | mem a ha => exact he a ha
  | zero =>
    change (fun s => A 0 s) =ᵐ[P] (fun s => B s 0)
    simp only [map_zero]
    exact Lp.coeFn_zero _ _ _
  | add a b _ _ ia ib =>
    change (fun s => A (a+b) s) =ᵐ[P] (fun s => B s (a+b))
    simp only [map_add]
    exact (Lp.coeFn_add _ _).trans (EventuallyEq.add ia ib)
  | smul z a _ ia =>
    change (fun s => A (z • a) s) =ᵐ[P] (fun s => B s (z • a))
    simp only [map_smul]
    have ha : (fun s => A a s) =ᵐ[P] fun s => B s a := ia
    refine (Lp.coeFn_smul z (A a)).trans ?_
    filter_upwards [ha] with s hs
    exact congrArg (z • ·) hs

end ChargeLimit.Ordered
