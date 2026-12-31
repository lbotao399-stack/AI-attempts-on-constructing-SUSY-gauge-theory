import ChargeLimit.IntrinsicTarget

/-! Measurability at fixed indices is a consequence of ordered
measurability. The limit operations at the boundary are justified
by Wightman reconstruction sector by sector. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {U : S → Data}

lemma measurable_reading {F : Data → ℂ} (hd : MeasuredData P U)
    (hw : ∀ᵐ s ∂P, WightmanData (U s)) (hf : F ∈ readings n) :
    AEMeasurable (fun s => F (U s)) P := by
  induction hf using Submodule.span_induction with
  | zero => exact aemeasurable_const
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul c _ _ hx => exact aemeasurable_const.mul hx
  | mem _ hu =>
    obtain ⟨u,hu,_,rfl⟩ := hu
    exact (hd.compact hw hu).aemeasurable

lemma measurable_div (hd : MeasuredData P U) (p : Slot B) (z y : ℂ) :
    AEMeasurable (fun s => p.read (U s) z y) P := by
  unfold Slot.read divergenceTest
  refine Finset.aemeasurable_fun_sum _ fun μ _ => Finset.aemeasurable_fun_sum _ fun d _ => ?_
  exact aemeasurable_const.mul (hd _ _ (diff_supported p.ordered _)).aemeasurable

structure Measured (P : Measure S) (r : S → Six) : Prop where
  divS : AEMeasurable (fun s => (r s).divS) P
  divT : AEMeasurable (fun s => (r s).divT) P
  weight : AEMeasurable (fun s => (r s).weight) P
  energy : AEMeasurable (fun s => (r s).energy) P
  actS : AEMeasurable (fun s => (r s).actS) P
  actT : AEMeasurable (fun s => (r s).actT) P

lemma measured (hd : MeasuredData P U) (hw : ∀ᵐ s ∂P, WightmanData (U s)) (i : Index B) :
    Measured P (fun s => sample (U s) i) := by
  refine ⟨measurable_div hd _ _ _,measurable_div hd _ _ _,?_,?_,?_,?_⟩
  · exact measurable_reading hd hw (finite_reading
      (norm_length i.2.1 (supported.compact i.2.inside)))
  · exact measurable_reading hd hw (finite_reading
      (derivative_length i.2.1 (supported.compact i.2.inside)))
  · exact measurable_reading hd hw (finite_reading
      (action_length 1 0 i.2.1 i.2.2.1 (supported.compact i.2.inside)))
  exact measurable_reading hd hw (finite_reading
    (action_length 0 1 i.2.1 i.2.2.1 (supported.compact i.2.inside)))

end ChargeLimit.Intrinsic
