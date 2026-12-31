import ChargeLimit.TiedBoundary
import ChargeLimit.TurningSupport
import ChargeLimit.AngularTests
import ChargeLimit.KernelIntegral

/-! After a fixed small rotation the closing gap is an interior
limit for the whole support. Test functions annul any contribution
from the complement, where the chart need not be defined. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Reconstruction
variable {k : ℕ} {D : Data} {l : Fin k → Paper.Field} {f : Fin k → Test} {θ t : ℝ}

lemma permute (σ : Equiv.Perm (Fin k)) (g : Points k → ℂ) :
    (∫ x : Points k, g (x ∘ σ)) = ∫ x, g x :=
  (volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl X)
    (MeasurePreserving.id volume)).integral_comp' g

lemma packet_permute (σ : Equiv.Perm (Fin k)) (f : Fin k → Test) (x : Points k) :
    packet (f ∘ σ) (x ∘ σ) = packet f x := Equiv.prod_comp σ (fun a => f a (x a))

lemma angle_integral (hd : Ordered.Regular D) (he : FixedOrder D l θ)
    (hc : ∀ a, HasCompactSupport (⇑(f a))) (j : Fin k) (ht : 0 ≤ t)
    (σ : Equiv.Perm (Fin k))
    (hw : ∀ x ∈ tsupport (packet f), tied j t 0 (x ∘ σ) ∈ window θ id) :
    Tendsto (fun ε => ∫ x : Points k, packet f x * D.extension l (tied j t ε (x ∘ σ)))
      (𝓝[>] 0) (𝓝 (∫ x : Points k, packet f x * along D l θ id (tied j t 0 (x ∘ σ)))) := by
  let g := fun p : ℝ × Points k => tied j t p.1 (p.2 ∘ σ)
  have hg : Continuous g := (tied_continuous j t).comp
    (continuous_fst.prodMk (continuous_pi fun a => (continuous_apply (σ a)).comp continuous_snd))
  let U := {ε : ℝ | ∀ x ∈ tsupport (packet f), g (ε,x) ∈ window θ id}
  have hu : U ∈ 𝓝 (0:ℝ) := uniform_open (packet_compact hc) (window_open θ id) hg hw
  have hv := Reflection.supported_product (packet_smooth f).continuous
    (along_diff hd l θ id).continuousOn (window_open θ id) (U:=U) hg.continuousOn
    (fun _ h => h)
  let G := fun ε x => packet f x * along D l θ id (g (ε,x))
  have hl : ContinuousOn (fun ε => ∫ x, G ε x) U :=
    continuousOn_integral_of_compact_support (μ:=volume) (f:=G) (packet_compact hc) hv
      (fun _ _ _ hx => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _)
  apply ((hl.continuousAt hu).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hu] with ε hε hU
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [G,g]
  by_cases hx : x ∈ tsupport (packet f)
  · rw [he.extend hd (tied_tube j ht hε _) (hU _ hx)]
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem angle_value (h : Envelope D) (he : FixedOrder D l θ)
    (hc : ∀ a, HasCompactSupport (⇑(f a))) (j : Fin k) (ht : 0 ≤ t)
    (σ : Equiv.Perm (Fin k))
    (hw : ∀ x ∈ tsupport (packet f), tied j t 0 (x ∘ σ) ∈ window θ id) :
    partialMoment D l (f ∘ σ) j t =
      ∫ x : Points k, packet f x * along D l θ id (tied j t 0 (x ∘ σ)) := by
  refine tendsto_nhds_unique_of_eventuallyEq (close_gap h l (f ∘ σ) j ht)
    (angle_integral h.regular he hc j ht σ hw) ?_
  filter_upwards with ε
  rw [← permute σ]
  simp only [packet_permute]

end ChargeLimit.Rotation
