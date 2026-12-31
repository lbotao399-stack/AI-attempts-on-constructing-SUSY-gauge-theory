import ChargeLimit.ReducedBoundary
import ChargeLimit.ReducedCorrelation
import ChargeLimit.CountedSigned

/-! All-order signed convergence and absolute integrability from
countably sampled independent components. The proof transports
integrability even if the limiting family has no finite rank. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Coordinates
open Physical Ordered
variable {k : ℕ} {S : Type} [MeasurableSpace S]
    {L : Regulators} {P : Measure S} {D : S → Data}

def shrink (L : Regulators) : Regulators :=
  { L with Z := fun n => expand (contract (L.Z n)) }

lemma shrink_scaling (h : L.Scaling) : (shrink L).Scaling :=
  ⟨h.cutoff,h.positive,h.spacing,h.period,h.coupling,
    fun n => expand_graded (contract_graded (h.parity n))⟩

lemma shrink_reading (L : Regulators) (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)) (m : ℕ) :
    (shrink L).correlation l f m = coeff l * L.correlation (primary l) f m :=
  correlation_contract (N:=L.N m) (L.Z m) l (L.a m) (L.β m) L.c _

lemma data_reduction {D : Data} (h : WightmanData D) (l : Fin k → Paper.Field)
    {f : 𝓢(Points k,ℂ)} (hf : TimeOrdered f) :
    D.get l f = coeff l * D.get (primary l) f := by
  obtain ⟨T,W,ha⟩ := (reconstruct_iff _).mp h
  rw [ha _ l f hf,ha _ (primary l) f hf]
  exact schwinger_reduction W l f hf

structure Independent (L : Regulators) (P : Measure S) (D : S → Data) : Prop extends L.Scaling where
  probability : IsProbabilityMeasure P
  bounds : ∀ {k} (v : Fin k → Label) n, SampleBound (L.restrict (labels v) n)
  absolute : ∀ {k} (v : Fin k → Label) n,
    OnSamples P (fun s (f : localTests k n) => (D s).get (labels v) f.val)
  limit : ∀ {k} (v : Fin k → Label) n i,
    Tendsto (L.correlation (labels v) (sampleAt k n i).val) atTop
      (𝓝 ((averageData P D).get (labels v) (sampleAt k n i).val))

theorem independent_of_counted (h : CountedSigned L P D) : Independent (shrink L) P D := by
  refine ⟨shrink_scaling h.toScaling,h.probability,?_,fun v => h.absolute (labels v),?_⟩
  · intro k v n
    apply sampleBound_iff.mpr
    intro f
    obtain ⟨C,hC⟩ := sampleBound_iff.mp (h.bounds (labels v) n) f
    exact ⟨C,fun m => by
      rw [Regulators.restrict_apply,shrink_reading,coeff_labels,one_mul,primary_labels]
      exact hC m⟩
  intro k v n i
  refine (h.limit (labels v) n i).congr fun m => ?_
  rw [shrink_reading,coeff_labels,one_mul,primary_labels]

theorem Independent.counted (h : Independent L P D)
    (hd : ∀ᵐ s ∂P, WightmanData (D s)) : CountedSigned (shrink L) P D := by
  have hc : ∀ᵐ s ∂P, LocalLinear (D s) := hd.mono fun _ g => g.regular.localLinear
  refine ⟨shrink_scaling h.toScaling,h.probability,?_,?_,?_⟩
  · intro k l n
    apply sampleBound_iff.mpr
    intro f
    obtain ⟨C,hC⟩ := sampleBound_iff.mp (h.bounds (pick ∘ l) n) f
    refine ⟨‖coeff l‖ * C,fun m => ?_⟩
    rw [Regulators.restrict_apply,shrink_reading,norm_mul]
    exact mul_le_mul_of_nonneg_left (hC m) (norm_nonneg _)
  · intro k l n
    apply (local_family hc l n).samples_iff.mpr
    intro f
    have hi := (local_family hc (primary l) n).samples_iff.mp (h.absolute (pick ∘ l) n) f
    exact (hi.const_mul (coeff l)).congr
      (hd.mono fun _ hw => (data_reduction hw l (local_order f)).symm)
  intro k l n i
  have he : (averageData P D).get l (sampleAt k n i).val =
      coeff l * (averageData P D).get (primary l) (sampleAt k n i).val := by
    change (∫ s, (D s).get l _ ∂P) = _ * ∫ s, (D s).get (primary l) _ ∂P
    rw [← integral_const_mul]
    exact integral_congr_ae (hd.mono fun _ hw => data_reduction hw l (local_order _))
  rw [he]
  exact ((h.limit (pick ∘ l) n i).const_mul (coeff l)).congr fun m =>
    (shrink_reading L l _ m).symm

theorem Independent.signed (h : Independent L P D)
    (hd : ∀ᵐ s ∂P, WightmanData (D s)) : SignedLimits (shrink L) P D :=
  (h.counted hd).signed (hd.mono fun _ hw => hw.regular.localLinear)

end ChargeLimit.Coordinates
