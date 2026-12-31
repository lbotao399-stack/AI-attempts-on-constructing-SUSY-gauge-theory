import ChargeLimit.IntrinsicEstimator
import ChargeLimit.DecodedLaw

/-! A signed-lattice test with no unspecified fit. The limit of
the estimator is explicitly tested for convergence, and Ward
identities on the decoded word functions are still required. -/
noncomputable section
open Paper Filter FourierTransform
open scoped SchwartzMap Topology FourierTransform
namespace ChargeLimit.Intrinsic
open Physical Ordered Tubes Born
open Reconstruction (Patch Envelope envelope_iff envelope_of_spectral)
open Coordinates (Stage nested nested_iff nested_of_limits Track)
variable {k : ℕ} {D E : Data} {L K : Regulators} {B : TestFamily} {P : Patch k}
variable {z y w : ℂ} {F G : Data → ℂ}
open MeasureTheory
open Reconstruction (Charges charges_iff)
variable (B : TestFamily) (A : ∀ k, Patch k) {g : Test}

def result (L : Regulators) := limUnder nested (estimator B (A 2) (A 3) L)

def Numerical (L : Regulators) : Prop :=
  let p := result B A L
  Tendsto (estimator B (A 2) (A 3) L) nested (𝓝 p) ∧
  (∀ᶠ s in nested, Ready s.1 (batch B (A 2) (A 3) L s)) ∧
  p.1 ≠ 0 ∧ 0 < p.2.2 ∧ Charges B A L p.1 p.2.1 (p.2.2:ℂ)

theorem result_eq (h : ChargedLaw L z y w Interacting) :
    result B A L = positive z y w :=
  (estimate_signed B (A 2) (A 3) h).2.limUnder_eq

theorem numerical (h : ChargedLaw L z y w Interacting) : Numerical B A L := by
  have hs := estimate_signed B (A 2) (A 3) h
  have hw := law_nonzero h
  have hp : Ordered.phase w ≠ 0 := left_ne_zero_of_mul ((phase_conj hw).trans_ne one_ne_zero)
  unfold Numerical
  rw [result_eq B A h]
  exact ⟨hs.2,hs.1,mul_ne_zero hp (law_z h),norm_pos_iff.mpr hw,
    (charges_iff B A).mpr (ward_of_law (rephase h) B)⟩

theorem numerical_iff (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g) :
    Numerical B A L ↔ ∃ z y w, WardLimit B L z y w := by
  constructor
  · rintro ⟨_,_,_,_,hc⟩
    exact ⟨_,_,_,(charges_iff B A).mp hc⟩
  rintro ⟨_,_,_,h⟩
  exact numerical B A (h.separated hg hi he)

theorem Numerical.construct (h : Numerical B A L) (hg : Before g)
    (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g) : Paper.SuperYangMills :=
  h.2.2.2.2.construct hg hi he

end ChargeLimit.Intrinsic
