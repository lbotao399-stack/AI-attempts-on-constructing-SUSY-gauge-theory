import ExactContacts.GaugeVolume

/-!
# Neighbourhoods of the entire magnetic gauge orbit
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open scoped Matrix.L2OpNorm
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_norm_one)

theorem chord_right (w u v : SU2) :
    ‖fundamental (u*w) - fundamental (v*w)‖ = ‖fundamental u - fundamental v‖ := by
  have b (x a c : SU2) : ‖fundamental (a*x) - fundamental (c*x)‖ ≤
      ‖fundamental a - fundamental c‖ := by
    rw [fund_mul,fund_mul,←sub_mul]
    exact (norm_mul_le _ _).trans_eq (by rw [fund_norm_one,mul_one])
  refine le_antisymm (b _ _ _) ?_
  simpa using b w⁻¹ (u*w) (v*w)

theorem chord_inverse (u v : SU2) :
    ‖fundamental u⁻¹ - fundamental v⁻¹‖ = ‖fundamental u - fundamental v‖ := by
  rw [← chord_left u,← chord_right v,mul_inv_cancel,inv_mul_cancel_right,one_mul,norm_sub_rev]

def siteBox (g : Site n → SU2) (r : ℝ) : Set (Site n → SU2) :=
  Set.univ.pi fun x => linkBall (g x) r

abbrev siteHaar (n : ℕ) : Measure (Site n → SU2) :=
  Measure.pi fun _ : Site n => gaugeHaar

omit [NeZero n] in
theorem site_volume (g : Site n → SU2) (r : ℝ) :
    (siteHaar n).real (siteBox g r) = linkFraction r ^ (n^4) := by
  have e : Fintype.card (Site n) = n^4 := by simp [Site]; ring
  rw [measureReal_def,siteHaar,siteBox,Measure.pi_pi,ENNReal.toReal_prod,← e,
    ← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_congr rfl fun _ _ => linkBall_equal _ 1 r

variable (U : Config n) (r : ℝ)

def tube : Set (Config n) := {A | ∃ g, gaugeMove g A ∈ patch U r}

theorem tube_invariant (g : Site n → SU2) (A : Config n) :
    gaugeMove g A ∈ tube U r ↔ A ∈ tube U r := by
  constructor
  · rintro ⟨h,t⟩
    exact ⟨h*g,by rwa [gauge_move_mul]⟩
  rintro ⟨h,t⟩
  exact ⟨h*g⁻¹,by rwa [←gauge_move_mul,inv_mul_cancel_right]⟩

theorem patch_tube : patch U r ⊆ tube U r :=
  fun A a => ⟨1,by rwa [gauge_move_one]⟩

theorem tube_open : IsOpen (tube U r) := by
  have a : IsOpen (patch U r) := isOpen_set_pi Set.finite_univ fun _ _ => linkBall_open _ _
  rw [show tube U r = ⋃ g, gaugeMove g ⁻¹' patch U r by ext A; simp [tube]]
  exact isOpen_iUnion fun g => a.preimage
    (gauge_move_continuous.comp (continuous_const.prodMk continuous_id))

end ExactContacts.Marked
