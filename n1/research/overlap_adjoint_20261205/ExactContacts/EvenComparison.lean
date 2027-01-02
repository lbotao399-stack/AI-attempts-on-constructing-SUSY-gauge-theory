import ExactContacts.EvenSpectrum

/-!
# Comparison with the reference projector at twice the resolution

Only the reference side is subdivided. The measured side n, its link
field and its occupied subspace all stay fixed. For each even n the
integer frequency on the reference grid of side 2n can be n/2.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Module
open XuGap.MagneticGrid (Selection Fields)
open scoped Matrix.L2OpNorm
variable {s : Selection} {B C : ℝ} {U : Config n}

theorem doubled_onset (s : Selection) :
    ∀ᶠ n : ℕ in atTop, Even n → gridRange s (n*2) := by
  filter_upwards [eventually_ge_atTop (referenceStart s),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2*s.J))]
    with n h p
  rintro ⟨k,rfl⟩
  refine ⟨by omega,1,k,by omega,?_⟩
  rw [Nat.cast_add] at p
  linarith only [p]

def doubledRate (s : Selection) (B : ℝ) :=
  4*compareCost s 2 |2*B+s.D| (referencePrice s) + 3/4*chainPrice s 3

theorem double_projection (g : gridRange s (n*2)) {F : Op n}
    (d : ColumnControl s |2*B+s.D| F) :
    ‖modeProjection F-limitingProjection s‖ ≤ doubledRate s B * (n:ℝ)⁻¹ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (referenceProjector s (n*2)) _).trans ?_
  rw [norm_sub_rev (modeProjection F)]
  refine (add_le_add (mode_difference d (reference_control g)) (reference_difference g)).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_inv,doubledRate]
  ring

theorem doubled_cost (s : Selection) (C ρ : ℝ) (p : 0 ≤ C) (r : 0 ≤ ρ) :
    doubledRate s (meshCost C ρ n) * (n:ℝ)⁻¹ =
      doubledRate s (fineCost*uniform_color.choose*C)*(n:ℝ)⁻¹ +
        4*((1536/s.ε)*meshSlope*ρ) := by
  have a := fine_nonneg
  have b := uniform_color.choose_spec.1
  have h := slope_positive
  have d := s.hD
  have e : doubledRate s (meshCost C ρ n) =
       doubledRate s (fineCost*uniform_color.choose*C) + 4*((1536/s.ε)*meshSlope*ρ)*n := by
    rw [mesh_split,doubledRate,doubledRate,abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    unfold compareCost transferCost
    push_cast
    ring
  rw [e,add_mul,mul_assoc (4*((1536/s.ε)*meshSlope*ρ)),
    mul_inv_cancel₀ (by exact_mod_cast NeZero.ne n),mul_one]

end ExactContacts.Marked
