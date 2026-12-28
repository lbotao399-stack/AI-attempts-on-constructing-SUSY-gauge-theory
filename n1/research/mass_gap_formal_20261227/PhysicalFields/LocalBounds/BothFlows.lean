import LocalBounds.OddTime

/-!
# Time averaging on both sides of the same physical band

The two one-parameter groups are genuine inverses. Both are extended
by the identity on the orthogonal complement of that band.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {V Λ : Type*} [AddCommGroup V] [Module ℝ V] {t : Tests V}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {O O' : Set Spacetime} {p p' : Bool} {A B : Ops D}

variable {b : ContDiffBump (0:ℝ)} {a c : Λ} {x y : Spacetime} {R : ℝ}
    {L : Spatial →L[ℝ] Spacetime}
variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Spectral.Model H η}

omit [CompleteSpace H] in
def Compose.reverseFlow (f : BandFlow H e) : BandFlow H e where
  U t := f.U (-t)
  G := -f.G
  initial := by rw [neg_zero,f.initial]
  generator := by rw [norm_neg]; exact f.generator
  contract t := f.contract _
  derivative t := by
    have h := (f.derivative (-t)).scomp t (hasDerivAt_id' t).neg
    simpa only [neg_one_smul,neg_mul,Function.comp_def] using h

theorem Compose.right_time_flow (g : Generators m) (B : Spectral.Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (he : 0 < e) (t : ℝ) :
    (m.tr e).R (t • basis 0) = (reverseFlow (B.flow he.le)).U t := by
  change _ = (B.flow he.le).U (-t)
  rw [← left_time_flow g B action he,neg_smul]
  ext v
  rw [(cut_extensions g he _ v).2,(cut_extensions g he _ v).1,neg_neg]

theorem Compose.point_both_flow (B : Spectral.Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (he : 0 < e)
    (A : Point s) (f : ContDiffBump (0:ℝ)) (x : Spacetime) :
    s.compress he.le (lineOperator g pos A (timeBump f) x) =
      ∫ t : ℝ, f.normed volume t • ((B.flow he.le).U t *
        (m.tr e).orbit (A.block e) x * (reverseFlow (B.flow he.le)).U t) := by
  rw [line_cut g pos A _ he]
  apply integral_congr_ae
  filter_upwards with t
  rw [← left_time_flow g B action he,← right_time_flow g B action he,
    add_comm x (t • basis 0)]
  change (f.normed volume t : ℂ) • _ = _
  simp only [Complex.coe_smul,Translations.orbit,Translations.mulL,Translations.mulR,mul_assoc]

#print axioms XuGap.Compose.right_time_flow
#print axioms XuGap.Compose.point_both_flow
end XuGap
