import ExactContacts.ColumnFloor

/-!
# Comparing the switched determinants to the actual folded reference
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}
open LatticeGap
variable {K : ℝ}
variable {U V : Config n} {r ρ a c L : ℝ}
open LatticeGap.Xi
open scoped ComplexOrder
variable {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test} {i N : ℕ}
    (t : ExactContacts.Marked.Profiles X.d f g) (e : 2*X.d ≤ P.tr.side i)

include t e in
theorem column_actual (N : ℕ) (A : Config (X.size N)) :
    massiveColumn (P.tr.β i N) 0 (profileMask X N f g) A = (density X i N f g A).re := by
  rw [profile_marked t e,column_zero (X.lattice N)]

include t e in
theorem column_invariant (N : ℕ) (G : Site (X.size N) → SU2) (A : Config (X.size N)) :
    massiveColumn (P.tr.β i N) 0 (profileMask X N f g) (gaugeMove G A) =
      massiveColumn (P.tr.β i N) 0 (profileMask X N f g) A := by
  apply mul_left_cancel₀ (scale_pos X i N).ne'
  rw [column_actual t e,column_actual t e,integrand_eq i N t e,integrand_eq i N t e,
    physical_invariant t e]

def referenceCost (p : PatchChoice) := (min 1 (2*complementCost p.D p.s)⁻¹)^6 * (1/2)

theorem referenceCost_pos (p : PatchChoice) : 0 < referenceCost p := by
  have := complementCost_pos p.p.le p.s
  unfold referenceCost
  positivity

theorem two_price (p : PatchChoice) (n : ℕ) (r v : ℝ) (y : (1/2:ℝ)^(n^4) ≤ r/2) :
    v^2 * referenceCost p^(n^4) ≤ twoFloor p n v r := by
  have := complementCost_pos p.p.le p.s
  rw [twoFloor,referenceCost,mul_pow,←pow_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (sparse_power (by positivity) _ _) y
    (by positivity) (by positivity)) (sq_nonneg _)

include t e in
theorem reference_value (p : PatchChoice) {M : ℕ} (m : 0 < M)
    (w : Regularity.commonLower (folded X.d f) (folded X.d g) R)
    (z : Accurate p.s (folded X.d f) (folded X.d g) (R/2) (M:ℝ)⁻¹ (X.size N))
    (u : (1/2:ℝ)^((X.size N)^4) ≤ R/2)
    (y : chartPrice p.s*(X.size N:ℝ)⁻¹^2 ≤ 1/1920) :
    let V := XuGap.MagneticGrid.reference p.s.ε (X.size N)
    twistedGauge (P.tr.β i N) V * referenceCost p^((X.size N)^4) ≤
      massiveColumn (P.tr.β i N) 0 (profileMask X N f g) V := by
  let V := XuGap.MagneticGrid.reference p.s.ε (X.size N)
  have h := chart_positive_weight y (P.tr.β_nonneg i N) (reference_chart p.s _)
  have hn : 0 < (X.size N:ℝ) := by exact_mod_cast NeZero.pos _
  have q := local_numerator p i N w z (patch_center V (by positivity)) h.ne'
  have j := congrArg Complex.re (native_density t i N V)
  rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul] at j
  dsimp only
  rw [column_actual t e]
  apply le_of_mul_le_mul_left _ (scale_pos X i N)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left ((two_price _ _ _ _ u).trans q) h.le).trans_eq j

end ExactContacts.Radial
