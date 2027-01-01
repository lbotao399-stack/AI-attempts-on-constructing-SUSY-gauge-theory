import ExactContacts.PhysicalSlope
import ExactContacts.MassCompare

/-!
# A single ordinary mass interval exponential in the volume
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
variable {m : ℝ}

theorem volume_interval {q D : ℝ} (p : 0 < q) (j : q ≤ 1) (h : 1 ≤ D) :
    0 < q/D ∧ q/D ≤ 1 ∧ ∀ v : ℕ, ∀ m : ℝ, m ≤ (q/D)^v → m ≤ 1 ∧ D^v*m ≤ q^v := by
  have b := zero_lt_one.trans_le h
  have e := (div_le_one b).mpr (j.trans h)
  refine ⟨div_pos p b,e,fun v m a => ⟨a.trans (pow_le_one₀ (by positivity) e),?_⟩⟩
  rwa [div_pow,le_div_iff₀' (by positivity)] at a

theorem volume_accuracy {q : ℝ} (p : 0 < q) (j : q ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test},
    ExactContacts.Marked.Profiles X.d f g →
    ∀ᶠ N in atTop, ∀ i, 2*X.d ≤ P.tr.side i → P.tr.β i N ≤ (X.size N:ℝ)^2 →
    ∀ m : ℝ, 0 ≤ m → m ≤ r^((X.size N)^4) →
    ‖massivePair X i N f g m - X.pair i N f g‖ ≤
      2*q^((X.size N)^4)*(X.pair i N f g).re := by
  obtain ⟨D,h,a⟩ := pair_slope
  obtain ⟨e,u,v⟩ := volume_interval p j h
  refine ⟨q/D,e,u,?_⟩
  intro P X f g t
  by_cases z : f = 0 ∨ g = 0
  · refine .of_forall fun N i b _ m l s => ?_
    have w : X.pair i N f g = 0 := null_profile t b N le_rfl zero_le_one z
    simp [w,null_profile t b N l (v _ _ s).1 z]
  push_neg at z
  filter_upwards [a t z.1 z.2] with N b
  intro i w r m l s
  have y := (Complex.nonneg_iff.mp (pair_nonnegative N (aligned_pair X w) t)).1
  exact (b i w r m l (v _ _ s).1).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (v _ _ s).2 (by norm_num)) y)

def Comparable (X : Xi.Auxiliary P) (F : ℕ → ℕ → GoT.Test → GoT.Test → ℝ) : Prop :=
  ∀ {f g : GoT.Test}, ExactContacts.Marked.Profiles X.d f g →
    ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      ‖X.pair i N f g‖ ≤ 2 * F i N f g ∧ F i N f g ≤ 2 * ‖X.pair i N f g‖

theorem volume_comparison :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ {P : Programme} (X : Xi.Auxiliary P) (m : ℕ → ℕ → ℝ),
    (∀ᶠ i in atTop, ∀ᶠ N in atTop, 0 ≤ m i N ∧ m i N ≤ r^((X.size N)^4)) →
    Comparable X (fun i N f g => (massivePair X i N f g (m i N)).re) := by
  obtain ⟨r,h,k,u⟩ := volume_accuracy (q:=1/4) (by norm_num) (by norm_num)
  refine ⟨r,h,k,?_⟩
  intro P X m l f g t
  filter_upwards [P.tr.side_lim.eventually_ge_atTop (2*X.d),l] with i a v
  filter_upwards [running_ceiling X i,u t,v] with N c j y
  have d := (Complex.abs_re_le_norm _).trans (j i a c _ y.1 y.2)
  rw [Complex.sub_re,←norm_re (pair_nonnegative N (aligned_pair X a) t),abs_le] at d
  have p := pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (pow_ne_zero 4 (NeZero.ne (X.size N)))
  have q := mul_le_mul_of_nonneg_right p (norm_nonneg (X.pair i N f g))
  have b := norm_nonneg (X.pair i N f g)
  constructor <;> linarith

end ExactContacts.Radial
