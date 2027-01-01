import ChargeLimit.OrbitPatch.CostBound

/-! Eliminate the auxiliary coordinates, collar and mesh from the comparison. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}
open Force (loop tr energy faces)
open TreeHaar (fill Free)
variable {c : SU2 → ℝ} {U Y : GaugeField (N*2)} {p : Force.Face N} {F : Links (Free N)}
open Minor (fermionic bosonic)
open LocalHaar (Space put get)
open Fluctuation (pf)
variable {A : Room c} {D : ℕ} {X : Space (Edge N)} {H : NearRay.Disk}
  {B : LocalHaar.Window}
open FlatDet (reference)
open NearRay (toll)
variable {M : Window}
variable {x y z : ℝ}

def constant (A : Room c) (H : NearRay.Disk) (M : Window) :=
  1 + (98*tune H M + 12) + movement A M

lemma constant_pos (A : Room c) (H : NearRay.Disk) (M : Window) :
    0 < constant A H M := by
  have := movement_pos A M
  have := tune_pos H M
  unfold constant
  positivity

lemma expense_le (A : Room c) (H : NearRay.Disk) (M : Window) (N : ℕ+)
    (hx : 1 ≤ x) (hb : x^2 ≤ β) :
    expense A H M N β x⁻¹ (grid β) ≤ Real.exp (constant A H M * growth N x β) := by
  have hd := grid_pos (zero_lt_one.trans_le (beta_one hx hb))
  rw [← Real.log_le_iff_le_exp (expense_pos _ _ _ _ _ _ hd)]
  rw [expense,Real.log_mul (by norm_num) (mul_pos
    (NearRay.toll_pos _ _ _ hd) (price_pos ..)).ne',
    Real.log_mul (NearRay.toll_pos _ _ _ hd).ne' (price_pos ..).ne',constant]
  have hg := (size_ge N x).trans (growth_ge N x (beta_one hx hb))
  linarith only [Real.log_two_lt_d9,hg,toll_bound H M N hx hb,price_bound A M N hx hb]

structure Law (c : SU2 → ℝ) where
  start : ℝ
  big : 1 ≤ start
  K : ℝ
  pos : 0 < K
  compare : ∀ (N : ℕ+) {x β : ℝ}, start ≤ x → x^2 ≤ β →
    reference (opposite N) 0 * pure N β x⁻¹ c ≤ Real.exp (K * growth N x β) * fermionic N β c

theorem law_exists (hc : IsCutoff c) : Nonempty (Law c) := by
  obtain ⟨A⟩ := room hc
  obtain ⟨H⟩ := NearRay.disk
  obtain ⟨M⟩ := window
  obtain ⟨a,ha⟩ := eventually_atTop.1 (feasible A H M)
  refine ⟨⟨max 1 a,le_max_left _ _,constant A H M,constant_pos A H M,?_⟩⟩
  intro N x β hx hb
  obtain ⟨hs,ht⟩ := max_le_iff.mp hx
  exact (comparison (ha x ht β hb) hc N).trans
    (mul_le_mul_of_nonneg_right (expense_le A H M N hs hb) (Minor.comparison N β hc).1.le)

end ChargeLimit.OrbitPatch
