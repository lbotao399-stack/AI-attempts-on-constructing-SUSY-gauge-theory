import ChargeLimit.OrbitPatch.Comparison
import ChargeLimit.VolumeLower

/-! A convenient explicit mesh. The gauge volume condition holds uniformly for inverse field radii x large and beta at least x squared. -/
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

def grid (β : ℝ) := ⌈β^2⌉₊

lemma grid_ge (β : ℝ) : β^2 ≤ (grid β:ℝ) := Nat.le_ceil _

lemma grid_pos (hb : 0 < β) : 0 < grid β :=
  Nat.cast_pos.mp ((sq_pos_of_pos hb).trans_le (grid_ge β))

lemma grid_le (hb : 1 ≤ β) : (grid β:ℝ) ≤ 2*β^2 := by
  have hh := Nat.ceil_lt_add_one (sq_nonneg β)
  rw [grid]
  linarith only [hh,one_le_pow₀ hb (n:=2)]

lemma cap_lower :
    ∀ᶠ x : ℝ in atTop, ∀ β, x^2 ≤ β → 2 ≤ Real.exp (β*(2*x⁻¹)) * Gibbs.mass (2*x⁻¹) := by
  obtain ⟨d,l,hd,hl,h⟩ := Gibbs.Volume.cubic_lower
  have hh := (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul 2
  rw [mul_zero] at hh
  have ht := (Real.tendsto_exp_div_pow_atTop 3).eventually (eventually_ge_atTop (2/l))
  filter_upwards [eventually_gt_atTop 0,hh.eventually (gt_mem_nhds hd),ht] with x hx ha he
  intro β hb
  have hg : x ≤ β * (2*x⁻¹) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity))
    field_simp
    linarith
  have hk : l * x⁻¹^3 ≤ Gibbs.mass (2*x⁻¹) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [inv_pos.mpr hx] : x⁻¹ ≤ 2*x⁻¹) 3) hl.le).trans
      (h _ (by positivity) ha.le)
  have hz : 2/l ≤ Real.exp x / x^3 := he
  refine le_trans ?_ (mul_le_mul (Real.exp_le_exp.mpr hg) hk (by positivity) (Real.exp_pos _).le)
  rw [inv_pow,← mul_assoc,mul_right_comm,← div_eq_mul_inv]
  exact (div_le_iff₀ hl).mp hz

end ChargeLimit.OrbitPatch
