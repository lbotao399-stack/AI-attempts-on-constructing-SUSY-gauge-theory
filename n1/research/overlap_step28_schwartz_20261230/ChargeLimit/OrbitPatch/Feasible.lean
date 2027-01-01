import ChargeLimit.OrbitPatch.Schedule

/-! All auxiliary restrictions are discharged before choosing the lattice period. -/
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

lemma beta_ge (hx : 1 ≤ x) (hb : x^2 ≤ β) : x ≤ β :=
  (le_self_pow₀ hx (by decide : (2:ℕ) ≠ 0)).trans hb

lemma beta_one (hx : 1 ≤ x) (hb : x^2 ≤ β) : 1 ≤ β := hx.trans (beta_ge hx hb)

theorem feasible (A : Room c) (H : NearRay.Disk) (M : Window) :
    ∀ᶠ x : ℝ in atTop, ∀ β, x^2 ≤ β → Inputs A H M β x⁻¹ (grid β) := by
  have he := (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul 16
  rw [mul_zero] at he
  have hb := he.const_mul M.C
  rw [mul_zero] at hb
  have hu := hb.const_mul M.K
  rw [mul_zero] at hu
  have ht := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul M.K).const_mul 4
  rw [mul_zero,mul_zero] at ht
  filter_upwards [eventually_ge_atTop 1,cap_lower,he.eventually (gt_mem_nhds M.pos),
    he.eventually (gt_mem_nhds A.pos),hb.eventually (gt_mem_nhds zero_lt_one),
    hb.eventually (gt_mem_nhds H.pos),hu.eventually (gt_mem_nhds (half_pos M.base.core)),
    ht.eventually (gt_mem_nhds A.pos)] with x hx hcap h₁ h₂ h₃ h₄ h₅ h₆
  intro β hβ
  have hs := beta_one hx hβ
  have hp := zero_lt_one.trans_le hs
  have hz := zero_lt_one.trans_le hx
  refine ⟨hp.le,grid_pos hp,inv_pos.mpr hz,hcap β hβ,
    by linarith only [inv_pos.mpr hz,h₂],?_,h₁.le,h₃.le,h₄.le,h₅.le⟩
  have h : x ≤ (grid β:ℝ) := (beta_ge hx hβ).trans
    ((le_self_pow₀ hs (by decide : (2:ℕ) ≠ 0)).trans (grid_ge β))
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (inv_anti₀ hz h) M.lip.le) (by norm_num)).trans h₆.le

end ChargeLimit.OrbitPatch
