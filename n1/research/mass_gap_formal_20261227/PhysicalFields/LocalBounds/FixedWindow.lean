import LocalBounds.TimelikeRegion

/-!
At fixed r ≥ 1, transporting the timelike window from e=u/r to u
requires a second boost on the original momentum.  The raw region and
the band endpoint 2L can then be kept unchanged.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4600

local notation "lo" => 𝓝[>] (0:ℝ)

variable {r u j L : ℝ}

theorem Compose.radius_limit (hr : 0 < r) : Tendsto (fun u => u/r) lo lo := by
  have hi : Tendsto (fun u : ℝ => u) lo (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_div] using hi.div_const r,?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact div_pos hu hr

theorem Compose.radius_le (hr : 1 ≤ r) (hu : u ∈ Ioc (0:ℝ) 1) :
    u/r ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos hu.1 (zero_lt_one.trans_le hr),(div_le_one (zero_lt_one.trans_le hr)).mpr
    (hu.2.trans hr)⟩

theorem Compose.boost_timelike {p : Four} (hp : ‖p.2‖ < p.1) (hu : 0 < u) :
    ‖(boost Timelike.north u p).2‖ < (boost Timelike.north u p).1 := by
  have hh : |⟪Timelike.north,p.2⟫_ℝ| < p.1 := by
    refine lt_of_le_of_lt (abs_real_inner_le_norm _ _) ?_
    rwa [north_unit,one_mul]
  have a := sub_pos.mpr (abs_lt.mp hh).2
  have b : 0 < p.1 + ⟪Timelike.north,p.2⟫_ℝ := by linarith [(abs_lt.mp hh).1]
  have c : 0 < (boost Timelike.north u p).1 :=
    half_pos (add_pos (mul_pos hu a) (div_pos b hu))
  have h := mass_boost north_unit hu p
  nlinarith [norm_nonneg p.2,norm_nonneg (boost Timelike.north u p).2]

theorem Compose.radius_origin (hr : 1 ≤ r) (hu : 0 < u) {q p : Four}
    (hp : ‖p.2‖ < p.1) (hb : p.1 ≤ L*(u/r))
    (ha : q.1 + q.2 2 = (p.1 + p.2 2)/(u/r))
    (hc : q.1 - q.2 2 = u/r*(p.1 - p.2 2))
    (hm : q.1^2 - ‖q.2‖^2 = p.1^2 - ‖p.2‖^2) :
    ∃ v : Four, ‖v.2‖ < v.1 ∧ v.1 ≤ L*u ∧
      q.1 + q.2 2 = (v.1 + v.2 2)/u ∧ q.1 - q.2 2 = u*(v.1 - v.2 2) ∧
      q.1^2 - ‖q.2‖^2 = v.1^2 - ‖v.2‖^2 := by
  have h := zero_lt_one.trans_le hr
  have h' : 1/r ∈ Ioc (0:ℝ) 1 := ⟨one_div_pos.mpr h,(div_le_one h).mpr hr⟩
  let v := boost Timelike.north (1/r) p
  have hl : v.1 + v.2 2 = (p.1+p.2 2)/(1/r) ∧
      v.1 - v.2 2 = 1/r*(p.1 - p.2 2) := north_light p (1/r)
  refine ⟨v,boost_timelike hp h'.1,(boost_window north_unit h' hp.le).trans ?_,?_,?_,?_⟩
  · rw [div_le_iff₀ h'.1]
    exact hb.trans_eq (by ring)
  · rw [ha,hl.1]
    field_simp
  · rw [hc,hl.2]
    ring
  · exact hm.trans (mass_boost north_unit h'.1 p).symm

#print axioms XuGap.Compose.radius_limit
#print axioms XuGap.Compose.radius_le
#print axioms XuGap.Compose.boost_timelike
#print axioms XuGap.Compose.radius_origin
end XuGap
