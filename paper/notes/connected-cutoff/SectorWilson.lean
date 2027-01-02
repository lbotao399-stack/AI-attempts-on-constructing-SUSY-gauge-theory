import SectorDominance
import SectorScale
import SectorSlope

/-! # A volume-independent cost for summing the topological sectors -/
set_option maxHeartbeats 850000
namespace Paper.Reflection
open Occupied MeasureTheory
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+}

theorem sector_error_small (hn : 393372 ≤ N.val) :
    2 * (12*(N.val:ℝ)^4+2) * heatError N 5 ≤ 28/(N.val:ℝ) := by
  have hx : (393372:ℝ) ≤ N.val := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ N.val := by linarith only [hx]
  have hpos := zero_lt_one.trans_le h1
  have ht := sign_heat_error (N:=N) 5 (A:=14) (by norm_num) hn
  have hh : 786744 * 14 / (N.val:ℝ) ≤ 28 := by
    rw [div_le_iff₀ hpos]
    linarith only [hx]
  have he : 0 ≤ heatError N 5 := by
    unfold heatError
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  rw [le_div_iff₀ hpos]
  refine le_trans ?_ (ht.trans hh)
  rw [pow_succ _ 4,mul_right_comm _ (heatError N 5)]
  refine mul_le_mul_of_nonneg_right ?_ he
  have hb := mul_le_mul_of_nonneg_right (one_le_pow₀ h1 (n:=4)) hpos.le
  linarith only [hb]

variable (hN : Even N.val) (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    {m : ℝ} (hm : 0 < m) (hm1 : m < 1) (b : ℕ) (hb : (m/2)⁻¹ ≤ (N.val:ℝ)^b)
    (hn : 393372 ≤ N.val) (hp : ((b+14:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
include hN hm hm1 hb hn hp

theorem strip_sector_dominance (k : ℤ) (hk : k.natAbs ≤ 6*N.val^4) :
    let μ := stripPath (weightLaw (wilsonFamily N β hw)) 1
    chargeSector (opposite N) μ m k ≤
      (1+28/(N.val:ℝ)) * zeroSector (opposite N) μ m := by
  intro μ
  let cut := opposite N
  have hr := weightLaw_regular (wilsonFamily N β hw)
  have hi : ∀ᵐ U ∂μ, Regular (fermionLinks U) := (stripPath_ae _ 1 _).mpr hr
  have h0 := stripPath_positive _ hr (weightLaw_vacuum _ cut) 1
  have hz := h0.trans_le (massPartition_ge_zero_mass _ hi hm.le)
  have hu (θ : ℝ) : 0 ≤ heatMoment cut μ (fun _ => twistedInsertion N (polarMass m θ)) := by
    let z := polarMass m θ
    have hx := heatMoment_vacuum_pos cut hi h0
    have he : 0 ≤ heatMoment cut μ (fun _ => twistedInsertion N z) /
        heatMoment cut μ (fun _ => 1) := by
      unfold μ
      rw [stripPath_one]
      exact twisted_heat_nonneg cut hN (z/(1-z)) β hw
    have ht := mul_nonneg he hx.le
    rwa [div_mul_cancel₀ _ hx.ne'] at ht
  have ha := chargeSector_error cut hi hm hm1 5 b hb
    (by rwa [show 5+b+9 = b+14 by omega]) hu k hk
  have hv := strip_zero_sector hN β hw hm hm1 b hb hn hp
  have hc : 0 < 12*(N.val:ℝ)^4+2 := by positivity
  have hmZ : massPartition cut μ m ≤ (12*(N.val:ℝ)^4+2) * zeroSector cut μ m := by
    rw [div_le_div_iff₀ hc hz,one_mul] at hv
    exact hv.trans_eq (mul_comm _ _)
  have hA : 0 ≤ zeroSector cut μ m :=
    (pos_of_mul_pos_right (hz.trans_le hmZ) hc.le).le
  have he : 0 ≤ heatError N 5 := by
    unfold heatError
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  rw [add_mul,one_mul]
  refine ha.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ 2 * (heatError N 5 * ((12*(N.val:ℝ)^4+2)*zeroSector cut μ m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmZ he) (by norm_num)
    _ = 2 * (12*(N.val:ℝ)^4+2) * heatError N 5 * zeroSector cut μ m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sector_error_small hn) hA

theorem strip_sector_scale {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    let μ := stripPath (weightLaw (wilsonFamily N β hw)) 1
    massPartition (opposite N) μ (s*m) ≤ (1 + 4*(s/(1-s))) * zeroSector (opposite N) μ m := by
  intro μ
  have hi := (stripPath_ae _ 1 _).mpr (weightLaw_regular (wilsonFamily N β hw))
  refine sector_scale _ hi hm.le (fun k hk => ?_) hs hs1
  have hx : (28:ℝ) ≤ N.val := by exact_mod_cast (show 28 ≤ N.val by omega)
  have hA : 0 ≤ zeroSector (opposite N) μ m :=
    integral_nonneg fun _ => ite_nonneg (norm_nonneg _) le_rfl
  refine (strip_sector_dominance hN β hw hm hm1 b hb hn hp k hk).trans
    (mul_le_mul_of_nonneg_right ?_ hA)
  linarith only [(div_le_one (by linarith : 0 < (N.val:ℝ))).mpr hx]

end
end Paper.Reflection
