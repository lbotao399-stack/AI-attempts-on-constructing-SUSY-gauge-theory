import VacuumRow
import TileBox
import TileError

/-! The spatial error within one translated tile, before shifting. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Paper
open Filter
open scoped Topology SchwartzMap ContDiff
noncomputable section
local notation "Test" => 𝓢(Space,ℂ)
variable {t : ℝ → ℝ} {b φ : (Fin 3 → ℝ) → ℝ}
  (ht : HasCompactSupport t) (htt : ContDiff ℝ ∞ t)
  (hbb : ContDiff ℝ ∞ b) (hφ : TilePartition φ)

theorem spatial_partition : ∃ φ : (Fin 3 → ℝ) → ℝ, TilePartition φ := by
  obtain ⟨φ,hs,hp,hc⟩ := spatial_tile
  exact ⟨φ,hs,hp,hc⟩

def tileDifference (b φ : (Fin 3 → ℝ) → ℝ) (v : Fin 3 → ℝ) (a : ℝ) :=
  φ * (fun y => b (v + a • y) - b v)

include hφ in
private theorem tileDifference_compact (b : (Fin 3 → ℝ) → ℝ) (v : Fin 3 → ℝ) (a : ℝ) :
    HasCompactSupport (tileDifference b φ v a) := hφ.compact.mul_right

private theorem tileDifference_smooth (v : Fin 3 → ℝ) (a : ℝ) (hbb : ContDiff ℝ ∞ b)
    (hφ : TilePartition φ) : ContDiff ℝ ∞ (tileDifference b φ v a) :=
  by
    have hv : ContDiff ℝ ∞ (fun y : Fin 3 → ℝ => v + a • y) := by fun_prop
    exact hφ.smooth.mul ((hbb.comp hv).sub (show ContDiff ℝ ∞ (fun _ : Fin 3 → ℝ => b v)
      from contDiff_const))

def tileLocalError (ht : HasCompactSupport t) (htt : ContDiff ℝ ∞ t)
    (hbb : ContDiff ℝ ∞ b) (hφ : TilePartition φ) (R : ℕ) (i : Tile) : Test :=
  let a := ((R:ℝ)+1)⁻¹
  let v := a • tilePoint i
  chargeSequenceOf ht (tileDifference_compact hφ b v a) htt (tileDifference_smooth v a hbb hφ) 0

theorem tileLocalError_apply (R : ℕ) (i : Tile) (x : Space) :
    let y : Fin 3 → ℝ := fun j => x j.castSucc
    let a := ((R:ℝ)+1)⁻¹
    let v := a • tilePoint i
    tileLocalError ht htt hbb hφ R i x =
      (t (x 3) : ℂ) * φ y * ((b (v + a • y) : ℂ) - b v) := by
  intro y a v
  change chargeProfile t (tileDifference b φ v a) 0 x = _
  simp [chargeProfile,tileDifference,y,mul_assoc]

theorem tileLocalError_real (R : ℕ) (i : Tile) : tileReal (tileLocalError ht htt hbb hφ R i) := by
  intro x
  rw [tileLocalError_apply]
  simp [← starRingEnd_apply]

theorem tileLocalError_support {M : ℕ} (hM : ∀ x ∈ tsupport t, |x| ≤ M) (R : ℕ) (i : Tile) :
    ∀ x ∈ tsupport (tileLocalError ht htt hbb hφ R i),
      |x 3| ≤ M ∧ ∀ j : Fin 3, |x j.castSucc| ≤ 2 := by
  let a := ((R:ℝ)+1)⁻¹
  have hs (y) (hy : y ∈ tsupport (tileDifference b φ (a • tilePoint i) a)) : ‖y‖ ≤ 2 := by
    have hh := hφ.small (tsupport_mul_subset_left (f:=φ) (g:=fun y => b (a • tilePoint i + a • y) - b (a • tilePoint i)) hy)
    rwa [Metric.mem_closedBall,dist_zero_right] at hh
  intro x hx
  simpa using chargeProfile_support hM hs 0 hx

end
end Paper


/-! Exact cell expansion of a compact spatial profile. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Paper
open Set
open scoped Topology SchwartzMap ContDiff
noncomputable section
local notation "Test" => 𝓢(Space,ℂ)
variable {t : ℝ → ℝ} {b φ : (Fin 3 → ℝ) → ℝ}
  (ht : HasCompactSupport t) (htt : ContDiff ℝ ∞ t)
  (hbb : ContDiff ℝ ∞ b) (hφ : TilePartition φ)

private theorem tileLocalError_shift (R : ℕ) (i : Tile) (x : Space) :
    let y : Fin 3 → ℝ := fun j => x j.castSucc
    chargeShift (tileSite i)
      (tileWeight b R i • tileBase ht htt hφ.compact hφ.smooth + tileLocalError ht htt hbb hφ R i) x =
        chargeProfile t b R x * φ (y - tilePoint i) := by
  intro y
  let r := ((R:ℝ)+1)
  have ha : r⁻¹ • tilePoint i + r⁻¹ • (y - tilePoint i) = r⁻¹ • y := by
    rw [← smul_add,add_comm (tilePoint i),sub_add_cancel]
  have hd : (fun j : Fin 3 => x j.castSucc / r) = r⁻¹ • y := by
    ext j
    change x j.castSucc / r = r⁻¹ * x j.castSucc
    rw [div_eq_inv_mul]
  change (tileWeight b R i : ℝ) • chargeProfile t φ 0 (x-tileSite i) +
      tileLocalError ht htt hbb hφ R i (x-tileSite i) = _
  rw [tileLocalError_apply]
  simp only [tileWeight,chargeProfile,PiLp.sub_apply,tileSite_space,tileSite_time,sub_zero,
    Nat.cast_zero,zero_add,div_one,Complex.real_smul]
  change (b (r⁻¹ • tilePoint i) : ℂ) * ((t (x 3):ℂ) * φ (y - tilePoint i)) +
      (t (x 3):ℂ) * φ (y-tilePoint i) *
        ((b (r⁻¹ • tilePoint i + r⁻¹ • (y - tilePoint i)):ℂ) - b (r⁻¹ • tilePoint i)) =
      (t (x 3):ℂ) * b (fun j => x j.castSucc / r) * φ (y - tilePoint i)
  rw [ha,hd]
  ring

private theorem tile_pad_bound {A : ℝ} {M L R : ℕ} (hL : A+2*M+4 ≤ (L:ℝ))
    {y : Fin 3 → ℝ} {i : Tile} (hy : ‖((R:ℝ)+1)⁻¹ • y‖ ≤ A)
    (hi : ‖y - tilePoint i‖ ≤ 2*(M:ℝ)+4) :
    i ∈ tileBox (L*(R+1)) := by
  have hp : 0 < (R:ℝ)+1 := by positivity
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_le_iff₀ hp] at hy
  have hb := norm_sub_le y (y - tilePoint i)
  rw [sub_sub_cancel] at hb
  rw [mem_tileBox_norm]
  push_cast
  nlinarith only [hy,hb,hi,mul_le_mul_of_nonneg_left hL hp.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) (by positivity : (0:ℝ) ≤ 2*M+4)]

private theorem tile_inside {L R : ℕ} {i : Tile} (hi : i ∈ tileBox (L*(R+1))) :
    ‖((R:ℝ)+1)⁻¹ • tilePoint i‖ ≤ L := by
  have hp : 0 < (R:ℝ)+1 := by positivity
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_le_iff₀ hp,mul_comm]
  simpa using mem_tileBox_norm.mp hi

theorem tile_expansion {t : ℝ → ℝ} {b φ : (Fin 3 → ℝ) → ℝ}
    (ht : HasCompactSupport t) (htt : ContDiff ℝ ∞ t)
    (hb : HasCompactSupport b) (hbb : ContDiff ℝ ∞ b) (hφ : TilePartition φ)
    (M : ℕ) (hM : ∀ x ∈ tsupport t, |x| ≤ M) :
    ∃ (L : ℕ) (e : ℕ → Tile → Test), TileExpansion (tileBase ht htt hφ.compact hφ.smooth)
      (chargeSequenceOf ht hb htt hbb) b L M e := by
  obtain ⟨A,hA⟩ := hb.exists_bound_of_continuousOn (f:=id) continuousOn_id
  obtain ⟨n,hn⟩ := exists_nat_gt (A+2*M+4)
  let L := n+1
  have hL : A+2*M+4 ≤ (L:ℝ) := by unfold L; push_cast; linarith
  obtain ⟨_,hf,hs⟩ := spatialBase_data hφ ht htt hM
  refine ⟨L,tileLocalError ht htt hbb hφ,by omega,hf,hs,
    fun R i _ => tileLocalError_real ht htt hbb hφ R i,
    fun R i _ => tileLocalError_support ht htt hbb hφ hM R i,?_,?_,?_⟩
  · intro k m
    obtain ⟨C,hC⟩ := tile_error_bound ht htt hφ.compact hφ.smooth hb hbb L k m
    exact ⟨C,fun R i hi => hC _ (tile_inside hi) ((R:ℝ)+1) (by simp)
      _ (tileLocalError_apply ht htt hbb hφ R i)⟩
  · intro R
    apply SchwartzMap.ext
    intro x
    let y : Fin 3 → ℝ := fun j => x j.castSucc
    let S := tileBox (L*(R+1))
    change chargeProfile t b R x = _
    rw [sum_apply]
    simp_rw [tileLocalError_shift ht htt hbb hφ]
    rw [← Finset.mul_sum,← Complex.ofReal_sum]
    by_cases hz : chargeProfile t b R x = 0
    · rw [hz,zero_mul]
    have hy : b (((R:ℝ)+1)⁻¹ • y) ≠ 0 := by
      intro he
      apply hz
      have he' : (fun j : Fin 3 => x j.castSucc / ((R:ℝ)+1)) = ((R:ℝ)+1)⁻¹ • y := by
        ext j
        exact div_eq_inv_mul _ _
      rw [chargeProfile,he',he,Complex.ofReal_zero,mul_zero]
    have hc : (∑ i ∈ S, φ (y-tilePoint i)) = 1 := hφ.covering S y
      (fun _ hi => tile_pad_bound (R:=R) hL (y:=y) (hA _ (subset_tsupport _ hy)) (hi.trans (by linarith [Nat.cast_nonneg (α:=ℝ) M])))
    change _ = chargeProfile t b R x * ((∑ i ∈ S, φ (y-tilePoint i) : ℝ) : ℂ)
    rw [hc,Complex.ofReal_one,mul_one]
  · intro R i hi j hj
    refine tile_pad_bound (R:=R) hL (y:=tilePoint i) (hA _ (subset_tsupport _ hi)) ?_
    rw [tilePoint_add,show tilePoint i - (tilePoint i + tilePoint j) = -tilePoint j by abel,norm_neg]
    simpa using mem_tileBox_norm.mp hj

end
end Paper
