import VacuumRegion

/-! A finite spatial row for two possibly different time profiles. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paper
open Filter MeasureTheory Set
open scoped Topology SchwartzMap ContDiff
noncomputable section
local notation "Test" => 𝓢(Space,ℂ)

namespace VacuumForm
variable {B : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ}
  {φ : (Fin 3 → ℝ) → ℝ} (hφ : TilePartition φ)
  {t : ℝ → ℝ} (ht : HasCompactSupport t) (htt : ContDiff ℝ ∞ t)

private theorem row_box_cover {M N : ℕ} (x : Space)
    (hx : ∀ j : Fin 3, |x j.castSucc| < (M:ℝ)+N+3)
    (i : Tile) (hi : ‖(fun j : Fin 3 => x j.castSucc)-tilePoint i‖ ≤ 2) :
    i ∈ tileBox (M+N+4) := by
  have h (j : Fin 3) : |i j| ≤ ((M+N+4:ℕ):ℤ) := by
    have h1 : |x j.castSucc - (i j:ℝ)| ≤ 2 := (norm_le_pi_norm _ j).trans hi
    have h2 := abs_sub (x j.castSucc) (x j.castSucc-(i j:ℝ))
    rw [sub_sub_cancel] at h2
    have h3 : |(i j:ℝ)| < (M:ℝ)+N+5 := by linarith only [h2,h1,hx j]
    have h4 : |i j| < (M:ℤ)+N+5 := by exact_mod_cast h3
    omega
  rw [tileBox,Finset.mem_Icc]
  exact ⟨fun j => (abs_le.mp (h j)).1,fun j => (abs_le.mp (h j)).2⟩

private theorem tile_time_zero (i : Tile) : tileSite i 3 = 0 := by
  change (Fin.snoc (tilePoint i) (0 : ℝ) : Fin 4 → ℝ) (Fin.last 3) = 0
  exact Fin.snoc_last _ _

private theorem row_shift (i : Tile) (x : Space) :
    chargeShift (tileSite i) (tileBase ht htt hφ.compact hφ.smooth) x =
      (t (x 3) : ℂ) * φ ((fun j : Fin 3 => x j.castSucc)-tilePoint i) := by
  have h3 := tile_time_zero i
  have hs (j : Fin 3) : tileSite i j.castSucc = tilePoint i j := by simp [tileSite]
  change chargeProfile t φ 0 (x-tileSite i) = _
  simp only [chargeProfile,PiLp.sub_apply,h3,sub_zero,hs,Nat.cast_zero,zero_add,div_one]
  rfl

private theorem row_sum (s : Finset Tile) (x : Space) :
    (∑ i ∈ s, chargeShift (tileSite i) (tileBase ht htt hφ.compact hφ.smooth)) x =
      (t (x 3) : ℂ) * ((∑ i ∈ s, φ ((fun j : Fin 3 => x j.castSucc)-tilePoint i) : ℝ) : ℂ) := by
  rw [sum_apply,Complex.ofReal_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => row_shift hφ ht htt i x

theorem cell_row_pair (hB : VacuumForm B) {M N : ℕ} {f : Test}
    (hf : tileReal f)
    (hs : ∀ x ∈ tsupport f, |x 3| ≤ M ∧ ∀ j : Fin 3, |x j.castSucc| ≤ 2)
    (hN : ∀ x ∈ tsupport t, |x| ≤ N) :
    ∀ᶠ R in atTop, B f (temporalCut t ht htt R) =
      ∑ i ∈ tileBox (M+N+4),
        B f (chargeShift (tileSite i) (tileBase ht htt hφ.compact hφ.smooth)) := by
  filter_upwards [eventually_ge_atTop (M+N+3)] with R hR
  rw [← map_sum]
  refine hB.cell_probe (N:=N) hf ?_ ?_ hs ?_
  · intro x
    simp [temporalCut_apply,chargeProfile,← starRingEnd_apply]
  · intro x
    rw [row_sum hφ ht htt]
    simp [← starRingEnd_apply]
  intro x hx
  rw [row_sum hφ ht htt,temporalCut_apply,chargeProfile]
  rcases hx with ht'|hx
  · have hz : t (x 3) = 0 := by
      by_contra hn
      exact ht'.not_ge (hN _ (subset_tsupport _ hn))
    rw [hz,Complex.ofReal_zero,zero_mul,zero_mul]
  · rw [hφ.covering _ _ (row_box_cover x hx),chargeSpatialBump.one_of_mem_closedBall]
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg chargeSpatialBump.rIn_pos.le]
    intro j
    change ‖x j.castSucc / ((R:ℝ)+1)‖ ≤ (1:ℝ)
    have hr' : (M:ℝ)+N+3 ≤ R := by exact_mod_cast hR
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < (R:ℝ)+1),
      div_le_iff₀ (by positivity : 0 < (R:ℝ)+1),one_mul]
    linarith only [hx j,hr']

private theorem row_box_neg (n : ℕ) (i : Tile) : i ∈ tileBox n ↔ -i ∈ tileBox n := by
  simp only [tileBox,Finset.mem_Icc,Pi.le_def,Pi.neg_apply]
  constructor <;> intro hi <;> constructor <;> intro j <;>
    have h₁ := hi.1 j <;> have h₂ := hi.2 j <;> omega

private theorem row_site_neg (i : Tile) : tileSite (-i) = -tileSite i := by
  ext j
  refine Fin.lastCases ?_ (fun l => ?_) j
  · change tileSite (-i) 3 = -tileSite i 3
    rw [tile_time_zero (-i),
      tile_time_zero i,neg_zero]
  · simp [tileSite,tilePoint]

theorem cell_row_symm (hB : VacuumForm B) (n : ℕ) (f g : Test) :
    (∑ i ∈ tileBox n, B f (chargeShift (tileSite i) g)) =
      ∑ i ∈ tileBox n, B g (chargeShift (tileSite i) f) := by
  refine Finset.sum_equiv (Equiv.neg _) (row_box_neg n) fun i _ => ?_
  have he : chargeShift (-tileSite i) (chargeShift (tileSite i) g) = g := by
    apply SchwartzMap.ext
    intro x
    change g (x - -tileSite i - tileSite i) = g x
    rw [sub_neg_eq_add,add_sub_cancel_right]
  rw [Equiv.neg_apply,row_site_neg,← hB.move (-tileSite i) f (chargeShift (tileSite i) g),
    he,hB.symm]

end VacuumForm
end
end Paper


/-! Compactness and support of a single real tile. -/
set_option autoImplicit false
namespace Paper
open Set
open scoped Topology SchwartzMap ContDiff
noncomputable section

theorem spatialBase_data {φ : (Fin 3 → ℝ) → ℝ} (hφ : TilePartition φ)
    {t : ℝ → ℝ} (ht : HasCompactSupport t) (htt : ContDiff ℝ ∞ t)
    {M : ℕ} (hM : ∀ x ∈ tsupport t, |x| ≤ M) :
    let f := tileBase ht htt hφ.compact hφ.smooth
    HasCompactSupport f ∧ tileReal f ∧
      ∀ x ∈ tsupport f, |x 3| ≤ M ∧ ∀ j : Fin 3, |x j.castSucc| ≤ 2 := by
  intro f
  have hs (x : Space) (hx : x ∈ tsupport f) :
      |x 3| ≤ M ∧ ∀ j : Fin 3, |x j.castSucc| ≤ 2 := by
    have hφ' : ∀ y ∈ tsupport φ, ‖y‖ ≤ 2 :=
      fun y hy => by simpa [Metric.mem_closedBall] using hφ.small hy
    simpa using chargeProfile_support hM hφ' 0 hx
  refine ⟨?_,?_,hs⟩
  · let A := max (M:ℝ) 2
    let K := Set.Icc (fun _ : Fin 4 => -A) (fun _ => A)
    have hc : IsCompact K := isCompact_Icc
    refine (hc.image (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))).of_isClosed_subset
      (isClosed_tsupport _) ?_
    intro x hx
    have he (i : Fin 4) : |x i| ≤ A :=
      Fin.lastCases ((hs x hx).1.trans (le_max_left _ _))
        (fun j => ((hs x hx).2 j).trans (le_max_right _ _)) i
    exact ⟨x.ofLp,⟨fun i => (abs_le.mp (he i)).1,fun i => (abs_le.mp (he i)).2⟩,rfl⟩
  · intro x
    change chargeProfile t φ 0 x = star (chargeProfile t φ 0 x)
    simp [chargeProfile,← starRingEnd_apply]

end
end Paper


/-! Vanishing of the complete row for every normalized time profile
from conservation tested against compact real cells. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paper.VacuumForm
open Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff
noncomputable section
local notation "Test" => 𝓢(Space,ℂ)
variable {B : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ} {φ : (Fin 3 → ℝ) → ℝ}

theorem cell_row_zero (hB : VacuumForm B) (hφ : TilePartition φ)
    (conserved : ∀ f : Test, HasCompactSupport f → tileReal f →
      ∀ g h, IsChargeSequence g → IsChargeSequence h →
      ∀ᶠ R in atTop, B f (g R) = B f (h R))
    (hzero : ∀ᶠ R in atTop,
      B (tileBase (chargeTimeBump.hasCompactSupport_normed (μ:=volume))
        chargeTimeBump.contDiff_normed hφ.compact hφ.smooth) (chargeSequence R) = 0)
    {t : ℝ → ℝ} (ht : HasCompactSupport t) (htt : ContDiff ℝ ∞ t) (hi : ∫ x, t x = 1)
    (M : ℕ) (hM : ∀ x ∈ tsupport t, |x| ≤ M) :
    (∑ j ∈ tileBox (2*M+4), B (tileBase ht htt hφ.compact hφ.smooth)
      (chargeShift (tileSite j) (tileBase ht htt hφ.compact hφ.smooth))) = 0 := by
  let p := chargeTimeBump.normed volume
  have hp : HasCompactSupport p := chargeTimeBump.hasCompactSupport_normed
  have hpp : ContDiff ℝ ∞ p := chargeTimeBump.contDiff_normed
  let F := tileBase ht htt hφ.compact hφ.smooth
  let G := tileBase hp hpp hφ.compact hφ.smooth
  have h2 (x) (hx : x ∈ tsupport p) : |x| ≤ ((2:ℕ):ℝ) := by
    unfold p at hx
    rw [chargeTimeBump.tsupport_normed_eq,Metric.mem_closedBall,dist_zero_right] at hx
    simpa only [Nat.cast_ofNat] using (show |x| ≤ 2 from hx)
  obtain ⟨hf,hf',hs⟩ := spatialBase_data hφ ht htt hM
  obtain ⟨hg,hg',hs'⟩ := spatialBase_data hφ hp hpp h2
  have ht' := temporalCut_isChargeSequence ht htt hi
  have hc := chargeSequence_isChargeSequence
  have h₁ := conserved F hf hf' _ _ ht' hc
  have h₂ := conserved G hg hg' _ _ ht' hc
  have h₃ := hB.cell_row_pair hφ ht htt hf' hs hM
  have h₄ := hB.cell_row_pair hφ hp hpp hf' hs h2
  have h₅ := hB.cell_row_pair hφ ht htt hg' hs' hM
  obtain ⟨R,hR,hRF,hRG,hFF,hFG,hGF⟩ :=
    (hzero.and (h₁.and (h₂.and (h₃.and (h₄.and h₅))))).exists
  change B F (chargeSequence R) = _ at hFG
  rw [two_mul,← hFF,hRF,hFG,hB.cell_row_symm,show M+2+4=2+M+4 by omega,← hGF,hRG]
  exact hR

end
end Paper.VacuumForm
