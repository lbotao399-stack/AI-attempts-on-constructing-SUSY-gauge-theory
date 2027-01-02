import TileBox
import TileCost
set_option maxHeartbeats 800000

/-! # Finite range of the real vacuum form for two cells -/
set_option autoImplicit false
namespace Paper
open scoped SchwartzMap
noncomputable section

local notation "Test" => 𝓢(Space,ℂ)
variable {B : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ}

namespace VacuumForm

theorem shift_pair (hB : VacuumForm B) (i j : Tile) (f g : Test) :
    B (chargeShift (tileSite i) f) (chargeShift (tileSite j) g) =
      B f (chargeShift (tileSite (j-i)) g) := by
  have h : chargeShift (tileSite i) (chargeShift (tileSite (j-i)) g) =
      chargeShift (tileSite j) g := by
    ext x
    change g (x - tileSite i - tileSite (j-i)) = g (x - tileSite j)
    rw [tileSite_sub]
    congr 1
    abel
  rw [← h]
  exact hB.move (tileSite i) f (chargeShift (tileSite (j-i)) g)

end VacuumForm

private theorem tile_spatial_strict {x y : Space} {j : Fin 3}
    (h : |x 3 - y 3| < |x j.castSucc - y j.castSucc|) : lorentzForm (x-y) (x-y) < 0 := by
  have hi (i : Fin 3) : metric i.castSucc = -1 :=
    if_neg (by fin_cases i <;> decide : i.castSucc ≠ (3:Fin 4))
  have he : metric (Fin.last 3) = 1 := if_pos rfl
  have ha := (sq_lt_sq.mpr h).trans_le
    (Finset.single_le_sum (f:=fun i : Fin 3 => (x i.castSucc-y i.castSucc)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  change lorentzForm (fun i => x i - y i) (fun i => x i - y i) < 0
  rw [lorentzForm,Fin.sum_univ_castSucc]
  simp only [hi,he,neg_mul,← sq,Finset.sum_neg_distrib,one_mul]
  change -(∑ i : Fin 3, (x i.castSucc-y i.castSucc)^2) + (x 3-y 3)^2 < 0
  linarith only [ha]

namespace VacuumForm

theorem tile_range (hB : VacuumForm B) {M : ℕ} {i j : Tile} {f g : Test}
    (hf : tileReal f) (hg : tileReal g)
    (hfs : ∀ x ∈ tsupport f, |x 3| ≤ M ∧ ∀ k : Fin 3, |x k.castSucc| ≤ 2)
    (hgs : ∀ x ∈ tsupport g, |x 3| ≤ M ∧ ∀ k : Fin 3, |x k.castSucc| ≤ 2)
    (hne : j-i ∉ tileBox (2*M+4)) :
    B (chargeShift (tileSite i) f) (chargeShift (tileSite j) g) = 0 := by
  apply hB.local_ _ _ (fun x => hf (x-tileSite i)) (fun x => hg (x-tileSite j))
  intro x hx y hy
  obtain ⟨ht,hs⟩ := hfs _ (chargeShift_support _ _ hx)
  obtain ⟨hu,hz⟩ := hgs _ (chargeShift_support _ _ hy)
  rw [mem_tileBox] at hne
  obtain ⟨k,hk⟩ := not_forall.mp hne
  have hx' := hs k
  have hy' := hz k
  simp only [tilePoint_sub, Pi.sub_apply, Nat.cast_add,Nat.cast_mul, Nat.cast_ofNat,
    PiLp.sub_apply,tileSite_time,tileSite_space,sub_zero,not_le] at hk ht hu hx' hy'
  have hxy := (abs_sub _ _).trans (add_le_add ht hu)
  apply tile_spatial_strict (j:=k)
  apply hxy.trans_lt
  obtain ⟨h1,h2⟩ := abs_le.mp hx'
  obtain ⟨h3,h4⟩ := abs_le.mp hy'
  rcases lt_abs.mp hk with h|h
  · exact lt_abs.mpr (Or.inr (by linarith))
  · exact lt_abs.mpr (Or.inl (by linarith))

end VacuumForm

end
end Paper

/-! # A finite, padded kernel and its Dirichlet sum -/
set_option autoImplicit false
namespace Paper
open Finset
noncomputable section

theorem tile_quadratic (S : Finset Tile) (K : Tile → Tile → ℝ) (c : Tile → ℝ)
    (hs : ∀ i j, K i j = K j i)
    (hz : ∀ i ∈ S, c i ≠ 0 → ∑ j ∈ S, K i j = 0) :
    (∑ i ∈ S, ∑ j ∈ S, c i * c j * K i j) =
      ∑ i ∈ S, ∑ j ∈ S, -((c i-c j)^2 * K i j)/2 := by
  have h1 : (∑ i ∈ S, ∑ j ∈ S, (c i ^ 2 / 2) * K i j) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [← mul_sum]
    by_cases h : c i = 0
    · simp [h]
    · rw [hz i hi h,mul_zero]
  have h2 : (∑ i ∈ S, ∑ j ∈ S, (c j ^ 2 / 2) * K i j) = 0 := by
    rw [sum_comm]
    refine Eq.trans ?_ h1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  have he (i j : Tile) : c i * c j * K i j =
      -((c i-c j)^2 * K i j)/2 + (c i ^ 2 / 2) * K i j + (c j ^ 2 / 2) * K i j := by ring
  simp only [he, sum_add_distrib, h1,h2,add_zero]

theorem tile_padded_zero {N S : Finset Tile} {K : Tile → Tile → ℝ}
    {i : Tile} (hpad : ∀ d ∈ N, i+d ∈ S)
    (hz : ∑ d ∈ N, K i (i+d) = 0) (hne : ∀ j, j-i ∉ N → K i j = 0) :
    ∑ j ∈ S, K i j = 0 := by
  have hs : N.image (i+·) ⊆ S := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    exact hpad d hd
  rw [← sum_subset hs, sum_image (by intro x _ y _ h; exact add_left_cancel h)]
  · exact hz
  · exact fun j _ h => hne _ (fun hj =>
      h (mem_image.mpr ⟨j-i,hj,by abel⟩))

theorem tile_bound_sum (N S : Finset Tile) (K : Tile → Tile → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hK : ∀ i ∈ S, ∀ j ∈ S, j-i ∈ N → K i j ≤ C)
    (hne : ∀ i ∈ S, ∀ j ∈ S, j-i ∉ N → K i j = 0) :
    (∑ i ∈ S, ∑ j ∈ S, K i j) ≤ (S.card:ℝ) * N.card * C := by
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  let s := S.filter (fun j => j-i ∈ N)
  have h : s.card ≤ N.card := by
    refine card_le_card_of_injOn (fun j => j-i) ?_ ?_
    · exact fun j hj => (mem_filter.mp hj).2
    · exact fun _ _ _ _ h => sub_left_inj.mp h
  calc
    ∑ j ∈ S, K i j = ∑ j ∈ s, K i j := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      exact fun j hj h' => hne i hi j hj (fun h'' => h' (mem_filter.mpr ⟨hj,h''⟩))
    _ ≤ ∑ _j ∈ s, C := sum_le_sum fun j hj =>
      hK i hi _ (mem_filter.mp hj).1 (mem_filter.mp hj).2
    _ ≤ (N.card:ℝ) * C := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hC

end
end Paper

namespace Paper
open scoped ContDiff
noncomputable section

theorem tileWeight_lipschitz {b : (Fin 3 → ℝ) → ℝ}
    (hb : HasCompactSupport b) (hbb : ContDiff ℝ ∞ b) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R : ℕ) (i j : Tile), j-i ∈ tileBox n →
      |tileWeight b R i - tileWeight b R j| ≤ D / ((R:ℝ)+1) := by
  have hc : Continuous (fderiv ℝ b) := hbb.continuous_fderiv (by simp)
  have hs : HasCompactSupport (fderiv ℝ b) := hb.fderiv ℝ
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  have hb' (x : Fin 3 → ℝ) (_hx : x ∈ Set.univ) : ‖fderiv ℝ b x‖ ≤ |C| := by
    by_cases h : fderiv ℝ b x = 0
    · simp [h]
    exact (hC x (subset_tsupport _ h)).trans (le_abs_self _)
  refine ⟨|C| * n,by positivity,?_⟩
  intro R i j hij
  have hh := mem_tileBox_norm.mp hij
  rw [tilePoint_sub] at hh
  have h := (convex_univ (𝕜:=ℝ) (E:=Fin 3 → ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (fun z _ => hbb.differentiable (by simp) z) hb'
    (Set.mem_univ (((R:ℝ)+1)⁻¹ • tilePoint i)) (Set.mem_univ (((R:ℝ)+1)⁻¹ • tilePoint j))
  rw [← smul_sub,norm_smul, Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ((R:ℝ)+1)⁻¹)] at h
  rw [abs_sub_comm]
  refine h.trans ?_
  rw [div_eq_mul_inv, mul_assoc,mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity)) (abs_nonneg _)

end
end Paper

/-! # A finite zero row implies a linear bound for the full vacuum anticommutator -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Paper
open Finset
open scoped SchwartzMap ContDiff
noncomputable section
local notation "Test" => 𝓢(Space,ℂ)
variable {B : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ}
  {P : Test} {h : ℕ → Test} {b : (Fin 3 → ℝ) → ℝ}
  {L M : ℕ} {e : ℕ → Tile → Test}

namespace VacuumForm

theorem product_bound (hB : VacuumForm B) (f g : Test) :
    |B f g| ≤ (B f f + B g g)/2 := by
  have hp := hB.nonneg (f+g)
  have hm := hB.nonneg (f-g)
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,hB.symm g f] at hp hm
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end VacuumForm

private theorem tile_squares (hB : VacuumForm B) (f g : Test) :
    B (f+g) (f+g) ≤ 2 * (B f f + B g g) := by
  have hm := hB.nonneg (f-g)
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at hm ⊢
  linarith

private theorem tile_lead_bound (hx : TileExpansion P h b L M e) (hB : VacuumForm B)
    (hz : (∑ j ∈ tileBox (2*M+4), B P (chargeShift (tileSite j) P)) = 0)
    {D : ℝ} (R : ℕ)
    (hc : ∀ i j : Tile, j-i ∈ tileBox (2*M+4) →
      |tileWeight b R i - tileWeight b R j| ≤ D / ((R:ℝ)+1)) :
    let S := tileBox (L*(R+1))
    let m := ∑ i ∈ S, tileWeight b R i • chargeShift (tileSite i) P
    B m m ≤ (S.card:ℝ) * (tileBox (2*M+4)).card * ((D / ((R:ℝ)+1))^2 * B P P/2) := by
  intro S m
  let K : Tile → Tile → ℝ := fun i j => B (chargeShift (tileSite i) P) (chargeShift (tileSite j) P)
  have hK (i j : Tile) (hne : j-i ∉ tileBox (2*M+4)) : K i j = 0 :=
    hB.tile_range hx.baseReal hx.baseReal hx.baseSupport hx.baseSupport hne
  have hrow (i : Tile) (_ : i ∈ S) (hi : tileWeight b R i ≠ 0) :
      (∑ j ∈ S, K i j) = 0 := by
    refine tile_padded_zero (hx.pad R i hi) ?_ (hK i)
    refine Eq.trans (sum_congr rfl fun d _ => ?_) hz
    unfold K
    rw [hB.shift_pair, add_sub_cancel_left]
  have hform : B m m = ∑ i ∈ S, ∑ j ∈ S, tileWeight b R i * tileWeight b R j * K i j := by
    simp only [m,K,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      mul_sum, mul_assoc]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [hB.symm (chargeShift (tileSite j) P) (chargeShift (tileSite i) P)]
  have hp := hB.nonneg P
  rw [hform,tile_quadratic S K _ (fun _ _ => hB.symm _ _) hrow]
  refine tile_bound_sum _ _ _ (by positivity) ?_ ?_
  · intro i _ j _ hij
    have hk : |K i j| ≤ B P P := by
      have ht := hB.product_bound (chargeShift (tileSite i) P) (chargeShift (tileSite j) P)
      rwa [hB.move,hB.move,add_self_div_two] at ht
    have hk' : - K i j ≤ B P P := (neg_le_abs _).trans hk
    rw [← mul_neg]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hk' (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (sq_le_sq.mpr
          ((hc _ _ hij).trans (le_abs_self _))) hp)) (by norm_num)
  · intro i _ j _ hij
    rw [hK i j hij,mul_zero,neg_zero,zero_div]

private theorem tile_error_estimate (hx : TileExpansion P h b L M e) (hB : VacuumForm B)
    {C : ℝ} (hC : 0 ≤ C) (R : ℕ)
    (he : ∀ i ∈ tileBox (L*(R+1)),
      |B (((R:ℝ)+1) • e R i) (((R:ℝ)+1) • e R i)| ≤ C) :
    let S := tileBox (L*(R+1))
    let d := ∑ i ∈ S, chargeShift (tileSite i) (e R i)
    B d d ≤ (S.card:ℝ) * (tileBox (2*M+4)).card * (C / ((R:ℝ)+1)^2) := by
  intro S d
  have hd (i : Tile) (hi : i ∈ S) : B (e R i) (e R i) ≤ C / ((R:ℝ)+1)^2 := by
    have hb := (le_abs_self _).trans (he i hi)
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hb
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hb
    ring
  simp only [d,map_sum,LinearMap.sum_apply]
  rw [sum_comm]
  refine tile_bound_sum (tileBox (2*M+4)) S _ (by positivity) ?_ ?_
  · intro i hi j hj _
    have ht := hB.product_bound (chargeShift (tileSite i) (e R i)) (chargeShift (tileSite j) (e R j))
    rw [hB.move,hB.move] at ht
    refine ((le_abs_self _).trans ht).trans ?_
    linarith only [hd i hi, hd j hj]
  · intro i hi j hj hne
    exact hB.tile_range (hx.real _ _ hi) (hx.real _ _ hj) (hx.support _ _ hi) (hx.support _ _ hj) hne

theorem tileBox_card_le_cubic (L R : ℕ) :
    ((tileBox (L*(R+1))).card:ℝ) ≤ (2*(L:ℝ)+1)^3 * ((R:ℝ)+1)^3 := by
  rw [tileBox_card,← mul_pow]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α:=ℝ) R]) _

namespace TileExpansion

/-- Only the fixed row of the unit-cell kernel needs to vanish.
No estimates on the current at growing radii are assumed. -/
theorem linear_bound (hx : TileExpansion P h b L M e)
    (hB : VacuumForm B) (hb : HasCompactSupport b) (hbb : ContDiff ℝ ∞ b)
    (hz : (∑ j ∈ tileBox (2*M+4), B P (chargeShift (tileSite j) P)) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R, B (h R) (h R) ≤ C * ((R:ℝ)+1) := by
  obtain ⟨C,hC,hf⟩ := hx.bound_diag hB
  obtain ⟨D,_,hc⟩ := tileWeight_lipschitz hb hbb (2*M+4)
  have hp := hB.nonneg P
  let q := ((tileBox (2*M+4)).card:ℝ)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  refine ⟨2*(2*(L:ℝ)+1)^3*q*(D^2 * B P P/2 + C),by positivity,?_⟩
  intro R
  let S := tileBox (L*(R+1))
  let m := ∑ i ∈ S, tileWeight b R i • chargeShift (tileSite i) P
  let d := ∑ i ∈ S, chargeShift (tileSite i) (e R i)
  have he : h R = m+d := by
    rw [hx.sum R, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ext x
    rfl
  let r := ((R:ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  rw [he]
  calc
    B (m+d) (m+d) ≤ 2 * (B m m + B d d) := tile_squares hB m d
    _ ≤ 2*((S.card:ℝ)*q*((D/r)^2*B P P/2) + (S.card:ℝ)*q*(C/r^2)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (tile_lead_bound hx hB hz R (hc R))
          (tile_error_estimate hx hB hC R (hf R))) (by norm_num)
    _ = (S.card:ℝ) * (2*q*(D^2*B P P/2+C)/r^2) := by
      field_simp
    _ ≤ ((2*(L:ℝ)+1)^3*r^3) * (2*q*(D^2*B P P/2+C)/r^2) :=
      mul_le_mul_of_nonneg_right (tileBox_card_le_cubic L R) (by positivity)
    _ = 2*(2*(L:ℝ)+1)^3*q*(D^2 * B P P/2 + C)*r := by
      field_simp

end TileExpansion

end
end Paper
