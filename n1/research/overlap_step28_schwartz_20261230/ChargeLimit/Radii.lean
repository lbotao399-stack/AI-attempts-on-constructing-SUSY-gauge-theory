import ChargeLimit.Stability
import ChargeLimit.Reference

/-! A pair of explicit integer radii replaces both "eventually"
quantifiers in the local Ward tests. The widths are n+1, as in the
target. Nothing in the bounds depends on a spectator word. -/
noncomputable section
open Paper Filter Metric
namespace ChargeLimit.Physical
open Cells

def supported (n : ℕ) : Set Test :=
  {f | tsupport f ⊆ closedBall (0:X) (n:ℝ)}

lemma supported.compact {n : ℕ} {f : Test} (hf : f ∈ supported n) :
    HasCompactSupport (⇑f) :=
  (isCompact_closedBall (0:X) (n:ℝ)).of_isClosed_subset (isClosed_tsupport _) hf

lemma supported.within {n : ℕ} {f : Test} (hf : f ∈ supported n) : Within 0 n f := by
  intro x hx
  rw [point_zero,sub_zero]
  exact mem_closedBall_zero_iff.mp (hf hx)

lemma supported.mono {n m : ℕ} {f : Test} (hf : f ∈ supported n) (hn : n ≤ m) :
    f ∈ supported m :=
  fun _ hx => closedBall_subset_closedBall (by exact_mod_cast hn) (hf hx)

lemma supported.conj {n : ℕ} {f : Test} (hf : f ∈ supported n) :
    mirror f ∈ supported n := by
  change tsupport (mirror f) ⊆ _
  rwa [mirror_support]

lemma supported.exists {f : Test} (hf : HasCompactSupport (⇑f)) :
    ∃ n, f ∈ supported n := by
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport f) from hf).exists_bound_of_continuousOn
    (f:=id) continuousOn_id
  obtain ⟨n,hn⟩ := exists_nat_ge R
  exact ⟨n,fun x hx => mem_closedBall_zero_iff.mpr ((hR x hx).trans hn)⟩

/-- If the insertion is in the closed n-ball, a width of 2n+4
leaves a strict spacelike margin, even at the ends of the clock. -/
def innerIndex (n : ℕ) : ℕ := 2 * n + 3
def coverRadius (i : ℕ) : ℕ := 4 * (i+1)
def outerIndex (n : ℕ) : ℕ := innerIndex (coverRadius (innerIndex n))

def doubleAt {T : QuantumTheory} (J K : ℕ → Op T) (n : ℕ) (l : Paper.Field) (f : Test) :=
  twice J K (innerIndex n) (outerIndex n) (T.field l f) (sign (parity l))

lemma footprint_size (m : ℕ) (x : X) : ‖footprint m x‖ = ‖space x‖ / length m := by
  rw [footprint,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (length_pos m).le),
    ← div_eq_inv_mul]

lemma standard_flat (m : ℕ) {x : X} (hx : ‖space x‖ ≤ length m) :
    standard m x = (τ (x 3):ℂ) := by
  have hm : footprint m x ∈ closedBall (0:Spatial) (unitBump Spatial).rIn := by
    rw [mem_closedBall_zero_iff,footprint_size]
    exact (div_le_one (length_pos m)).mpr hx
  rw [standard_eq,(unitBump Spatial).one_of_mem_closedBall hm,mul_one]

lemma standard_covered (m : ℕ) : standard m ∈ supported (coverRadius m) := by
  have hi : (1:ℝ) ≤ length m := by simp [length]
  have hs : Function.support (standard m) ⊆ closedBall (0:X) (coverRadius m:ℝ) := by
    intro x hx
    have ht : |x 3| ≤ 2 := by
      by_contra! h
      exact hx (by simp [standard_eq,τ_zero h])
    have hb : ‖space x‖ ≤ 2 * length m := by
      by_contra! h
      have hz : (unitBump Spatial).rOut ≤ dist (footprint m x) 0 := by
        rw [dist_zero_right,footprint_size]
        exact (le_div_iff₀ (length_pos m)).mpr h.le
      exact hx (by simp [standard_eq,(unitBump Spatial).zero_of_le_dist hz])
    have hn (i : Fin 4) : ‖x i‖ ≤ 2 * length m := by
      cases i using Fin.lastCases with
      | last => rw [Real.norm_eq_abs]; exact ht.trans (by linarith)
      | cast i => exact (norm_le_pi_norm (space x) i).trans hb
    rw [mem_closedBall_zero_iff]
    apply le_of_sq_le_sq _ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_sum (s:=Finset.univ)
      fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hn i) 2).trans ?_
    simp [coverRadius,length]
    nlinarith
  exact closure_minimal hs isClosed_closedBall

variable {T : QuantumTheory} {J K : Current T} {s t : ℂ} {A B : Op T} {i j n : ℕ}

lemma field_at (V : Kinematics T) (J : Current T) (l : Paper.Field) {f : Test}
    (hf : f ∈ supported n) : StableAt J (T.field l f) (sign (parity l)) (innerIndex n) := by
  filter_upwards [eventually_ge_atTop (innerIndex n)] with m hm
  have hh : length (innerIndex n) ≤ length m := by
    unfold length
    gcongr
  have hs : Outside (length (innerIndex n)) 2 (standard (innerIndex n) - standard m) := by
    apply outside_of_bounds
    · intro x hx
      rw [sub_apply,standard_flat _ hx.le,standard_flat _ (hx.le.trans hh),sub_self]
    · intro x hx
      simp [standard_eq,τ_zero hx]
  have he := (J.odd 3).shell_swap V l hs (supported.within hf) (by
    simp [length,innerIndex]; linarith)
  rw [(J.odd 3).sub V] at he
  exact LinearMap.ext he.of_sub

lemma odd_at (V : Kinematics T) (J : Current T) {G : Test → Op T}
    (h : OddForm T G) {f : Test} (hf : f ∈ supported n) :
    StableAt J (G f) (-1) (innerIndex n) := by
  induction h generalizing f with
  | zero => simp [StableAt]
  | field l he => simpa only [he,sign,if_true] using field_at V J l hf
  | add _ _ ih ik =>
    filter_upwards [ih hf,ik hf] with m hm km
    rw [δ_add,δ_add _ _ _ (-1),hm,km]
  | smul z _ ih =>
    filter_upwards [ih hf] with m hm
    rw [δ_scale,δ_scale _ _ (-1),hm]
  | conj _ ih => exact ih (supported.conj hf)

lemma StableAt.mul (h : StableAt J A s i) (g : StableAt J B t i) :
    StableAt J (A*B) (s*t) i := by
  filter_upwards [h,g] with j hj gj
  rw [δ_mul,δ_mul _ _ _ s t,hj,gj]

lemma StableAt.action (h : StableAt J A s j) (g : StableAt J (K.J standard i) (-1) j) :
    StableAt J (δ (K.J standard i) A s) (-s) j := by
  have h₁ := g.mul h
  have h₂ := h.mul g
  rw [neg_one_mul] at h₁
  rw [mul_neg_one] at h₂
  filter_upwards [h₁,h₂] with n hn gn
  let U := K.J standard i
  change δ (J.J standard j) (U*A - s • (A*U)) (-s) =
    δ (J.J standard n) (U*A - s • (A*U)) (-s)
  rw [δ_sub,δ_sub (J.J standard n),δ_scale,δ_scale (J.J standard n),hn,gn]

lemma action_at (V : Kinematics T) (J K : Current T) (l : Paper.Field) {f : Test}
    (hf : f ∈ supported n) :
    StableAt J (δ (K.J standard (innerIndex n)) (T.field l f) (sign (parity l)))
      (-(sign (parity l))) (outerIndex n) := by
  have hn : n ≤ coverRadius (innerIndex n) := by unfold innerIndex coverRadius; omega
  exact (field_at V J l (supported.mono hf hn)).action
    (odd_at V J (K.odd 3) (standard_covered (innerIndex n)))

theorem twice_at (V : Kinematics T) (J K : Current T) (l : Paper.Field) {f : Test}
    (hf : f ∈ supported n) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      twice (J.J standard) (K.J standard) i j (T.field l f) (sign (parity l)) =
      twice (J.J standard) (K.J standard) (innerIndex n) (outerIndex n)
        (T.field l f) (sign (parity l)) := by
  filter_upwards [field_at V J l hf,field_at V K l hf] with i hi gi
  filter_upwards [action_at V J K l hf,action_at V K J l hf] with j hj gj
  unfold twice
  rw [← hi,← gi,hj,gj]

end ChargeLimit.Physical
