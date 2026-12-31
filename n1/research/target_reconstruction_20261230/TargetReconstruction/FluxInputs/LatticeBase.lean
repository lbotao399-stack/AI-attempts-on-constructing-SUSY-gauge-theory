import TargetReconstruction.FluxInputs.Nodes

namespace TargetReconstruction.Flux.Lattice
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

abbrev X := Fin 3 → ℝ
abbrev Z := Fin 3 → ℤ

def pt (m : Z) : X := fun i => (m i : ℝ)
def box (n : ℕ) : Finset Z := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- Box membership is a bound in the maximum norm. -/
theorem mem_box {m : Z} {n : ℕ} : m ∈ box n ↔ ‖pt m‖ ≤ n := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, pt, Real.norm_eq_abs, abs_le]
  norm_cast

/-- A box has the cube of its side length many points. -/
theorem card_box (n : ℕ) : ((box n).card : ℝ) = (2 * (n : ℝ) + 1)^3 := by
  have e : (Finset.Icc (-(n : ℤ)) n).card = 2*n+1 := by rw [Int.card_Icc]; omega
  simp [box, Fintype.card_piFinset, e]

/-- The spatial coordinates form a contraction. -/
def space : Space →L[ℝ] X := ContinuousLinearMap.pi fun i => EuclideanSpace.proj i.castSucc

/-- The spatial projection does not increase norms. -/
theorem space_le (x : Space) : ‖space x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le x i.castSucc

/-- A spatial translate has its prescribed space coordinates. -/
@[simp] theorem space_in (a : X) : space (inSpace a) = a := by
  ext i
  change inSpace a i.castSucc = _
  simp [inSpace]

/-- Spatial translations leave time fixed. -/
@[simp] theorem time_in (a : X) : inSpace a 3 = 0 := by
  change inSpace a (Fin.last 3) = _
  exact Fin.snoc_last (α := fun _ => ℝ) 0 a

/-- The embedding of the lattice preserves addition. -/
@[simp] theorem pt_add (m n : Z) : pt (m+n) = pt m + pt n := by ext; simp [pt]

/-- Lattice differences are spatial differences. -/
@[simp] theorem pt_sub (m n : Z) : pt (m-n) = pt m - pt n := by ext; simp [pt]

/-- Negating a lattice point negates its position. -/
@[simp] theorem pt_neg (m : Z) : pt (-m) = -pt m := by ext; simp [pt]

/-- A compactly supported function vanishes beyond a fixed nonnegative radius. -/
theorem radius {E F : Type} [NormedAddCommGroup E] [Zero F] {f : E → F}
    (hf : HasCompactSupport f) : ∃ r : ℝ, 0 ≤ r ∧ ∀ x ∈ tsupport f, ‖x‖ ≤ r := by
  obtain ⟨r,hr⟩ := hf.isCompact.isBounded.exists_norm_le
  exact ⟨max 0 r, le_max_left _ _, fun x hx => (hr x hx).trans (le_max_right _ _)⟩

/-- A product profile is a real Schwartz test. -/
theorem profile {t : ℝ → ℝ} {c : X → ℝ} (ht : ContDiff ℝ ∞ t)
    (st : HasCompactSupport t) (hc : ContDiff ℝ ∞ c) (sc : HasCompactSupport c) :
    ∃ f : Test, HasCompactSupport f ∧ ∀ x, f x = ↑(t (x 3) * c (space x)) := by
  obtain ⟨r,hr,br⟩ := radius st
  obtain ⟨s,hs,bs⟩ := radius sc
  have h : HasCompactSupport fun x : Space => ((t (x 3) * c (space x) : ℝ) : ℂ) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) (2*(r+s)))
    intro x hx
    have hx1 : t (x 3) ≠ 0 := fun e => hx (by simp [e])
    have hx2 : c (space x) ≠ 0 := fun e => hx (by simp [e])
    have h3 := br _ (subset_tsupport _ hx1)
    have hi (i : Fin 3) : ‖x i.castSucc‖ ≤ s :=
      (norm_le_pi_norm (space x) i).trans (bs _ (subset_tsupport _ hx2))
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [Fin.sum_univ_castSucc]
    have h2 : ∑ i : Fin 3, ‖x i.castSucc‖ ^ 2 ≤ ∑ _i : Fin 3, s^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    change _ + ‖x 3‖ ^ 2 ≤ _
    norm_num only [Nat.cast_ofNat] at h2
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 2]
  exact ⟨h.toSchwartzMap (ofRealCLM.contDiff.comp
    ((ht.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).contDiff).mul
      (hc.comp space.contDiff))), h, fun x => rfl⟩

/-- A smooth compactly supported normalized time profile exists. -/
theorem time_exists : ∃ t : ℝ → ℝ, ContDiff ℝ ∞ t ∧ HasCompactSupport t ∧ ∫ x, t x = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  exact ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, b.integral_normed⟩

end
end TargetReconstruction.Flux.Lattice

