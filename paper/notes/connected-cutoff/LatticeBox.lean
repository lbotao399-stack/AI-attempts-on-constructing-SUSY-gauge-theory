import ParityUniform
import Mathlib.Data.Int.Interval

/-! # Volume-independent coefficient bounds for compactly supported tests

The integer representative used in `Paper.position` is injective for
each period. Counting only the sampled support cancels the lattice
spacing factor, with no restriction on the physical side length.
-/
namespace Paper.Reflection
open scoped SchwartzMap
noncomputable section
variable {N : ℕ+} {k : ℕ} {a R B : ℝ}

/-- Counting in the box before multiplying by the lattice-spacing power. -/
theorem lattice_box_card (ha : 0 < a) (hR : 0 ≤ R)
    (s : Finset (Fin k → Lattice N))
    (hs : ∀ x ∈ s, ∀ i j, |position a (x i) j| ≤ R) :
    s.card ≤ (2 * ⌊R/a⌋₊ + 1)^(4*k) := by
  let m := ⌊R/a⌋₊
  let I := Finset.Icc (-(m:ℤ)) (m:ℤ)
  have hx (x : ↥s) (i : Fin k) (j : Fin 4) : (x.val i j).valMinAbs ∈ I := by
    have h := hs x.val x.property i j
    change |a * ((x.val i j).valMinAbs : ℝ)| ≤ R at h
    rw [abs_mul,abs_of_pos ha,mul_comm,← le_div_iff₀ ha] at h
    have hn : (x.val i j).valMinAbs.natAbs ≤ m := by
      apply (Nat.le_floor_iff (div_nonneg hR ha.le)).mpr
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      exact h
    have hh : |(x.val i j).valMinAbs| ≤ (m:ℤ) := by
      simpa using (Int.ofNat_le.mpr hn)
    exact Finset.mem_Icc.mpr (abs_le.mp hh)
  let F : ↥s → Fin k → Fin 4 → ↥I :=
    fun x i j => ⟨(x.val i j).valMinAbs,hx x i j⟩
  have hf : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    funext i j
    exact ZMod.injective_valMinAbs (congrArg Subtype.val (congrFun (congrFun hxy i) j))
  have hc : I.card = 2*m+1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  have hb := Fintype.card_le_of_injective F hf
  simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,hc,← pow_mul] at hb
  exact hb

/-- The dimensional factor is `(2R+a)^(4k)`, including for the empty tuple. -/
theorem lattice_box_volume (ha : 0 < a) (hR : 0 ≤ R)
    (s : Finset (Fin k → Lattice N))
    (hs : ∀ x ∈ s, ∀ i j, |position a (x i) j| ≤ R) :
    (s.card:ℝ) * a^(4*k) ≤ (2*R+a)^(4*k) := by
  have hc : (s.card:ℝ) ≤ (2 * (⌊R/a⌋₊:ℝ) + 1)^(4*k) := by
    exact_mod_cast lattice_box_card ha hR s hs
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg ha.le _)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hR ha.le))
  linarith only [h]

theorem lattice_sum_box (N : ℕ+) (f : (Fin k → Space) → ℂ)
    (ha : 0 < a) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hf : ∀ y ∈ Function.support f, ‖f y‖ ≤ B)
    (hs : ∀ y ∈ Function.support f, ∀ i j, |y i j| ≤ R) :
    ∑ x : Fin k → Lattice N, ‖(a:ℂ)^(4*k) * f (fun i => position a (x i))‖ ≤
      B * (2*R+a)^(4*k) := by
  classical
  let p := fun x : Fin k → Lattice N => fun i => position a (x i)
  let s := Finset.univ.filter (fun x => p x ∈ Function.support f)
  have hv := lattice_box_volume ha hR s (fun x hx => hs _ (Finset.mem_filter.mp hx).2)
  calc
    _ = ∑ x ∈ s, ‖(a:ℂ)^(4*k) * f (p x)‖ := by
      refine (Finset.sum_subset (Finset.subset_univ s) ?_).symm
      intro x hx h
      have hz : f (p x) = 0 := by
        by_contra he
        exact h (Finset.mem_filter.mpr ⟨hx,he⟩)
      rw [hz,mul_zero,norm_zero]
    _ ≤ ∑ _x ∈ s, a^(4*k) * B := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_left (hf _ (Finset.mem_filter.mp hx).2) (pow_nonneg ha.le _)
    _ = B * ((s.card:ℝ) * a^(4*k)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv hB

theorem lattice_sum_bounded (N : ℕ+) (f : (Fin k → Space) → ℂ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hf : ∀ y ∈ Function.support f, ‖f y‖ ≤ B)
    (hs : ∀ y ∈ Function.support f, ∀ i j, |y i j| ≤ R) :
    ∑ x : Fin k → Lattice N, ‖(a:ℂ)^(4*k) * f (fun i => position a (x i))‖ ≤
      B * (2*R+1)^(4*k) :=
  (lattice_sum_box N f ha hR hB hf hs).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_right ha1 (2*R)) _) hB)


/-- One norm bound and one spatial and temporal box work for all samplings. -/
theorem compact_test_box (f : (Fin k → Space) → ℂ) (hc : Continuous f)
    (hs : HasCompactSupport f) :
    ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧ (∀ y ∈ Function.support f, ‖f y‖ ≤ B) ∧
      (∀ y ∈ Function.support f, ∀ i j, |y i j| ≤ R) := by
  have he : Continuous (fun y : Fin k → Space => fun i j => y i j) := by fun_prop
  obtain ⟨B,hB⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨R,hR⟩ := hs.isCompact.exists_bound_of_continuousOn he.continuousOn
  refine ⟨max 0 B,max 0 R,le_max_left _ _,le_max_left _ _,
    fun y hy => (hB y (subset_tsupport _ hy)).trans (le_max_right _ _),?_⟩
  intro y hy i j
  exact (norm_le_pi_norm (fun j => y i j) j).trans
    ((norm_le_pi_norm (fun i j => y i j) i).trans
      ((hR y (subset_tsupport _ hy)).trans (le_max_right _ _)))

theorem lattice_sum_compact (f : (Fin k → Space) → ℂ) (hc : Continuous f)
    (hs : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ+) (a : ℝ), 0 < a → a ≤ 1 →
      ∑ x : Fin k → Lattice N, ‖(a:ℂ)^(4*k) * f (fun i => position a (x i))‖ ≤ B := by
  obtain ⟨C,R,hC,hR,hf,hbox⟩ := compact_test_box f hc hs
  exact ⟨C*(2*R+1)^(4*k),by positivity,fun N _ ha ha1 =>
    lattice_sum_bounded N f ha ha1 hR hC hf hbox⟩

/-- Directly applicable to arbitrary restrictions of the field-sum index set. -/
theorem latticeCoefficient_compact (f : (Fin k → Space) → ℂ) (hc : Continuous f)
    (hs : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ+) (a : ℝ), 0 < a → a ≤ 1 →
      ∀ (s : Finset (Fin k → Lattice N)) (U : GaugeField (N*2)),
      ∑ x ∈ s, ‖latticeCoefficient a f x U‖ ≤ B := by
  obtain ⟨B,hB,hf⟩ := lattice_sum_compact f hc hs
  refine ⟨B,hB,?_⟩
  intro N a ha ha1 s U
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun _ _ _ => norm_nonneg _)).trans (hf N a ha ha1)

/-- The coefficient exponent in the uniform sign estimate may be taken as zero. -/
theorem latticeCoefficient_timeOrdered (f : 𝓢(Fin k → Space,ℂ)) (hf : TimeOrdered f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ+) (a : ℝ), 0 < a → a ≤ 1 →
      ∀ (s : Finset (Fin k → Lattice N)) (U : GaugeField (N*2)),
      ∑ x ∈ s, ‖latticeCoefficient a f x U‖ ≤ B * (N.val:ℝ)^0 := by
  simpa only [pow_zero,mul_one] using latticeCoefficient_compact f f.continuous hf.1

end
end Paper.Reflection
