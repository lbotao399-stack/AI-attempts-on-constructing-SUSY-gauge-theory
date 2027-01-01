import TargetReconstruction.Turn.Nodes
import TargetReconstruction.Periodic.PointGeometry
import TargetReconstruction.Rotation.IntegrateLifts

/-! # Generation of right angles by coordinate turns -/

namespace TargetReconstruction
open Matrix Complex Paper
noncomputable section

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ

private def u : Fin 4 → M := ![!![0,-I;-I,0], !![0,-1;1,0], !![-I,0;0,I], 1]
private def v : Fin 4 → M := ![!![0,I;I,0], !![0,1;-1,0], !![I,0;0,-I], 1]

private def blocks := reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := 2) (n := 2))

private lemma gammaBlocks (i : Fin 4) : gamma i = blocks (fromBlocks 0 (u i) (v i) 0) := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> rfl

private lemma uv (i : Fin 4) : u i * v i = 1 ∧ v i * u i = 1 := by
  have h : gamma i * gamma i = 1 := YM.CF.gammaOne i
  rw [gammaBlocks, ← map_mul, ← map_one blocks, blocks.injective.eq_iff, fromBlocks_multiply, ← fromBlocks_one,
    fromBlocks_inj] at h
  simpa using h

private lemma anti {i j : Fin 4} (ne : i ≠ j) : u i * v j = -(u j * v i) ∧ v i * u j = -(v j * u i) := by
  have h : gamma i * gamma j = -(gamma j * gamma i) := YM.CF.gammaSwap i j ne
  rw [gammaBlocks, gammaBlocks, ← map_mul, ← map_mul, ← map_neg, blocks.injective.eq_iff,
    fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg, fromBlocks_inj] at h
  simpa using h

private lemma detBlocks {i j : Fin 4} (ne : i ≠ j) :
    det (1 + u i * v j) = 2 ∧ det (1 + v i * u j) = 2 := by
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | skip
  all_goals norm_num [u, v, det_fin_two, mul_add, add_mul] <;> ring

private def c : ℂ := ((√2 : ℝ) : ℂ)⁻¹

private lemma c_sq : c ^ 2 * 2 = 1 := by
  unfold c
  rw [inv_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma liftBlocks {i j : Fin 4} (ne : i ≠ j) :
    ∃ A B : SL2, QuarterLift i j A B ∧ (A⁻¹).val = c • (1 + u i * v j) ∧ B.valᵀ = c • (1 + v i * u j) := by
  let X : SL2 := ⟨c • (1 + u i * v j), by rw [det_smul, (detBlocks ne).1, Fintype.card_fin, c_sq]⟩
  let Y : SL2 := ⟨(c • (1 + v i * u j))ᵀ, by rw [det_transpose, det_smul, (detBlocks ne).2, Fintype.card_fin, c_sq]⟩
  have ha : (X⁻¹⁻¹).val = c • (1 + u i * v j) := by rw [inv_inv]
  have hb : Y.valᵀ = c • (1 + v i * u j) := transpose_transpose _
  refine ⟨X⁻¹, Y, ?_, ha, hb⟩
  change blocks (fromBlocks (X⁻¹⁻¹).val 0 0 Y.valᵀ) = c • (1 + gamma i * gamma j)
  rw [ha, hb, gammaBlocks, gammaBlocks, ← map_mul, ← map_one blocks, ← map_add, ← map_smul]
  congr 1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_add, fromBlocks_smul]
  simp

private def axis (k : Fin 4) : Space := EuclideanSpace.single k 1

private lemma quat_axis (k : Fin 4) : quaternion (axis k) = u k := by
  rw [Rotation.Integration.quat]
  have e (i) : axis k i = if i = k then 1 else 0 := PiLp.single_apply _ _ _ _ _
  simp only [e]
  fin_cases k <;> simp +decide [u]
  exact Matrix.one_fin_two.symm

private lemma quat_neg (x : Space) : quaternion (-x) = -quaternion x := by
  simp [quaternion, Finset.sum_neg_distrib, neg_sub]; abel

private lemma axis_unique {i j : Fin 4} (h : u i = u j ∨ u i = -u j) : i = j := by
  by_contra ne
  rw [← quat_axis, ← quat_axis, ← quat_neg] at h
  rcases h with h | h <;>
    have e := congrArg (fun z : Space => z i) (Periodic.Point.quat_inj h) <;>
    simp [axis, ne] at e

private lemma signed_axis (x : Space) (hx : ‖x‖ = 1) (h : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1) :
    ∃ j, x = axis j ∨ x = -axis j := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! e
    have : x = 0 := by ext i; exact e i
    simp [this] at hx
  have hj' := (h j).resolve_left hj
  have s : ∑ i, ‖x i‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at s
  have sj : ‖x j‖ ^ 2 = 1 := by rcases hj' with e|e <;> simp [e]
  rw [sj, add_eq_right] at s
  have z (i) (hi : i ≠ j) : x i = 0 := by
    have t := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖x i‖)).mp s i (by simp [hi])
    simpa using t
  refine ⟨j, ?_⟩
  rcases hj' with e|e
  · left; ext i; by_cases hi : i = j <;> simp [axis, hi, e, z]
  · right; ext i; by_cases hi : i = j <;> simp [axis, hi, e, z]

private def act (A B : SL2) (x : M) : M := A.val * x * B.valᵀ

private def signed (A B : SL2) := ∀ k, ∃ j, act A B (u k) = u j ∨ act A B (u k) = -u j

private lemma signed_of_angle {A B : SL2} (h : RightAngle A B) : signed A B := by
  obtain ⟨L, hL⟩ := Periodic.Point.turn h
  obtain ⟨R, hr, he⟩ := h.2.2
  intro k
  have eq : WithLp.toLp 2 (R *ᵥ (axis k).ofLp) = L (axis k) := (hL _ _).mp (hr _)
  have e (i) : L (axis k) i = R i k := by
    rw [← eq]
    change (R *ᵥ Pi.single k 1) i = _
    simp [mulVec_single]
  obtain ⟨j, hj⟩ := signed_axis (L (axis k)) (by simp [axis]) (fun i => by rw [e]; exact he i k)
  refine ⟨j, ?_⟩
  rw [act, ← quat_axis, ← (hL _ (L (axis k))).mpr rfl]
  rcases hj with hj|hj <;> simp [hj, quat_neg, quat_axis]

private lemma act_mul (A B C D : SL2) (x : M) :
    act (C * A) (D * B) x = act C D (act A B x) := by
  change C.val * A.val * x * (D.val * B.val)ᵀ = C.val * (A.val * x * B.valᵀ) * D.valᵀ
  rw [transpose_mul]; simp only [mul_assoc]

private lemma act_neg (A B : SL2) (x : M) : act A B (-x) = -act A B x := by simp [act]

private lemma act_inj (A B : SL2) : Function.Injective (act A B) := by
  apply Function.LeftInverse.injective (g := act A⁻¹ B⁻¹)
  intro x
  rw [← act_mul, inv_mul_cancel, inv_mul_cancel]
  simp [act]

private lemma back {A B : SL2} {x y : M} (e : (A⁻¹).val * x = y * B.valᵀ) : act A⁻¹ B⁻¹ x = y := by
  have h : (B⁻¹).val * B.val = 1 := congrArg Subtype.val (inv_mul_cancel B)
  rw [act, e, mul_assoc, ← transpose_mul, h, transpose_one, mul_one]

/-- The inverse lift on basis quaternions. -/
private lemma plane {i j : Fin 4} (ne : i ≠ j) :
    ∃ A B : SL2, QuarterLift i j A B ∧ act A⁻¹ B⁻¹ (u j) = u i ∧ act A⁻¹ B⁻¹ (u i) = -u j ∧
      ∀ k, k ≠ i → k ≠ j → act A⁻¹ B⁻¹ (u k) = u k := by
  obtain ⟨A, B, q, ha, hb⟩ := liftBlocks ne
  refine ⟨A, B, q, back ?_, back ?_, fun k hi hj => back ?_⟩
  · rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one,
      mul_assoc, (uv j).2, mul_one, ← mul_assoc, (uv i).1, one_mul, add_comm]
  · rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, neg_mul, add_mul, mul_add, one_mul, mul_one,
      (anti ne).1, neg_mul, mul_assoc, (uv i).2, mul_one, ← mul_assoc, (anti ne.symm).1,
      neg_mul, mul_assoc, (uv j).2, mul_one, neg_add, neg_neg, add_comm]
  · rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one,
      mul_assoc, (anti hj.symm).2, mul_neg, ← mul_assoc, (anti hi.symm).1, neg_mul, neg_neg, mul_assoc]

private lemma powerBlock {x : M} (hx : x * x = -1) : (c • (1 + x)) ^ 4 = -1 := by
  have sq : (c • (1 + x)) ^ 2 = x := by
    rw [smul_pow, pow_two (1 + x), add_mul, mul_add x, hx, one_mul, mul_one,
      show 1 + x + (x + -1) = (2 : ℂ) • x by rw [two_smul]; abel, smul_smul, c_sq, one_smul]
  rw [show 4 = 2 * 2 by decide, pow_mul, sq, pow_two, hx]

private lemma fullTurn :
    ∃ A B : SL2, QuarterLift 0 1 A B ∧ A ^ 4 = -1 ∧ B ^ 4 = -1 := by
  have ne : (0 : Fin 4) ≠ 1 := by decide
  obtain ⟨A, B, q, ha, hb⟩ := liftBlocks ne
  refine ⟨A, B, q, ?_, ?_⟩
  · have e : (A⁻¹) ^ 4 = -1 := by
      apply Subtype.ext
      change (A⁻¹).val ^ 4 = (-1 : M)
      rw [ha]
      apply powerBlock
      rw [← mul_assoc, mul_assoc (u 0) (v 1), (anti ne.symm).2, mul_neg, ← mul_assoc, (uv 0).1, one_mul, neg_mul, (uv 1).1]
    simpa using congrArg Inv.inv e
  · apply Subtype.ext
    apply transpose_injective
    change (B.val ^ 4)ᵀ = (-1 : M)ᵀ
    rw [transpose_pow, hb, transpose_neg, transpose_one]
    apply powerBlock
    rw [← mul_assoc, mul_assoc (v 0) (u 1), (anti ne.symm).1, mul_neg, ← mul_assoc, (uv 0).2, one_mul, neg_mul, (uv 1).2]

private def stable (P : SL2 → SL2 → Prop) :=
  ∀ i j, i ≠ j → ∀ A B C D : SL2, QuarterLift i j C D → P A B → P (C * A) (D * B)

private def ready (k : Fin 4) (A B : SL2) :=
  signed A B ∧ ∀ l, k < l → act A B (u l) = u l

private lemma reducePlane {P : SL2 → SL2 → Prop} (step : stable P) {i j k : Fin 4}
    (ne : i ≠ j) (hi : i ≤ k) (hj : j ≤ k) {A B : SL2} (h : ready k A B) :
    ∃ C D, ready k C D ∧ (P C D → P A B) ∧
      (act A B (u k) = u j → act C D (u k) = u i) ∧ (act A B (u k) = -u i → act C D (u k) = u j) := by
  obtain ⟨E, F, q, ej, ei, other⟩ := plane ne
  refine ⟨E⁻¹ * A, F⁻¹ * B, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro l
    obtain ⟨r, hr⟩ := h.1 l
    rw [act_mul]
    by_cases a : r = i
    · exact ⟨j, by rcases hr with hr|hr <;> simp [hr, a, act_neg, ei]⟩
    by_cases b : r = j
    · exact ⟨i, by rcases hr with hr|hr <;> simp [hr, b, act_neg, ej]⟩
    exact ⟨r, by rcases hr with hr|hr <;> simp [hr, act_neg, other r a b]⟩
  · intro l hl
    rw [act_mul, h.2 l hl, other l (by omega) (by omega)]
  · intro p
    simpa only [mul_inv_cancel_left] using step i j ne _ _ E F q p
  · intro e; rw [act_mul, e, ej]
  · intro e; rw [act_mul, e, act_neg, ei, neg_neg]

/-- Fix the next axis, keeping every higher axis fixed. Axis zero is available for a sign change. -/
private lemma reduceAxis {P : SL2 → SL2 → Prop} (step : stable P) {k : Fin 4} (hk : 0 < k)
    {A B : SL2} (h : ready k A B) : ∃ C D, ready k C D ∧ act C D (u k) = u k ∧ (P C D → P A B) := by
  obtain ⟨j, hj⟩ := h.1 k
  have le : j ≤ k := by
    by_contra! lt
    have e := h.2 j lt
    apply lt.ne
    apply axis_unique
    rcases hj with hj|hj
    · exact Or.inl (act_inj A B (hj.trans e.symm))
    · exact Or.inr (act_inj A B (by rw [act_neg, e, hj]))
  by_cases ne : k = j
  · subst j
    rcases hj with hj|hj
    · exact ⟨A, B, h, hj, id⟩
    obtain ⟨C, D, h', p, _, g⟩ := reducePlane step hk.ne' le_rfl hk.le h
    obtain ⟨E, F, h'', p', f, _⟩ := reducePlane step hk.ne' le_rfl hk.le h'
    exact ⟨E, F, h'', f (g hj), p ∘ p'⟩
  rcases hj with hj|hj
  · obtain ⟨C, D, h', p, f, _⟩ := reducePlane step ne le_rfl le h
    exact ⟨C, D, h', f hj, p⟩
  · obtain ⟨C, D, h', p, _, g⟩ := reducePlane step (Ne.symm ne) le le_rfl h
    exact ⟨C, D, h', g hj, p⟩

private lemma central {A : SL2} (h₁ : A.val * u 1 = u 1 * A.val) (h₂ : A.val * u 2 = u 2 * A.val) :
    A = 1 ∨ A = -1 := by
  have d := congrArg (fun m : M => m 0 1) h₁
  have p := congrArg (fun m : M => m 0 1) h₂
  have q := congrArg (fun m : M => m 1 0) h₂
  simp [u, Matrix.mul_apply, Fin.sum_univ_two] at d p q
  have b : A.val 0 1 = 0 := by
    apply mul_right_cancel₀ I_ne_zero
    linear_combination p / 2
  have c : A.val 1 0 = 0 := by
    apply mul_right_cancel₀ I_ne_zero
    linear_combination -q / 2
  have e : A.val 0 0 ^ 2 = 1 := by
    have t := A.property
    rwa [det_fin_two, b, zero_mul, sub_zero, ← d, ← pow_two] at t
  rcases sq_eq_one_iff.mp e with r|r
  · left
    apply Subtype.ext
    change A.val = (1 : M)
    ext i j; fin_cases i <;> fin_cases j <;> simp [b, c, ← d, r]
  · right
    apply Subtype.ext
    change A.val = (-1 : M)
    ext i j; fin_cases i <;> fin_cases j <;> simp [b, c, ← d, r]

/-- Fixing the time axis and two spatial axes determines the pair up to the common sign. -/
private lemma kernelPair {A B : SL2} (h₁ : act A B (u 1) = u 1) (h₂ : act A B (u 2) = u 2)
    (h₃ : act A B (u 3) = u 3) : (A = 1 ∧ B = 1) ∨ (A = -1 ∧ B = -1) := by
  change A.val * 1 * B.valᵀ = 1 at h₃
  rw [mul_one] at h₃
  have ba : B.valᵀ * A.val = 1 := mul_eq_one_comm.mp h₃
  have comm (i) (h : act A B (u i) = u i) : A.val * u i = u i * A.val := by
    have t := congrArg (fun m : M => m * A.val) h
    simpa only [act, mul_assoc, ba, mul_one] using t
  rcases central (comm 1 h₁) (comm 2 h₂) with rfl|rfl
  · left
    refine ⟨rfl, Subtype.ext (transpose_injective ?_)⟩
    change (1 : M) * B.valᵀ = 1 at h₃
    change B.valᵀ = (1 : M)ᵀ
    simpa using h₃
  · right
    refine ⟨rfl, Subtype.ext (transpose_injective ?_)⟩
    change (-1 : M) * B.valᵀ = 1 at h₃
    change B.valᵀ = (-1 : M)ᵀ
    rw [neg_one_mul, neg_eq_iff_eq_neg] at h₃
    simpa using h₃

theorem quarterGenerate : QuarterGenerate := by
  intro P one step A B h
  have r : ready 3 A B := ⟨signed_of_angle h, fun i hi => by omega⟩
  obtain ⟨C, D, r₃, e₃, p₃⟩ := reduceAxis step (by decide : (0 : Fin 4) < 3) r
  have s : ready 2 C D := ⟨r₃.1, fun i hi => by rw [show i = 3 by omega, e₃]⟩
  obtain ⟨E, F, r₂, e₂, p₂⟩ := reduceAxis step (by decide : (0 : Fin 4) < 2) s
  have t : ready 1 E F := by
    refine ⟨r₂.1, fun i hi => ?_⟩
    by_cases h : i = 2
    · rw [h, e₂]
    exact r₂.2 i (by omega)
  obtain ⟨G, H, r₁, e₁, p₁⟩ := reduceAxis step (by decide : (0 : Fin 4) < 1) t
  apply p₃
  apply p₂
  apply p₁
  rcases kernelPair e₁ (r₁.2 2 (by decide)) (r₁.2 3 (by decide)) with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact one
  obtain ⟨X, Y, q, hx, hy⟩ := fullTurn
  have powers (n : ℕ) : P (X ^ n) (Y ^ n) := by
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [pow_succ', pow_succ']
      exact step 0 1 (by decide) _ _ _ _ q ih
  simpa only [hx, hy] using powers 4

end
end TargetReconstruction
