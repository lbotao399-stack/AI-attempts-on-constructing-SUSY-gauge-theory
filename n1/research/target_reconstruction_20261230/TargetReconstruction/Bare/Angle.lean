import TargetReconstruction.Bare.Nodes

/-! # Right angles on the integer lattice -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

namespace BareAngle

abbrev ZMat := Matrix (Fin 4) (Fin 4) ℤ
abbrev RMat := Matrix (Fin 4) (Fin 4) ℝ

lemma unique {A B : SL2} {R S : RMat} (h : Turns A B R) (k : Turns A B S) : R = S := by
  apply Matrix.mulVec_injective
  funext x
  exact congrArg WithLp.ofLp (Periodic.Point.quat_inj
    ((h (WithLp.toLp 2 x)).trans (k (WithLp.toLp 2 x)).symm))

end BareAngle

theorem angleMatrix : AngleMatrix := by
  rintro A B ⟨_, _, R, hR, hr⟩
  have lifts (i j) : ∃ z : ℤ, (z : ℝ) = R i j := by
    rcases hr i j with e | e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
  choose m hm using lifts
  have e : (Matrix.of m).map Int.cast = R := Matrix.ext hm
  refine ⟨Matrix.of m, by change Turns A B ((Matrix.of m).map Int.cast); rwa [e], fun N hn => ?_⟩
  ext i j
  apply Int.cast_injective (α := ℝ)
  exact congrArg (fun X => X i j) ((BareAngle.unique hn hR).trans e.symm)

namespace BareAngle

variable {A B C D : SL2} {M N : ZMat}

/-- The isometry takes the coordinate basis to the columns of the matrix. -/
lemma orthogonal (h : RightAngle A B) (t : Turns A B (M.map Int.cast)) :
    Mᵀ * M = 1 := by
  obtain ⟨L, hL⟩ := Periodic.Point.turn h
  let e (i : Fin 4) : Space := EuclideanSpace.single i 1
  have col (i j) : L (e i) j = (M j i : ℝ) := by
    rw [← (hL _ _).mp (t (e i))]
    change (M.map (Int.cast : ℤ → ℝ) *ᵥ Pi.single i 1) j = _
    rw [mulVec_single_one]
    rfl
  ext i j
  have eq := L.inner_map_map (e i) (e j)
  rw [EuclideanSpace.inner_single_left] at eq
  simp only [PiLp.inner_apply, Real.inner_apply, col, e, PiLp.single_apply,
    map_one, one_mul] at eq
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  exact_mod_cast eq

/-- A nonzero integer in a unit column uses the entire sum of squares. -/
lemma column (h : Mᵀ * M = 1) (i : Fin 4) :
    ∃ j, (M j i = 1 ∨ M j i = -1) ∧ ∀ l, l ≠ j → M l i = 0 := by
  have sum : ∑ k, M k i ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using congrArg (fun X : ZMat => X i i) h
  obtain ⟨j, hj⟩ : ∃ j, M j i ≠ 0 := by
    by_contra! z
    simp [z] at sum
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at sum
  have rest : 0 ≤ ∑ k ∈ Finset.univ.erase j, M k i ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have pos := sq_pos_of_ne_zero hj
  have zero : ∑ k ∈ Finset.univ.erase j, M k i ^ 2 = 0 := by omega
  refine ⟨j, sq_eq_one_iff.mp (by omega), fun l hl => ?_⟩
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (M k i))).mp
    zero l (by simp [hl])
  exact sq_eq_zero_iff.mp z

lemma signed (h : Mᵀ * M = 1) :
    ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ), (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ l i, M l i = if l = σ i then s i else 0 := by
  choose f hs hz using column h
  have inj : Function.Injective f := by
    intro i j hij
    by_contra ne
    have z : (Mᵀ * M) i j = 0 := by simp [h, ne]
    rw [Matrix.mul_apply, Finset.sum_eq_single (f i)] at z
    · simp only [transpose_apply] at z
      have hj := hs j
      rw [← hij] at hj
      rcases hs i with a|a <;> rcases hj with b|b <;> simp [a, b] at z
    · intro k _ hk
      simp [hz i k hk]
    · simp
  refine ⟨Equiv.ofBijective f (⟨inj, Finite.surjective_of_injective inj⟩),
    fun i => M (f i) i, hs, fun l i => ?_⟩
  change M l i = if l = f i then M (f i) i else 0
  split
  · subst l; rfl
  · exact hz i l ‹_›

end BareAngle

theorem angleEntries : AngleEntries := by
  intro A B M h t
  have e := BareAngle.orthogonal h t
  exact ⟨mul_eq_one_comm.mp e, e, BareAngle.signed e⟩

namespace BareAngle

variable {A B C D : SL2} {M N : ZMat}

lemma cast_mul (M N : ZMat) :
    (M * N).map (Int.cast : ℤ → ℝ) = M.map Int.cast * N.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

lemma product (h : Turns A B (M.map Int.cast)) (k : Turns C D (N.map Int.cast)) :
    Turns (A * C) (B * D) ((M * N).map Int.cast) := by
  intro x
  rw [cast_mul, ← mulVec_mulVec]
  rw [h (WithLp.toLp 2 (N.map Int.cast *ᵥ x.ofLp)), k]
  change _ = A.val * C.val * quaternion x * (B.val * D.val)ᵀ
  rw [transpose_mul]
  simp only [mul_assoc]

lemma right (ha : A.val ∈ unitaryGroup (Fin 2) ℂ) (hb : B.val ∈ unitaryGroup (Fin 2) ℂ)
    (h : Turns A B (M.map Int.cast)) (e : Mᵀ * M = 1) : RightAngle A B := by
  refine ⟨ha, hb, _, h, fun i j => ?_⟩
  obtain ⟨σ, s, hs, hm⟩ := signed e
  rw [Matrix.map_apply, hm]
  rcases hs j with hj|hj <;> by_cases hij : i = σ j <;> simp [hij, hj]

lemma mul (h : RightAngle A B) (k : RightAngle C D) : RightAngle (A * C) (B * D) := by
  obtain ⟨M, hm, _⟩ := angleMatrix A B h
  obtain ⟨N, hn, _⟩ := angleMatrix C D k
  refine right ((unitaryGroup _ _).mul_mem h.1 k.1)
    ((unitaryGroup _ _).mul_mem h.2.1 k.2.1) (product hm hn) ?_
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, orthogonal h hm,
    Matrix.one_mul, orthogonal k hn]

abbrev CMat := Matrix (Fin 2) (Fin 2) ℂ

lemma undo (A B : SL2) (X : CMat) :
    (A⁻¹).val * (A.val * X * B.valᵀ) * (B⁻¹).valᵀ = X := by
  have l : (A⁻¹).val * A.val = 1 := congrArg Subtype.val (inv_mul_cancel A)
  have r : (B⁻¹).val * B.val = 1 := congrArg Subtype.val (inv_mul_cancel B)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.one_mul, Matrix.mul_assoc,
    ← transpose_mul, r, transpose_one, Matrix.mul_one]

lemma inv_unit (h : A.val ∈ unitaryGroup (Fin 2) ℂ) :
    (A⁻¹).val ∈ unitaryGroup (Fin 2) ℂ := by
  have e : (A⁻¹).val = star A.val := by
    have a : (A⁻¹).val * A.val = 1 := congrArg Subtype.val (inv_mul_cancel A)
    rw [← one_mul (star _), ← a, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp h, Matrix.mul_one]
  rw [e, Matrix.mem_unitaryGroup_iff, star_star]
  exact Matrix.mem_unitaryGroup_iff'.mp h

lemma inv (h : RightAngle A B) : RightAngle A⁻¹ B⁻¹ := by
  obtain ⟨M, hm, _⟩ := angleMatrix A B h
  have e := (angleEntries A B M h hm).1
  refine right (M := Mᵀ) (inv_unit h.1) (inv_unit h.2.1) ?_ (by rw [transpose_transpose, e])
  intro x
  have t := hm (WithLp.toLp 2 (Mᵀ.map Int.cast *ᵥ x.ofLp))
  rw [WithLp.ofLp_toLp, mulVec_mulVec, ← cast_mul, e, Matrix.map_one _ (by simp) (by simp),
    one_mulVec, WithLp.toLp_ofLp] at t
  rw [t, undo]

lemma flip_quat (x : Space) :
    quaternion (WithLp.toLp 2 (flipMatrix.map Int.cast *ᵥ x.ofLp)) = -star (quaternion x) := by
  have f : WithLp.toLp 2 (flipMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x.ofLp) = flip x := by
    ext i
    by_cases hi : i = 3 <;>
      simp [flipMatrix, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, flip, apply_ite, hi]
    ring
  rw [f, Rotation.Integration.quat, Rotation.Integration.quat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, flip] <;> ring

lemma reflect (hb : IsConj B C) (ha : IsConj A D) (h : Turns A B (M.map Int.cast)) :
    Turns C D ((flipMatrix * M * flipMatrix).map Int.cast) := by
  intro x
  rw [cast_mul, cast_mul, ← mulVec_mulVec, ← mulVec_mulVec,
    flip_quat (WithLp.toLp 2 (M.map Int.cast *ᵥ flipMatrix.map Int.cast *ᵥ x.ofLp)),
    h (WithLp.toLp 2 (flipMatrix.map Int.cast *ᵥ x.ofLp)), flip_quat,
    star_mul, star_mul, star_neg, star_star]
  unfold IsConj at ha hb
  rw [hb, ha]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  rfl

/-- Commuting with two independent imaginary quaternions forces a scalar matrix.
The determinant fixes the scalar up to sign. -/
lemma central (h : ∀ x : Space, A.val * quaternion x = quaternion x * A.val) :
    A = 1 ∨ A = -1 := by
  have h₁ := h (WithLp.toLp 2 ![0,1,0,0])
  have h₂ := h (WithLp.toLp 2 ![0,0,1,0])
  have d := congrArg (fun m : CMat => m 0 1) h₁
  have p := congrArg (fun m : CMat => m 0 1) h₂
  have q := congrArg (fun m : CMat => m 1 0) h₂
  simp [Rotation.Integration.quat, Matrix.mul_apply, Fin.sum_univ_two] at d p q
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
    change A.val = (1 : CMat)
    ext i j; fin_cases i <;> fin_cases j <;> simp [b, c, ← d, r]
  · right
    apply Subtype.ext
    change A.val = (-1 : CMat)
    ext i j; fin_cases i <;> fin_cases j <;> simp [b, c, ← d, r]

lemma kernel (h : Turns A B 1) : (A = 1 ∧ B = 1) ∨ (A = -1 ∧ B = -1) := by
  have fixes (x : Space) : A.val * quaternion x * B.valᵀ = quaternion x := by
    simpa using (h x).symm
  let x : Space := WithLp.toLp 2 ![0,0,0,1]
  have hx : quaternion x = 1 := by
    rw [Rotation.Integration.quat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [x]
  have ab := fixes x
  rw [hx, Matrix.mul_one] at ab
  have ba := mul_eq_one_comm.mp ab
  have comm (y : Space) : A.val * quaternion y = quaternion y * A.val := by
    simpa only [Matrix.mul_assoc, ba, Matrix.mul_one] using
      congrArg (fun m : CMat => m * A.val) (fixes y)
  rcases central comm with rfl|rfl
  · left
    refine ⟨rfl, Subtype.ext (transpose_injective ?_)⟩
    change (1 : CMat) * B.valᵀ = 1 at ab
    change B.valᵀ = (1 : CMat)ᵀ
    simpa using ab
  · right
    refine ⟨rfl, Subtype.ext (transpose_injective ?_)⟩
    change (-1 : CMat) * B.valᵀ = 1 at ab
    change B.valᵀ = (-1 : CMat)ᵀ
    rw [neg_one_mul, neg_eq_iff_eq_neg] at ab
    simpa using ab

lemma fiber (R : RMat) : {g : SL2 × SL2 | Turns g.1 g.2 R}.Finite := by
  by_cases ex : ∃ A B, Turns A B R
  · obtain ⟨A, B, h⟩ := ex
    refine ((Set.finite_singleton (A * (-1), B * (-1))).insert (A,B)).subset ?_
    rintro ⟨C,D⟩ (k : Turns C D R)
    have u : Turns (A⁻¹ * C) (B⁻¹ * D) 1 := by
      intro x
      have eq := (h x).symm.trans (k x)
      rw [one_mulVec, WithLp.toLp_ofLp]
      change _ = (A⁻¹).val * C.val * quaternion x * ((B⁻¹).val * D.val)ᵀ
      rw [transpose_mul, Matrix.mul_assoc (A⁻¹).val, Matrix.mul_assoc,
        ← Matrix.mul_assoc (C.val * quaternion x), ← eq, ← Matrix.mul_assoc, undo]
    rcases kernel u with ⟨l,r⟩|⟨l,r⟩
    · left
      exact Prod.ext (inv_mul_eq_one.mp l).symm (inv_mul_eq_one.mp r).symm
    · right
      exact Set.mem_singleton_iff.mpr (Prod.ext (inv_mul_eq_iff_eq_mul.mp l)
        (inv_mul_eq_iff_eq_mul.mp r))
  · exact Set.finite_empty.subset fun g hg => False.elim (ex ⟨g.1, g.2, hg⟩)

lemma finite : {g : SL2 × SL2 | RightAngle g.1 g.2}.Finite := by
  let entries : Finset ℝ := {0, 1, -1}
  let mat (m : Fin 4 → Fin 4 → ↥entries) : RMat := Matrix.of fun i j => (m i j).val
  refine (Set.finite_iUnion (fun m => fiber (mat m))).subset ?_
  rintro g ⟨_, _, R, t, e⟩
  have mem (i j) : R i j ∈ entries := by simpa [entries] using e i j
  exact Set.mem_iUnion.mpr ⟨fun i j => ⟨R i j, mem i j⟩, t⟩

end BareAngle

theorem angleGroup : AngleGroup :=
  ⟨fun _ _ _ _ => BareAngle.mul, fun _ _ => BareAngle.inv,
   fun _ _ _ _ _ _ => BareAngle.product, fun _ _ _ _ _ => BareAngle.reflect,
   BareAngle.finite⟩

end
end TargetReconstruction
