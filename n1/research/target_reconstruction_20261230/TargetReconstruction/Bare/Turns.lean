import TargetReconstruction.Bare.Nodes

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

namespace BareTurns

variable {i j : Fin 4} {N : ℕ+} {A B : SL2}

private lemma spin_unitary (ne : i ≠ j) :
    quarterSpin i j * (quarterSpin i j)ᴴ = 1 := by
  have herm (k : Fin 4) : (gamma k)ᴴ = gamma k := by
    ext a b
    fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [gamma]
  have anti : gamma j * gamma i = -(gamma i * gamma j) := YM.CF.gammaSwap j i ne.symm
  have sqGamma (k : Fin 4) : gamma k * gamma k = 1 := YM.CF.gammaOne k
  have prod : gamma i * gamma j * (gamma j * gamma i) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (gamma i), sqGamma, Matrix.mul_one, sqGamma]
  have s : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ * 2 = 1 := by
    rw [← pow_two, inv_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold quarterSpin
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_mul, herm, herm,
    star_inv₀, Complex.star_def, conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, prod, anti]
  rw [show 1 + -(gamma i * gamma j) + (gamma i * gamma j + 1) = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) by
    rw [two_smul]; abel, smul_smul, s, one_smul]

private lemma angle (ne : i ≠ j) (q : QuarterLift i j A B) : RightAngle A B := by
  have h := spin_unitary ne
  unfold QuarterLift at q
  rw [← q, conjTranspose_reindex, fromBlocks_conjTranspose] at h
  let e := reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := 2) (n := 2))
  rw [← coe_reindexAlgEquiv ℂ, ← map_mul, ← map_one e,
    e.injective.eq_iff, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h
  simp only [conjTranspose_zero, zero_mul, mul_zero, add_zero, zero_add, true_and] at h
  refine ⟨mem_unitaryGroup_iff.mpr ?_, mem_unitaryGroup_iff'.mpr ?_, ?_⟩
  · have inv : A.val * (A⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel A)
    have he : A.val = (A⁻¹).valᴴ := by rw [← Matrix.mul_one A.val, ← h.1, ← Matrix.mul_assoc, inv, Matrix.one_mul]
    change A.val * A.valᴴ = 1
    rw [congrArg Matrix.conjTranspose he, conjTranspose_conjTranspose, inv]
  · apply transpose_injective
    change (B.valᴴ * B.val)ᵀ = _
    rw [transpose_mul, transpose_one]
    exact h.2
  · let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k =>
      if k = j then Pi.single i 1 else if k = i then -Pi.single j 1 else Pi.single k 1
    have hr (k) : M.row k = if k = j then Pi.single i 1 else if k = i then -Pi.single j 1 else Pi.single k 1 := rfl
    refine ⟨M, fun x => ?_, fun k l => ?_⟩
    · rw [← quarterPoints i j ne A B q]
      congr 1
      ext k
      simp only [quarterPoint, PiLp.toLp_apply, mulVec_apply, hr]
      split_ifs <;> simp
    · change M.row k l = 0 ∨ M.row k l = 1 ∨ M.row k l = -1
      rw [hr]
      split_ifs <;> simp only [Pi.neg_apply, Pi.single_apply] <;> split <;> simp

-- Reindex both the sites and the period vectors as in Turn/Sites.
private def turnEquiv {α : Type} [AddCommGroup α] (ne : i ≠ j) : Equiv.Perm (Fin 4 → α) where
  toFun x k := if k = j then x i else if k = i then -x j else x k
  invFun x k := if k = i then x j else if k = j then -x i else x k
  left_inv x := by
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [ne.symm]
  right_inv x := by
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [ne.symm]

private lemma turnEven (ne : i ≠ j) (m : Fin 4 → ℤ) :
    Even (∑ k, turnEquiv ne m k) ↔ Even (∑ k, m k) := by
  have h (k) : turnEquiv ne m k = m (Equiv.swap i j k) - (if k = i then 2 * m j else 0) := by
    by_cases hi : k = i
    · subst k
      simp [turnEquiv, ne, two_mul]
    by_cases hj : k = j
    · subst k
      simp [turnEquiv, hi]
    simp [turnEquiv, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp (Equiv.swap i j) m]
  simp [Int.even_sub]

private lemma wrapTurn (ne : i ≠ j) (d : ℝ) (b : Bool) (y : Space) (f f' : Test)
    (h : ∀ z, f' (quarterPoint i j z) = f z) :
    wrapped d b f' (quarterPoint i j y) = wrapped d b f y := by
  unfold wrapped
  rw [← (turnEquiv (α := ℤ) ne).tsum_eq]
  apply tsum_congr
  intro m
  have he : quarterPoint i j y + d • (WithLp.toLp 2 fun k => (turnEquiv (α := ℤ) ne m k : ℝ) : Space) =
      quarterPoint i j (y + d • (WithLp.toLp 2 fun k => (m k : ℝ) : Space)) := by
    ext k
    by_cases hj : k = j <;> by_cases hi : k = i <;> simp [quarterPoint, turnEquiv, hj, hi, ne, add_comm]
  simp only [he, h, turnEven ne]

private lemma wrapPeriod (d : ℝ) (b : Bool) (y : Space) (i : Fin 4) (f : Test) :
    wrapped d b f (y + d • EuclideanSpace.single i 1) = wrapped d (!b) f y := by
  let e := Equiv.addRight (Pi.single i (1 : ℤ) : Fin 4 → ℤ)
  symm
  unfold wrapped
  rw [← e.tsum_eq]
  apply tsum_congr
  intro m
  have he : (WithLp.toLp 2 fun k => (e m k : ℝ) : Space) =
      EuclideanSpace.single i 1 + (WithLp.toLp 2 fun k => (m k : ℝ) : Space) := by
    ext k
    by_cases hk : k = i <;> simp [e, hk, add_comm]
  have hs : ∑ k, e m k = (∑ k, m k) + 1 := by
    simp [e, Finset.sum_add_distrib, Pi.single_apply]
  rw [he, hs, smul_add, ← add_assoc]
  cases b <;> simp

private lemma turnVal {n : ℕ} [NeZero n] (u : ZMod n) :
    (-u).valMinAbs = -u.valMinAbs + (if Even n ∧ u = ((n / 2 : ℕ) : ZMod n) then (n : ℤ) else 0) := by
  have hn := NeZero.pos n
  have hr := u.valMinAbs_mem_Ioc
  rw [Set.mem_Ioc] at hr
  have he : u = ((n / 2 : ℕ) : ZMod n) ↔ u.valMinAbs = ((n / 2 : ℕ) : ℤ) := by
    rw [ZMod.valMinAbs_spec, Int.cast_natCast, Set.mem_Ioc]
    exact (and_iff_left (by omega)).symm
  rw [ZMod.valMinAbs_spec, Set.mem_Ioc]
  simp only [he, Nat.even_iff]
  split_ifs <;> refine ⟨by simp, by omega⟩

open Classical in
private lemma turnPosition (ne : i ≠ j) (d : ℝ) (x : Lattice N) :
    position (d / N) (quarterSite i j x) = quarterPoint i j (position (d / N) x) +
      (if AtQuarterSeam j x then d • EuclideanSpace.single i 1 else 0) := by
  ext k
  by_cases hi : k = i
  · subst k
    have hn : (N : ℝ) ≠ 0 := by positivity
    simp only [position, quarterSite, quarterPoint, PiLp.toLp_apply, PiLp.add_apply, if_neg ne, if_true,
      turnVal, AtQuarterSeam, AtSeam]
    split_ifs <;> simp
    field_simp
  · by_cases hj : k = j <;> split <;> simp [position, quarterSite, quarterPoint, hi, hj, ne.symm]

open Classical in
private lemma wrapSite (ne : i ≠ j) (d : ℝ) (b : Bool) (x : Lattice N) (f f' : Test)
    (h : ∀ z, f' (quarterPoint i j z) = f z) :
    wrapped d b f' (position (d / N) (quarterSite i j x)) =
      wrapped d (if AtQuarterSeam j x then !b else b) f (position (d / N) x) := by
  rw [turnPosition ne]
  split
  · rw [wrapPeriod, wrapTurn ne d _ _ f f' h]
  · rw [add_zero, wrapTurn ne d _ _ f f' h]


private lemma parity_map (L : (Component N → ℂ) →ₗ[ℂ] (Component N → ℂ)) (x : Grassmann N) :
    ExteriorAlgebra.map L (gluinoParity x) = gluinoParity (ExteriorAlgebra.map L x) := by
  unfold gluinoParity
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map]
  simp

private lemma parity_sq (x : Grassmann N) : gluinoParity (gluinoParity x) = x := by
  unfold gluinoParity
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  simp [ExteriorAlgebra.map_id]

private def factor (d : ℝ) (m : Bare →ₗ[ℂ] Bare) (U : GaugeField (N*2)) (e : Bare × Test) :=
  ∑ x : Lattice N, ((d / N : ℝ) : ℂ)^4 •
    (wrapped d true e.2 (position (d / N) x) • bareField x U (m e.1) +
      wrapped d false e.2 (position (d / N) x) • gluinoParity (bareField x U (m e.1)))

private def rel (A B : SL2) (e e' : Bare × Test) :=
  BareTurned A B e.1 e'.1 ∧
    ∀ x x' : Space, quaternion x' = A.val * quaternion x * B.valᵀ → e'.2 x' = e.2 x

private lemma factor_turn (q : BareQuarter) (ne : i ≠ j) (h : QuarterLift i j A B)
    (d : ℝ) (m : Bare →ₗ[ℂ] Bare) (hm : CommutesAt A B m)
    (U : GaugeField (N*2)) {e e' : Bare × Test} (he : rel A B e e') :
    factor d m U e' = quarterGluino i j (factor d m (quarterLinks i j U) e) := by
  classical
  have hf (x) := he.2 x _ (quarterPoints i j ne A B h x)
  have hs (x : Lattice N) : turnEquiv ne x = quarterSite i j x := rfl
  have hp (x : Grassmann N) : quarterGluino i j (gluinoParity x) =
      gluinoParity (quarterGluino i j x) := parity_map _ _
  rw [factor, factor, map_sum, ← Equiv.sum_comp (turnEquiv (α := ZMod N.val) ne)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hs, wrapSite ne d _ x e.2 e'.2 hf, map_smul, map_add, hp,
    q N i j ne A B h _ _ (hm _ _ he.1)]
  by_cases hx : AtQuarterSeam j x
  · simp only [if_pos hx, Bool.not_true, Bool.not_false, parity_sq]
    rw [add_comm]
  · simp only [if_neg hx]

private lemma single_turn (q : BareQuarter) (ne : i ≠ j) (h : QuarterLift i j A B)
    (d β : ℝ) (c : SU2 → ℝ) (hc : IsCutoff c) (N : ℕ+)
    (m : Bare →ₗ[ℂ] Bare) (hm : CommutesAt A B m) {w w' : Word Bare}
    (hw : List.Forall₂ (rel A B) w w') : bareValue d β c N m w' = bareValue d β c N m w := by
  change expectation β c (fun U : GaugeField (N*2) => (w'.map (factor (N := N) d m U)).prod) =
    expectation β c (fun U : GaugeField (N*2) => (w.map (factor (N := N) d m U)).prod)
  rw [← turnExpectation N β c hc i j ne (fun U => (w.map (factor (N := N) d m U)).prod)]
  congr 1
  funext U
  induction hw with
  | nil => exact (map_one _).symm
  | cons he _ ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul,
      factor_turn q ne h d m hm U he, ih]

end BareTurns

open BareTurns in
theorem bareTurns_of (a1 : AngleMatrix) (a3 : AngleGroup) (t : BareTurnMap) (r : BareReading)
    (q : BareQuarter) : BareTurns := by
  intro d β c N m _ hc hm
  obtain ⟨T, spec, one, mul⟩ := t
  have allAngles := quarterGenerate (fun A B => RightAngle A B ∧ ∀ w w' : Word Bare,
      List.Forall₂ (rel A B) w w' → bareValue d β c N m w' = bareValue d β c N m w)
  suffices h : ∀ A B : SL2, RightAngle A B → ∀ w w' : Word Bare,
      List.Forall₂ (rel A B) w w' → bareValue d β c N m w' = bareValue d β c N m w from
    fun A B hab w w' _ => h A B hab w w'
  refine fun A B h => (allAngles ?_ ?_ A B h).2
  · have u : (1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
    have h1 : RightAngle 1 1 :=
      ⟨u, u, 1, fun y => by simp, fun i j => by by_cases he : i = j <;> simp [Matrix.one_apply, he]⟩
    refine ⟨h1, ?_⟩
    intro w w' hw
    suffices e : w' = w by rw [e]
    induction hw with
    | nil => rfl
    | @cons a b _ _ hab _ ih =>
      rw [ih]
      congr 1
      refine Prod.ext ?_ ?_
      · rw [(spec _ _ h1 _ _).mp hab.1, one]; rfl
      · ext x; exact hab.2 x x (by simp)
  · rintro i j ne A B C D lift ⟨hab, ih⟩
    have hcd := angle ne lift
    have hprod := a3.1 _ _ _ _ hcd hab
    refine ⟨hprod, ?_⟩
    intro w w'' hw
    let w' : Word Bare := w''.map fun e =>
      (T C⁻¹ D⁻¹ e.1, SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (quarterMap i j ne) e.2)
    have h1 : List.Forall₂ (rel A B) w w' := by
      rw [List.forall₂_map_right_iff]
      refine hw.imp ?_
      intro a b he
      refine ⟨(spec _ _ hab _ _).mpr ?_, ?_⟩
      · dsimp only
        rw [(spec _ _ hprod _ _).mp he.1, ← LinearMap.comp_apply, ← mul _ _ _ _ (a3.2.1 _ _ hcd) hprod,
          inv_mul_cancel_left, inv_mul_cancel_left]
      · intro x x' hx
        change b.2 (quarterPoint i j x') = a.2 x
        apply he.2
        rw [quarterPoints i j ne C D lift, hx]
        change C.val * (A.val * quaternion x * B.valᵀ) * D.valᵀ =
          (C.val * A.val) * quaternion x * (D.val * B.val)ᵀ
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
    have h2 : List.Forall₂ (rel C D) w' w'' := by
      rw [List.forall₂_map_left_iff, List.forall₂_same]
      intro b _
      refine ⟨(spec _ _ hcd _ _).mpr ?_, ?_⟩
      · dsimp only
        rw [← LinearMap.comp_apply, ← mul _ _ _ _ hcd (a3.2.1 _ _ hcd), mul_inv_cancel, mul_inv_cancel, one]
        rfl
      · intro x x' hx
        change b.2 x' = b.2 (quarterPoint i j x)
        rw [← quarterPoints i j ne C D lift] at hx
        rw [Periodic.Point.quat_inj hx]
    exact (single_turn q ne lift d β c hc N m (hm _ _ hcd) h2).trans (ih _ _ h1)

end
end TargetReconstruction
