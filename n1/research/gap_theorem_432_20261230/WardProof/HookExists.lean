import WardDag.Dictionary
import WardDag.HookExists
import WardDag.RotationAct
import WardLib.LabRot
import WardLib.SpinBlocks

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT.WardProof.HookExists

open Ward WardLib LabRot Reducible XuGap

variable {T : Theory}

def g0 (t : ℝ) : SL2 := ⟨!![(Real.exp (t / 2) : ℂ), 0; 0, (Real.exp (-t / 2) : ℂ)], by
  rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, sub_zero]
  rw [← ofReal_mul, ← Real.exp_add]; norm_num [show t / 2 + -t / 2 = 0 by ring]⟩

theorem turn_matrices {M : Model T} (Fr : Frame M) (A A' : SL2) (h : A'.1 = A.1.map conj) (u) :
    Fr.B.matrix A u = A'.1 *ᵥ u ∧ XuGap.dottedMap (Fr.B.matrix A) u = A.1 *ᵥ u := by
  refine ⟨by rw [Fr.matrix, h], ?_⟩
  change conj (Fr.B.matrix A (conj u)) = _
  rw [Fr.matrix]
  ext i
  simp only [Pi.conj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    map_add, map_mul, starRingEnd_self_apply]

def conjS (A : SL2) : SL2 := ⟨A.1.map conj, by
  have := congrArg conj A.2
  rw [Matrix.det_fin_two] at this ⊢; simpa using this⟩

/-- Upstream's undotted torus on a pure power. -/
theorem power_torus {m n : ℕ} (t : ℝ) (u d : WeylPair) (i) : spinPairPower m n ((g0 t).1 *ᵥ u) d i =
    Complex.exp (spinLevel m i.1 * t) * spinPairPower m n u d i := by
  have hi : i.1.val ≤ m := by omega
  have e : Complex.exp (spinLevel m i.1 * t) = Complex.exp (t / 2) ^ (m - i.1.val) * Complex.exp (-t / 2) ^ i.1.val := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    rw [spinLevel, Nat.cast_sub hi]; ring
  rw [e]
  simp [spinPairPower, spinPower, g0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_pow]
  ring

theorem power_deriv {m n : ℕ} (u d : WeylPair) (f : BiSpin m n →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t : ℝ => f (spinPairPower m n ((g0 t).1 *ᵥ u) d)) (f (slotCartan m n (spinPairPower m n u d))) 0 := by
  have e (x : BiSpin m n) : f x = ∑ i, x i * f (Pi.basisFun ℂ _ i) := by
    conv_lhs => rw [← (Pi.basisFun ℂ _).sum_repr x, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  rw [show (fun t : ℝ => f (spinPairPower m n ((g0 t).1 *ᵥ u) d)) = fun t : ℝ =>
    ∑ i, spinPairPower m n ((g0 t).1 *ᵥ u) d i * f (Pi.basisFun ℂ _ i) from funext fun t => e _,
    e (slotCartan m n (spinPairPower m n u d))]
  have := HasDerivAt.fun_sum (u := Finset.univ) (A := fun i (t : ℝ) => spinPairPower m n ((g0 t).1 *ᵥ u) d i * f (Pi.basisFun ℂ _ i))
    (A' := fun i => slotCartan m n (spinPairPower m n u d) i * f (Pi.basisFun ℂ _ i)) (x := (0:ℝ)) fun i _ => by
    refine HasDerivAt.mul_const ?_ _
    simp only [power_torus]
    have k : HasDerivAt (fun t : ℝ => Complex.exp (spinLevel m i.1 * t)) (spinLevel m i.1) 0 := by
      have a := ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).const_mul (spinLevel m i.1)).cexp
      simpa using a
    exact k.mul_const _
  exact this

theorem power_neg (m : ℕ) (u : WeylPair) (i : Fin (m + 1)) :
    spinPower m ((-1 : SL2).1 *ᵥ u) i = (-1) ^ m * spinPower m u i := by
  have hi : i.val ≤ m := by omega
  have e : ((-1 : SL2).1 *ᵥ u) = fun j => -u j := by
    ext j; simp [Matrix.neg_mulVec]
  have s : (-1 : ℂ) ^ m = (-1) ^ (m - i.val) * (-1) ^ i.val := by rw [← pow_add, Nat.sub_add_cancel hi]
  rw [e, spinPower, spinPower, neg_pow (u 0), neg_pow (u 1), s]
  ring

section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : SL2 × SL2 →* Module.End ℂ V} {m n : ℕ} {J : BiSpin m n →ₗ[ℂ] V}

theorem _root_.GoT.WardLib.Reducible.Equi.parity (E : Equi ρ m n J) {o : Bool} (ho : o = decide (Odd (m + n))) (x) :
    ρ (-1, -1) (J x) = if o then -J x else J x := by
  have c : (-1 : ℂ) ^ m * (-1) ^ n = if o then -1 else 1 := by
    rw [← pow_add, ho]
    by_cases q : Odd (m + n)
    · simp [q, q.neg_one_pow]
    · simp [q, (Nat.not_odd_iff_even.mp q).neg_one_pow]
  have : (ρ (-1, -1)).comp J = ((-1 : ℂ) ^ m * (-1) ^ n) • J := by
    apply spinPair_ext
    intro u d
    rw [LinearMap.comp_apply, E, LinearMap.smul_apply, ← map_smul]
    congr 1
    funext i
    change spinPower _ _ i.1 * spinPower _ _ i.2 = _ * (spinPower _ _ i.1 * spinPower _ _ i.2)
    rw [power_neg, power_neg]; ring
  have := LinearMap.congr_fun this x
  rw [LinearMap.comp_apply, LinearMap.smul_apply, c] at this
  rw [this]; cases o <;> simp

theorem _root_.GoT.WardLib.Reducible.Equi.torus (E : Equi ρ m n J) {w : Module.End ℂ V}
    (hw : ∀ v (ℓ : V →ₗ[ℂ] ℂ), HasDerivAt (fun t => ℓ (ρ (1, g0 t) v)) (ℓ (w v)) 0) (x) :
    w (J x) = J (slotCartan m n x) := by
  refine LinearMap.congr_fun (f := w.comp J) (g := J.comp (slotCartan m n)) ?_ x
  apply spinPair_ext
  intro u d
  refine ext_dual fun ℓ => ?_
  have b := hw (J (spinPairPower _ _ u d)) ℓ
  have one : (1 : SL2).1 *ᵥ d = d := by simp
  simp only [E _ _ _ _, one] at b
  exact b.unique (power_deriv u d (ℓ ∘ₗ J))

end

end HookExists

open HookExists Ward WardLib LabRot Reducible XuGap in
theorem HookExists (RC : Stmt.RotationCovariance) (SF : Stmt.StaticField) (VV : Stmt.VacuumValue)
    (RA : Ward.RotationAct) (Dc : Ward.Dictionary) (UD : Ward.UnitaryDense) : Ward.HookExists := fun T h M Fr => by
  obtain ⟨act, hact, -, hstat, -, -, hcoh⟩ := RA T h
  obtain ⟨k, -, k0, -, hbar, -⟩ := Dc T h M
  have q1 (V z) : M.F.rightHook.q (spinUnit 1) (lab T V z) = lab T (k • T.δ 0 V) 0 := by
    rw [← (hbar V z).1]
    exact LinearMap.congr_fun (spinColumn_unit M.F.bar 1) _
  let W : PointRotation (M.F.rightHook.q (spinUnit 1)) :=
    { act := Submodule.mapQ _ _ (act.prodMap (0 : ℂ →ₗ[ℂ] ℂ)) fun x hx => by
        rw [Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero]
        rw [← Submodule.Quotient.mk_eq_zero] at hx
        change lab T (act x.1) 0 = 0
        rw [hstat _ (static_of h hx)]; rfl
      ward := lab_ind fun V z e => by
        rw [q1] at e
        have s : T.Static (T.δ 0 V) := fun μ => by
          have := static_of h e μ
          rw [map_smul] at this
          exact (smul_eq_zero.mp this).resolve_left k0
        obtain ⟨x, hx⟩ := hcoh V s
        refine ⟨lab T (k⁻¹ • x) 0, ?_⟩
        rw [q1, map_smul, smul_smul, mul_inv_cancel₀ k0, one_smul, hx]; rfl }
  have Wl (V z) : W.act (lab T V z) = lab T (act V) 0 := rfl
  let Hk : Hook M := ⟨W, fun g hg V z ℓ => by
    rw [Wl]
    have a := (hact g hg V (ℓ ∘ₗ inl T)).add_const (ℓ (z • lab T 0 1))
    refine a.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact (congrArg ℓ (lab_split (T.rot (1, g t) V) z)).trans (map_add ℓ _ _)⟩
  obtain ⟨B₀, eq, odd⟩ := exists_basis UD (rl_pol h RC SF VV) (rl_loc h RC SF VV)
  refine ⟨Hk, B₀, ⟨fun c x => ?_, fun g c u d => ?_⟩, B₀.ext fun c x => ?_⟩
  · have e : Fr.P.sign = rl h RC SF VV (-1, -1) := LinearMap.ext <| lab_ind fun V z => Fr.sign V z
    rw [e]
    exact (eq c).parity (odd c) x
  · have e : Fr.R.act g = rl h RC SF VV (g, conjS g) := LinearMap.ext <| lab_ind fun V z => Fr.act g _ V z rfl
    rw [e, eq c, (turn_matrices Fr g (conjS g) rfl u).1, (turn_matrices Fr g (conjS g) rfl d).2]
  · rw [B₀.axis_read]
    have a : ∀ v (ℓ : Lab T →ₗ[ℂ] ℂ), HasDerivAt (fun t => ℓ (rl h RC SF VV (1, g0 t) v)) (ℓ (W.act v)) 0 :=
      lab_ind fun V z ℓ => Hk.act g0 (fun _ => rfl) V z ℓ
    exact (eq c).torus a x

end GoT.WardProof
