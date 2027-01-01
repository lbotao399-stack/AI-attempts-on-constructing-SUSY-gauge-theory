import GoT.Defs
import GoT.Lib.Band
import GoT.Lib.Energy
import GoT.Lib.Move
import GoT.Lib.Point
import GoT.Lib.Smear
import GoT.Lib.Terms
import GoT.Proof.EnergyDense
import GoT.Proof.LowEnergy
import GoT.Proof.SymbolBound
import GoT.Stmt.EnergyDense
import GoT.Stmt.LowEnergy
import GoT.Stmt.SymbolBound

/-! # Energy norms control all derivatives of the orbit

On vectors of energy at most `n` the generators are bounded by `n`, because the spectrum lies in the forward cone. The decomposition into unit bands
of energy gives a bound by an energy norm on all smooth vectors (`shell_bound`), and then for all derivatives of the orbit (`orbit_bound`). -/

noncomputable section

open scoped ContDiff InnerProductSpace Topology

open Filter Complex GoT GoT.PoincareRep

namespace LimitForm

theorem den : Stmt.EnergyDense := GoT.Proof.EnergyDense GoT.Proof.SymbolBound

theorem low : Stmt.LowEnergy := GoT.Proof.LowEnergy GoT.Proof.SymbolBound

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : PoincareRep H}

theorem energy_P (k : ℕ) (v : U.smooth) : U.energy k (U.P 0 v) = U.P 0 (U.energy k v) :=
  LinearMap.congr_fun (((Commute.one_left (U.P 0)).add_left (Commute.refl _)).pow_left k).eq v

theorem energy_symm (k : ℕ) (v w : U.smooth) : ⟪(w : H), (U.energy k v : H)⟫_ℂ = ⟪(U.energy k w : H), (v : H)⟫_ℂ := by
  induction k generalizing v w with
  | zero => simp only [Point.energy_zero]
  | succ k ih =>
    rw [Point.energy_succ, Point.energy_succ, Submodule.coe_add, Submodule.coe_add, inner_add_right, inner_add_left, ih, Energy.P_symm, ih,
      energy_P]

variable [CompleteSpace H]

theorem energy_mono (sp : U.SpectrumIn forwardCone) {k m : ℕ} (h : k ≤ m) (v : U.smooth) :
    ‖(U.energy k v : H)‖ ≤ ‖(U.energy m v : H)‖ := by
  induction h with
  | refl => exact le_rfl
  | @step m' _ ih =>
    refine ih.trans ?_
    rw [Point.energy_succ]
    have := Point.gain U (E := 0) (U.energy m' v) (by simpa using (den H U sp).2.1 (U.energy m' v))
    simpa using this

theorem energy_low (sp : U.SpectrumIn forwardCone) (n a : ℕ) (w : U.smooth) (hw : (w : H) ∈ U.low n) :
    (U.energy a w : H) ∈ U.low n ∧ ‖(U.energy a w : H)‖ ≤ ((n : ℝ) + 1) ^ a * ‖(w : H)‖ := by
  induction a with
  | zero => rw [Point.energy_zero]; exact ⟨hw, by simp⟩
  | succ a ih =>
    obtain ⟨m, b⟩ := (low H U sp n n.cast_nonneg).2.2.2 0 _ ih.1
    rw [Point.energy_succ, Submodule.coe_add]
    refine ⟨Submodule.add_mem _ ih.1 m, (norm_add_le _ _).trans ?_⟩
    calc _ ≤ ((n : ℝ) + 1) * ‖(U.energy a w : H)‖ := by linarith
      _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ a * ‖(w : H)‖) := by gcongr; exact ih.2
      _ = _ := by ring

/-- An operator with a formal adjoint that grows like a power of the energy is bounded by an energy norm. -/
theorem shell_bound (sp : U.SpectrumIn forwardCone) (X X' : Module.End ℂ U.smooth)
    (adj : ∀ v w : U.smooth, ⟪(w : H), (X v : H)⟫_ℂ = ⟪(X' w : H), (v : H)⟫_ℂ) (m : ℕ)
    (hX : ∀ (n : ℕ) (w : U.smooth), (w : H) ∈ U.low n → ‖(X w : H)‖ ≤ ((n : ℝ) + 1) ^ m * ‖(w : H)‖) :
    ∃ K, 0 ≤ K ∧ ∀ v, ‖(X v : H)‖ ≤ K * ‖(U.energy (m + 2) v : H)‖ := by
  have sm : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  refine ⟨(∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) * 2 ^ (m + 3), mul_nonneg (tsum_nonneg fun n => by positivity) (by positivity), fun v => ?_⟩
  set B := ‖(U.energy (m + 2) v : H)‖ with hB
  have B0 : 0 ≤ B := norm_nonneg _
  have part (n : ℕ) : ‖(X (Point.d U sp n v) : H)‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 * (2 ^ (m + 3) * B) := by
    have a := hX n _ (Point.d_mem U sp n v)
    have b := Point.decay U sp low den n 0 (m + 2) v
    rw [Point.energy_zero, zero_add, ← hB] at b
    refine a.trans ?_
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    calc _ = ((n : ℝ) + 1) ^ (m + 2) * ‖(Point.d U sp n v : H)‖ := by ring
      _ ≤ _ := b
  have cut (n : ℕ) : ‖(X (Point.q U sp n v) : H)‖ ≤ (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) * 2 ^ (m + 3) * B := by
    rw [← Point.d_sum, map_sum, Submodule.coe_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => part i).trans ?_)
    rw [← Finset.sum_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (sm.sum_le_tsum _ fun i _ => by positivity) (by positivity)
  have weak (w : U.smooth) : ‖⟪(w : H), (X v : H)⟫_ℂ‖ ≤ ‖(w : H)‖ * ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) * 2 ^ (m + 3) * B) := by
    rw [adj]
    have t : Tendsto (fun n => ‖⟪(X' w : H), (Point.q U sp n v : H)⟫_ℂ‖) atTop (𝓝 ‖⟪(X' w : H), (v : H)⟫_ℂ‖) :=
      ((tendsto_const_nhds (x := (X' w : H))).inner (Point.q_tendsto U sp den v)).norm
    refine le_of_tendsto' t fun n => ?_
    rw [← adj]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (cut n) (norm_nonneg _))
  have s := weak (X v)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at s
  rcases (norm_nonneg (X v : H)).eq_or_lt with z | z
  · rw [← z]; exact mul_nonneg (mul_nonneg (tsum_nonneg fun n => by positivity) (by positivity)) B0
  · exact le_of_mul_le_mul_left s z

/-- The coordinate vectors. -/
abbrev ax (μ : Fin 4) : E4 := EuclideanSpace.single μ (1 : ℝ)

theorem gen_bound (sp : U.SpectrumIn forwardCone) (a : ℕ) (μ : Fin 4) :
    ∃ K N, 0 ≤ K ∧ ∀ v : U.smooth, ‖(U.energy a (U.gen (ax μ) v) : H)‖ ≤ K * ‖(U.energy N v : H)‖ := by
  obtain ⟨K, K0, h⟩ := shell_bound sp (U.energy a * U.gen (ax μ)) (-(U.gen (ax μ) * U.energy a))
    (fun v w => by
      rw [Module.End.mul_apply, energy_symm, Energy.gen_inner, LinearMap.neg_apply, Module.End.mul_apply, Submodule.coe_neg, inner_neg_left])
    (a + 1) fun n w hw => by
      obtain ⟨m, b⟩ := (low H U sp n n.cast_nonneg).2.2.2 μ w hw
      have e : (U.gen (ax μ) w : H) = (if μ = 0 then I else -I) • (U.P μ w : H) := by
        change _ = _ • ((if μ = 0 then -I else I) • U.gen (ax μ) w : U.smooth).1
        rw [Submodule.coe_smul, smul_smul]
        split_ifs <;> simp
      have m' : (U.gen (ax μ) w : H) ∈ U.low n := by rw [e]; exact Submodule.smul_mem _ _ m
      have b' : ‖(U.gen (ax μ) w : H)‖ ≤ ((n : ℝ) + 1) * ‖(w : H)‖ := by
        have n1 : ‖(if μ = 0 then I else -I : ℂ)‖ = 1 := by split_ifs <;> simp
        rw [e, norm_smul, n1, one_mul]
        exact b.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      refine (energy_low sp n a _ m').2.trans ?_
      calc _ ≤ ((n : ℝ) + 1) ^ a * (((n : ℝ) + 1) * ‖(w : H)‖) := by gcongr
        _ = _ := by ring
  exact ⟨K, _, K0, h⟩

/-! ## The orbit -/

omit [CompleteSpace H] in
theorem fderiv_orbit (w : U.smooth) (x : E4) : fderiv ℝ (fun y => U.trans y (w : H)) x =
    ∑ μ, (ContinuousLinearMap.smulRightL ℝ E4 H (EuclideanSpace.proj μ)) (U.trans x (U.gen (ax μ) w : H)) := by
  have a : HasFDerivAt (fun y => U.trans y (w : H)) (fderiv ℝ (fun y => U.trans y (w : H)) 0) (x - x) := by
    rw [sub_self]; exact Energy.gen_hasFDerivAt U w
  let L : H →L[ℝ] H := (U.trans x).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have t : HasFDerivAt (fun y : E4 => y - x) (ContinuousLinearMap.id ℝ E4) x := (hasFDerivAt_id x).sub_const x
  have a' := HasFDerivAt.comp (g := fun y => U.trans y (w : H)) (f := fun y => y - x) x a t
  have c (y : E4) : U.trans y (w : H) = L (U.trans (y - x) (w : H)) := by
    change _ = U.trans x _
    rw [← U.trans_add, add_sub_cancel]
  have f := ((L.hasFDerivAt.comp x a').congr_of_eventuallyEq (Eventually.of_forall c)).fderiv
  rw [f]
  ext e
  have he : e = ∑ μ, e μ • ax μ := by
    have := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr e
    simpa using this.symm
  have s : fderiv ℝ (fun y => U.trans y (w : H)) 0 e = ∑ μ, e μ • (U.gen (ax μ) w : H) := by
    conv_lhs => rw [he, map_sum]
    exact Finset.sum_congr rfl fun μ _ => map_smul _ _ _
  change U.trans x (fderiv ℝ (fun y => U.trans y (w : H)) 0 e) = _
  rw [s, map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  exact ((U.trans x).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul (e μ) _

/-- Each derivative of the orbit is bounded by an energy norm. -/
theorem orbit_bound (sp : U.SpectrumIn forwardCone) (k : ℕ) : ∃ K N, 0 ≤ K ∧ ∀ (w : U.smooth) (x : E4),
    ‖iteratedFDeriv ℝ k (fun y => U.trans y (w : H)) x‖ ≤ K * ‖(U.energy N w : H)‖ := by
  induction k with
  | zero => exact ⟨1, 0, zero_le_one, fun w x => by rw [norm_iteratedFDeriv_zero, LinearIsometryEquiv.norm_map, Point.energy_zero, one_mul]⟩
  | succ k ih =>
    obtain ⟨K, N, K0, h⟩ := ih
    choose G M G0 g using fun μ => gen_bound sp N μ
    let Λ : Fin 4 → H →L[ℝ] E4 →L[ℝ] H := fun μ => ContinuousLinearMap.smulRightL ℝ E4 H (EuclideanSpace.proj μ)
    refine ⟨∑ μ, ‖Λ μ‖ * (K * G μ), Finset.univ.sup M, Finset.sum_nonneg fun μ _ => mul_nonneg (norm_nonneg (Λ μ)) (mul_nonneg K0 (G0 μ)),
      fun w x => ?_⟩
    have sm (μ : Fin 4) : ContDiff ℝ ∞ fun y => U.trans y (U.gen (ax μ) w : H) := (U.gen (ax μ) w).2
    have e : fderiv ℝ (fun y => U.trans y (w : H)) = fun y => ∑ μ, (Λ μ ∘ fun y => U.trans y (U.gen (ax μ) w : H)) y :=
      funext fun y => fderiv_orbit w y
    rw [← norm_iteratedFDeriv_fderiv, e, iteratedFDeriv_sum fun μ _ => ((Λ μ).contDiff.comp (sm μ)).of_le (by exact_mod_cast le_top),
      Finset.sum_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    rw [(Λ μ).iteratedFDeriv_comp_left (sm μ).contDiffAt (by exact_mod_cast le_top)]
    refine ((Λ μ).norm_compContinuousMultilinearMap_le _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((h _ x).trans ?_) (norm_nonneg _)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((g μ w).trans ?_) K0
    exact mul_le_mul_of_nonneg_left (energy_mono sp (Finset.le_sup (f := M) (Finset.mem_univ μ)) w) (G0 μ)

end LimitForm
