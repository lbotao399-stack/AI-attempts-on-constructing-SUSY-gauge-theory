import Recon.Proof.SmoothTools
import WardLib.UnitaryMean

/-! # Node `TurnCut` of `Stmt/Smooth.lean`: other directions by rotation -/

noncomputable section
open scoped Topology ComplexConjugate Matrix
open Filter Function Metric GoT GoT.WardLib LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel

namespace Recon.Smooth

/-- A unit vector is turned to the time axis by a left factor. -/
theorem exists_turn {n : E4} (hn : ‖n‖ = 1) : ∃ (A : SL2) (T : E4 ≃ₗᵢ[ℝ] E4), A.1 ∈ unitary M2 ∧ (∀ x, euc (T x) = A.1 * euc x * (1 : SL2).1ᵀ) ∧ T n = e0 := by
  let w : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![n 0, -n 1, -n 2, -n 3]
  have w0 : w 0 = n 0 := rfl
  have w1 : w 1 = -n 1 := rfl
  have w2 : w 2 = -n 2 := rfl
  have w3 : w 3 = -n 3 := rfl
  have hw : ‖w‖ = 1 := by
    have h1 := UnitaryMean.nsq n
    have h2 := UnitaryMean.nsq w
    rw [w0, w1, w2, w3] at h2
    rw [hn] at h1
    have : ‖w‖ ^ 2 = 1 := by rw [h2]; linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).1 this
  have hA := UnitaryMean.euc_unitary hw
  let A : SL2 := ⟨euc w, by rw [UnitaryMean.euc_det, hw]; simp⟩
  obtain ⟨T, hT⟩ := LatticeDag.Xi.exists_rotation A 1 hA (Submonoid.one_mem _)
  refine ⟨A, T, hA, hT, LatticeDag.Xi.euc_inj ?_⟩
  have h1 := UnitaryMean.nsq n
  rw [hn] at h1
  have h1' : (1 : ℂ) = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2 := by exact_mod_cast (by linarith : (1 : ℝ) = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2)
  rw [hT]
  change euc w * euc n * _ = _
  rw [UnitaryMean.euc_val, UnitaryMean.euc_val, UnitaryMean.euc_val, w0, w1, w2, w3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e0] <;> ring_nf <;> simp only [Complex.I_sq] <;>
    first | done | linear_combination -h1'

theorem turnT_shiftT (T : E4 ≃ₗᵢ[ℝ] E4) (v : E4) (f : Test) : turnT T (shiftT v f) = shiftT (T v) (turnT T f) := by
  ext x
  have e : T.symm (x - T v) = T.symm x - v := by rw [map_sub, T.symm_apply_apply]
  rw [turnT_apply, shiftT_apply, shiftT_apply, turnT_apply, e]

theorem exists_turn_bound (T : E4 ≃ₗᵢ[ℝ] E4) (m : ℕ) : ∃ (C : ℝ) (m' : ℕ), 0 ≤ C ∧ ∀ f, sn m (turnT T f) ≤ C * sn m' f := by
  let L : Test →L[ℂ] Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ T.symm.toContinuousLinearEquiv
  exact exists_sn ((sn m).comp L.toLinearMap) ((continuous_sn m).comp L.continuous)

theorem turnT_in {k : ℕ} {y : Fin k → E4} {r : ℝ} {f : Fin k → Test} (T : E4 ≃ₗᵢ[ℝ] E4) (hf : In y r f) : In (fun j => T (y j)) r fun j => turnT T (f j) := fun j x hx => by
  have := hf j (turnT_support T _ hx)
  rw [mem_closedBall] at this ⊢
  rwa [← T.symm.dist_map, T.symm_apply_apply]

theorem time_inner (x : E4) : x 0 = inner x e0 (𝕜 := ℝ) := by simp [e0, EuclideanSpace.inner_single_right]

variable {tr : Trajectory}

theorem turnCut {P : Programme} {o : Selection P.R → Ops} (rot : WordRotation P o) (time : TimeCut P.R) : TurnCut P.R := by
  intro s k y hy
  obtain ⟨ε, hε, sm⟩ := exists_small (fun p : Fin k × Fin k => if p.1 < p.2 then (y p.2 0 - y p.1 0) / (‖y p.2 - y p.1‖ + 1) else 1) fun p => by
    dsimp only; split_ifs with l
    · have := hy p.1 p.2 l; have := norm_nonneg (y p.2 - y p.1); apply div_pos <;> linarith
    · exact one_pos
  refine ⟨ε, hε, fun n hn hd V j => ?_⟩
  obtain ⟨A, T, hA, hT, hTn⟩ := exists_turn hn
  have ti (x : E4) : (T x) 0 = inner x n (𝕜 := ℝ) := by rw [time_inner (T x), ← hTn, T.inner_map_map]
  have hy' : (fun j => T (y j)) ∈ Later (k := k) := fun a b l => by
    have h := sm (a, b)
    dsimp only at h
    rw [if_pos l, le_div_iff₀ (by positivity)] at h
    have h1 := abs_real_inner_le_norm (y b - y a) (n - e0)
    rw [inner_sub_right, ← time_inner (y b - y a), inner_sub_left, ← ti (y b), ← ti (y a), PiLp.sub_apply] at h1
    have h2 := (abs_le.1 h1).1
    have h3 : ‖y b - y a‖ * ‖n - e0‖ ≤ ‖y b - y a‖ * ε := mul_le_mul_of_nonneg_left hd.le (norm_nonneg _)
    have h4 := norm_nonneg (y b - y a)
    dsimp only
    nlinarith
  obtain ⟨r₁, hr₁, m, h1⟩ := time s k (fun i => (o s).rot (A, 1) (V i)) _ hy' j
  obtain ⟨r₂, hr₂, o2⟩ := exists_apart hy
  obtain ⟨r₃, hr₃, o3⟩ := exists_apart hy'
  obtain ⟨C, m', hC, hb⟩ := exists_turn_bound T m
  have hρ : 0 < min r₁ (min r₂ r₃ / 2) := by positivity
  refine ⟨_, hρ, m', fun l => ?_⟩
  obtain ⟨B, hB⟩ := h1 l
  refine ⟨|B| * C ^ k, fun f hf => ?_⟩
  have ev : (fun t : ℝ => s.S k V (cut j (t • n) f)) =ᶠ[𝓝 0] fun t : ℝ => s.S k (fun i => (o s).rot (A, 1) (V i)) (cut j (t • e0) fun i => turnT T (f i)) := by
    have : ∀ᶠ t : ℝ in 𝓝 0, |t| < min r₂ r₃ / 2 := by
      have := (continuous_abs (G := ℝ)).tendsto 0
      rw [abs_zero] at this
      exact this.eventually_lt_const (by positivity)
    filter_upwards [this] with t ht
    have le : min r₁ (min r₂ r₃ / 2) + |t| ≤ min r₂ r₃ := by linarith [min_le_right r₁ (min r₂ r₃ / 2)]
    have e0n : ‖e0‖ = 1 := by simp [e0]
    have i1 : In y r₂ (cut j (t • n) f) := cut_in hf j (by rw [norm_smul, hn, mul_one, Real.norm_eq_abs]; exact le.trans (min_le_left _ _))
    have i2 : In (fun j => T (y j)) r₃ (cut j (t • e0) fun i => turnT T (f i)) :=
      cut_in (turnT_in T hf) j (by rw [norm_smul, e0n, mul_one, Real.norm_eq_abs]; exact le.trans (min_le_right _ _))
    have eq : (fun i => turnT T (cut j (t • n) f i)) = cut j (t • e0) fun i => turnT T (f i) := by
      funext i
      unfold cut
      split_ifs
      · rw [turnT_shiftT, map_smul, hTn]
      · rfl
    have t1 := i1.ordered o2
    have w := rot s A 1 hA (Submonoid.one_mem _) T hT k V _ (sp_of_ordered t1)
    rw [eq] at w
    exact (Xi.eq_of_tiny (iterLim_S s _ (i2.ordered o3)) (iterLim_S s V t1) w).symm
  rw [ev.iteratedDeriv_eq]
  refine (hB _ ((turnT_in T hf).mono (min_le_left _ _))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul (le_abs_self B) ((Finset.prod_le_prod (fun _ _ => sn_nonneg _ _) fun i _ => hb (f i)).trans_eq ?_)
    (Finset.prod_nonneg fun _ _ => sn_nonneg _ _) (abs_nonneg B)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

example {P : Programme} {o : Selection P.R → Ops} : WordRotation P o → LimitMulti P.R → TimeCut P.R → TurnCut P.R := fun h _ => turnCut h

end Recon.Smooth
