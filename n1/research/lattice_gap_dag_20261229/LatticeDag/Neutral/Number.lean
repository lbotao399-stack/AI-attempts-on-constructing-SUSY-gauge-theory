import LatticeDag.Neutral.Forms
import WardLib.ArcTurn

/-! The number of the expansion of `φφ` is the two-point function up to a power of the distance, at every pair of Euclidean points. -/

noncomputable section

open scoped ComplexConjugate SchwartzMap InnerProductSpace Topology
open Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi MeasureTheory
open LatticeDag LatticeDag.Ring LatticeDag.Sectors

namespace LatticeDag.NeutralExp

variable {T : Theory}

theorem euc_sub (x y : E4) : euc (x - y) = euc x - euc y := by
  have := WardProof.ArcMotion.euc_lin 1 (-1) x y
  rw [one_smul, neg_one_smul, ← sub_eq_add_neg] at this
  rw [this]; simp [sub_eq_add_neg]

theorem euc_inj {x y : E4} (h : euc x = euc y) : x = y := by
  have k := UnitaryMean.euc_det (x - y)
  rw [euc_sub, h, sub_self, Matrix.det_zero (by infer_instance)] at k
  have : ‖x - y‖ ^ 2 = 0 := by exact_mod_cast k.symm
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))

/-- Rotations keep the distance. -/
theorem dist_rot {A B : SL2} {x y x' y' : E4} (hx : euc x' = A.1 * euc x * B.1ᵀ) (hy : euc y' = A.1 * euc y * B.1ᵀ) :
    dist x' y' = dist x y := by
  have k : euc (x' - y') = A.1 * euc (x - y) * B.1ᵀ := by
    rw [euc_sub, euc_sub, hx, hy, Matrix.mul_sub, Matrix.sub_mul]
  have e := congrArg Matrix.det k
  rw [det_mul, det_mul, det_transpose, A.2, B.2, one_mul, mul_one, UnitaryMean.euc_det, UnitaryMean.euc_det, ofReal_inj] at e
  rw [dist_eq_norm, dist_eq_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

/-- Each pair of points can be turned until the first is earlier. -/
theorem turn_ordered {x y : E4} (h : x ≠ y) : ∃ A B : SL2, A.1 ∈ unitary M2 ∧ B.1 ∈ unitary M2 ∧ ∃ x' y' : E4,
    euc x' = A.1 * euc x * B.1ᵀ ∧ euc y' = A.1 * euc y * B.1ᵀ ∧ x' 0 < y' 0 ∧ ‖x'‖ = ‖x‖ ∧ ‖y'‖ = ‖y‖ := by
  have n0 : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  let e : E4 := EuclideanSpace.single 0 1
  obtain ⟨g, g1, g2, hg⟩ := WardProof.MeanCoefficient.turn (‖y - x‖⁻¹ • (y - x)) e
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']) (by simp [e])
  obtain ⟨R, hR⟩ := WardProof.Turn.isom g g1 g2
  refine ⟨g.1, g.2, g1, g2, R x, R y, hR x, hR y, ?_, R.norm_map x, R.norm_map y⟩
  have k : R (‖y - x‖⁻¹ • (y - x)) = e := euc_inj ((hR _).trans hg.symm)
  have k' : R y - R x = ‖y - x‖ • e := by
    rw [← k, map_smul, map_sub, smul_smul, mul_inv_cancel₀ n0.ne', one_smul]
  have := congrFun (congrArg (WithLp.equiv 2 _) k') 0
  have j : R y 0 - R x 0 = ‖y - x‖ := by simpa [e] using this
  linarith

theorem number_small {ω : Word T.L → ℂ} (sw : EuclideanOf T ω) (one : ω [] = 1)
    (cent : ∀ (V : T.L) (f : Test), HasCompactSupport f → ω [(V, f)] = 0) {ξ : ℂ} (tw : TwoPoint T ξ)
    (hφ : T.φ ∈ T.dim 6) (inv : ∀ g, T.rot g T.φ = T.φ) (K : Kernel T 6 6) (hK : K.Euclidean ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ κ, ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x y, (x, y) ∈ Shape κ ρ → ‖ξ - K.c x y T.φ T.φ‖ ≤ C * dist x y ^ δ := by
  obtain ⟨δ, δ0, hδ⟩ := hK
  refine ⟨δ, δ0, fun κ => ?_⟩
  obtain ⟨C, ρ, ρ0, hC⟩ := hδ _ hφ _ hφ κ [] ⟨by simp [tests], by simp [tests]⟩ (by simp [tests])
  -- ordered pairs
  have ord (x y : E4) (p : (x, y) ∈ Shape κ ρ) (lt : x 0 < y 0) : ‖ξ - K.c x y T.φ T.φ‖ ≤ C * dist x y ^ δ := by
    obtain ⟨f, hf⟩ := exists_shrinks x
    obtain ⟨g, hg⟩ := exists_shrinks y
    obtain ⟨e, he⟩ := exists_shrinks 0
    refine le_of_forall_pos_le_add fun s s0 => ?_
    have ev : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) < (y 0 - x 0) / 2 :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (by linarith)
    obtain ⟨j, hj, small⟩ := ((hC x y p f g e hf hg he s s0).and ev).exists
    have val : ω [(T.φ, f j), (T.φ, g j)] = ξ := by
      obtain ⟨W, hW, eW⟩ := sw 1 ![T.φ, T.φ]
      obtain ⟨G, hG, eG⟩ := tw
      have near {a b : E4} (h : ‖b - a‖ ≤ 1 / ((j : ℝ) + 1)) : |b 0 - a 0| ≤ 1 / ((j : ℝ) + 1) := by
        have k : |‖(b - a) 0‖| ≤ ‖b - a‖ := by
          rw [EuclideanSpace.norm_eq]
          exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => ‖(b - a) i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 0))
        rw [abs_norm, Real.norm_eq_abs] at k
        exact k.trans h
      have apart (a b : E4) (ha : a ∈ tsupport (f j)) (hb : b ∈ tsupport (g j)) : a 0 < b 0 := by
        have h1 := near (mem_closedBall_iff_norm.mp ((hf j).2.2 ha))
        have h2 := near (mem_closedBall_iff_norm.mp ((hg j).2.2 hb))
        rw [abs_le] at h1 h2
        linarith [h1.2, h2.1]
      have tor : TimeOrdered ![f j, g j] := by
        refine ⟨fun i => ?_, fun i i' h a ha b hb => ?_⟩
        · fin_cases i
          exacts [shrinks_cpt hf j, shrinks_cpt hg j]
        · fin_cases i <;> fin_cases i' <;> simp at h
          exact apart a b ha hb
      have e1 := eW ![f j, g j] tor
      have e2 : (List.ofFn fun i : Fin (1 + 1) => ((![T.φ, T.φ] : Fin 2 → T.L) i, (![f j, g j] : Fin 2 → Test) i)) =
          [(T.φ, f j), (T.φ, g j)] := by simp [List.ofFn_succ]
      rw [e2] at e1
      rw [e1]
      have e3 (z : Fin (1 + 1) → E4) : W (euclid z) * ∏ i, (![f j, g j] : Fin 2 → Test) i (z i) =
          ξ * ∏ i, (![f j, g j] : Fin 2 → Test) i (z i) := by
        by_cases h0 : ∏ i, (![f j, g j] : Fin 2 → Test) i (z i) = 0
        · rw [h0, mul_zero, mul_zero]
        have m (i) := subset_tsupport _ (Finset.prod_ne_zero_iff.mp h0 i (Finset.mem_univ i))
        have l : z 0 0 < z 1 0 := apart _ _ (m 0) (m 1)
        have o : ∀ i i' : Fin 2, i < i' → z i 0 < z i' 0 := by
          intro i i' h
          fin_cases i <;> fin_cases i' <;> simp at h
          exact l
        congr 1
        rw [continues_unique_euclid hW hG o, ← eG _ _ l]
        congr 2
        funext i; fin_cases i <;> rfl
      simp only [e3]
      rw [integral_const_mul]
      have pr := integral_fintype_prod_eq_prod (𝕜 := ℂ) (ι := Fin 2) (E := fun _ => E4)
        (fun i z => (![f j, g j] : Fin 2 → Test) i z)
      have pr' : ∫ z : Fin (1 + 1) → E4, ∏ i, (![f j, g j] : Fin 2 → Test) i (z i) = 1 := by
        refine pr.trans ?_
        rw [Fin.prod_univ_two]
        change (∫ z, f j z) * ∫ z, g j z = 1
        rw [(hf j).2.1, (hg j).2.1, one_mul]
      rw [pr', mul_one]
    rw [val, one, cent _ _ (shrinks_cpt he j), sub_zero, mul_one] at hj
    exact hj
  refine ⟨C, ρ, ρ0, fun x y p => ?_⟩
  obtain ⟨A, B, hA, hB, x', y', hx, hy, lt, nx, ny⟩ := turn_ordered p.1
  have d := dist_rot hx hy
  have k := (K.covariant A B hA hB x y x' y' hx hy _ hφ _ hφ).1
  rw [inv] at k
  rw [← k, ← d]
  refine ord x' y' ⟨fun h => lt.ne (congrArg (fun z : E4 => z 0) h), ?_, ?_, ?_⟩ lt
  · change dist x' y' ≤ ρ; rw [d]; exact p.2.1
  · change ‖x'‖ ≤ κ * dist x' y'; rw [d, nx]; exact p.2.2.1
  · change ‖y'‖ ≤ κ * dist x' y'; rw [d, ny]; exact p.2.2.2

end LatticeDag.NeutralExp
