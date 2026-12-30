import SignedPressurePair

/-!
# Norm bounds for the physical rectangular row and block correction
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

variable [NeZero m] [NeZero L] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem reindexed_bound {K : Type} [Fintype K] [DecidableEq K] (e : K ≃ I ⊕ J)
    (A : Matrix I I ℂ) (B : Matrix I J ℂ) (C : Matrix J I ℂ) (D : Matrix J J ℂ) :
    ‖(fromBlocks A B C D).submatrix e e‖ ≤ (‖A‖+‖B‖)+(‖C‖+‖D‖) := by
  let f : I → K := e.symm ∘ Sum.inl
  let g : J → K := e.symm ∘ Sum.inr
  have hl : Function.Injective f := e.symm.injective.comp Sum.inl_injective
  have hr : Function.Injective g := e.symm.injective.comp Sum.inr_injective
  have h : (fromBlocks A B C D).submatrix e e =
      (embed f f A + embed f g B) + (embed g f C + embed g g D) := by
    ext i j
    obtain ⟨x,rfl⟩ := e.symm.surjective i
    obtain ⟨y,rfl⟩ := e.symm.surjective j
    cases x <;> cases y <;>
      simp [Matrix.add_apply,embed_formula,f,g,Finset.sum_ite_eq,fromBlocks]
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (embed_norm hl hl A) (embed_norm hl hr B)))
    ((norm_add_le _ _).trans (add_le_add (embed_norm hr hl C) (embed_norm hr hr D))))

theorem smooth_op (V : Links m L) : ‖smoothColumn V‖ ≤ endCost := by
  have he := end_pos.le
  have h : 0*(L:ℝ) ≤ XuGap.ActualNativePhysicalSignDefect.nativeRate := by rw [zero_mul]; exact native_positive.le
  have hl (x : Node m Unit) :
      ∑ y, ‖smoothColumn V x y‖ ≤ endCost*(L:ℝ)^4*‖smoothWeight L‖ := by
    simpa only [weight,zero_mul,Real.exp_zero,one_mul] using smooth_row V le_rfl h x
  have hr (y : Node m (Digit L)) :
      ∑ x, ‖smoothColumn V x y‖ ≤ endCost*‖smoothWeight L‖ := by
    simpa only [weight,zero_mul,Real.exp_zero,one_mul] using smooth_col V le_rfl h y
  refine (schur_operator (by positivity) (by positivity) hl hr).trans ?_
  rw [show endCost*(L:ℝ)^4*‖smoothWeight L‖*(endCost*‖smoothWeight L‖) =
      (endCost*((L:ℝ)^2 * ‖smoothWeight L‖))^2 by ring,Real.sqrt_sq (by positivity)]
  exact mul_le_of_le_one_right he (smoothWeight_bound L)

theorem projection_bound (P : Matrix I I ℂ) (hp : P*P=P) (hh : Pᴴ=P) : ‖P‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self P
  rw [hh,hp] at h
  nlinarith

omit [NeZero L] in
theorem transfer_op (S : Matrix (Node m Unit) (Node m (Digit L)) ℂ)
    (C : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ)
    (hc : ‖C‖ ≤ 1) : ‖transfer S C‖ ≤ 3+3*‖S‖ := by
  have hb : ‖1+C‖ ≤ 2 :=
    (norm_add_le _ _).trans ((add_le_add (unit_bound _) hc).trans_eq (by norm_num))
  rw [transfer]
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (show ‖chiral m L‖ ≤ 1 from keep_norm _)).trans ?_)
  rw [quad]
  refine (reindexed_bound _ _ _ _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  linarith only [hb,(l2_opNorm_mul S (1+C)).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg S)),unit_bound (Node m Unit)]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.reindexed_bound
#print axioms XuGap.MagneticGrid.SignedCell.smooth_op
#print axioms XuGap.MagneticGrid.SignedCell.projection_bound
#print axioms XuGap.MagneticGrid.SignedCell.transfer_op

/-!
# Uniform upper endpoint and logarithmic operator bound
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

variable [Fintype I] [DecidableEq I] {Z U : Matrix I I ℂ} {t B : ℝ}

theorem log_operator (hz : Z.PosSemidef) (hu : IsUnit Z) (hb : 1 ≤ B)
    (h1 : ‖Z‖ ≤ B) (h2 : ‖Ring.inverse Z‖ ≤ B) : ‖gramLog Z‖ ≤ Real.log B := by
  rw [gramLog_spectral hz hu]
  apply spectral_op_bound hz.1.eigenvectorUnitary.property.1 _ (Real.log_nonneg hb)
  intro i
  letI : Nonempty I := ⟨i⟩
  have hi := unit_eigen_pos hz hu i
  have hn := spectrum.norm_le_norm_of_mem (hz.1.eigenvalues_mem_spectrum_real i)
  rw [Real.norm_eq_abs,abs_of_pos hi] at hn
  have hr := Real.log_le_log (inv_pos.mpr hi) (unit_eigen_lower hz hu h2 i)
  rw [Real.log_inv] at hr
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  exact ⟨by linarith only [hr],Real.log_le_log hi (hn.trans h1)⟩

theorem gram_operator (W : Matrix I I ℂ) (hp : U*U=U) (hh : Uᴴ=U)
    (hw : ‖W‖ ≤ B) : ‖W*Wᴴ+1-U‖ ≤ B^2+1 := by
  rw [add_sub_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ (complement U hp hh))
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose,←sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hw _

theorem graph_operator [NeZero m] [NeZero L] {p : Off L I}
    {A : Matrix (Node m I) (Node m I) ℂ} (ha : 0 ≤ a)
    (h : Both (weight m a p p) A δ) (hd : δ ≤ 1) : ‖A‖ ≤ 1 := by
  apply schur_equal zero_le_one
  · intro i
    exact (Finset.sum_le_sum fun j _ =>
      le_mul_of_one_le_left (norm_nonneg _) (weight_ge ha p p i j)).trans ((h.1 i).trans hd)
  · intro j
    exact (Finset.sum_le_sum fun i _ =>
      le_mul_of_one_le_left (norm_nonneg _) (weight_ge ha p p i j)).trans ((h.2 j).trans hd)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.log_operator
#print axioms XuGap.MagneticGrid.SignedCell.gram_operator
#print axioms XuGap.MagneticGrid.SignedCell.graph_operator

/-!
# The retained trace counts six spin-color slots on each cell offset
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualNativeColorMatrix (CIndex)
variable [NeZero m]

theorem retained_count (L : ℕ) (i : Ambient L) :
    ∑ j : CIndex, (if retained L i j.2 then (1:ℝ) else 0) = 6 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  cases i <;> norm_num [retained,finePlus,show (1:Fin 4) ≠ 3 by decide,
    show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 3 by decide,
    show Fin.succ (2:Fin 3) = 3 by decide]

theorem physical_count (m L : ℕ) [NeZero m] :
    ∑ x : Node m (Ambient L), (if retained L x.2.1 x.2.2.2 then (1:ℝ) else 0) =
      6*((L:ℝ)^4+1)*(m:ℝ)^4 := by
  rw [Fintype.sum_prod_type]
  have hx : (∑ i : Ambient L × CIndex, (if retained L i.1 i.2.2 then (1:ℝ) else 0)) =
      ∑ _i : Ambient L, (6:ℝ) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => retained_count L i)
  simp only [hx,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Site,Ambient,Digit,Fintype.card_fun,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,
    ZMod.card,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  ring

theorem retained_trace {W : Matrix (Node m (Ambient L)) (Node m (Ambient L)) ℂ}
    (hw : chiral m L * W=W) {D : ℝ} (hn : ‖gramLog (W*Wᴴ+1-chiral m L)‖ ≤ D) :
    |∑ i, (gramLog (W*Wᴴ+1-chiral m L) i i).re| ≤ 6*((L:ℝ)^4+1)*(m:ℝ)^4*D := by
  rw [←physical_count,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases h : retained L i.2.1 i.2.2.2 = true
  · rw [if_pos h,one_mul]
    exact (Complex.abs_re_le_norm _).trans ((operator_entry _ i i).trans hn)
  · rw [if_neg h,zero_mul]
    have hz := log_row_zero (fun j : Node m (Ambient L) => retained L j.2.1 j.2.2.2)
      hw i i (Bool.eq_false_iff.mpr h)
    change gramLog (W*Wᴴ+1-chiral m L) i i = 0 at hz
    rw [hz,Complex.zero_re,abs_zero]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.retained_count
#print axioms XuGap.MagneticGrid.SignedCell.physical_count
#print axioms XuGap.MagneticGrid.SignedCell.retained_trace

/-!
# Extensive absolute bound with the physical rectangular cardinality
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

open XuGap.ActualNativePhysicalSignDefect
variable [NeZero m] [NeZero L] {V : Links m L} {A : Config m}
variable {S : Matrix (Node m Unit) (Node m (Digit L)) ℂ}
variable {C : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ}
variable {F : Sym Unit (Digit L)} {f : Extension Unit (Digit L)}
variable {D E c R B : ℝ} {k l : ℕ}

def logCap (L : ℕ) (B r : ℝ) := max ((3+3*r)^2+1) (2*((B^2+1)*(L:ℝ)^2))

theorem PairData.delta_le (h : PairData V A k l S C F f b c D E R B δ) : δ ≤ 1 := by
  have hs : Uniform _ _ _ _ _ _ _ _ _ := h.small
  exact (le_mul_of_one_le_right hs.curvature (one_le_pow₀ width)).trans hs.small

theorem PairData.upper (h : PairData V A k l S C F f b c D E R B δ) {r : ℝ} (hr : ‖S‖ ≤ r) :
    let W := transfer S C * pairProjection V A k l
    ‖W*Wᴴ+1-chiral m L‖ ≤ (3+3*r)^2+1 := by
  intro W
  have hd := (show Uniform _ _ _ _ _ _ _ _ _ from h.small).curvature
  have hi := pair_idem V A k l hd h.fine h.coarse (by linarith [h.sign])
  have hp := projection_bound _ hi (pair_self V A k l)
  have hg := graph_operator (h.small.rate h.narrow).1.le h.graph h.delta_le
  apply gram_operator W (target_idem _ _) (target_self _ _)
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans ?_)
  exact (transfer_op S C hg).trans (by linarith)

theorem PairData.absolute (h : PairData V A k l S C F f b c D E R B δ) {r : ℝ} (hr : ‖S‖ ≤ r) :
    let W := transfer S C * pairProjection V A k l
    let Z := W*Wᴴ+1-chiral m L
    |Real.log (Real.sqrt Z.det.re)| ≤ 3*((L:ℝ)^4+1)*(m:ℝ)^4 * Real.log (logCap L B r) := by
  intro W Z
  obtain ⟨⟨_,ht⟩,_⟩ := h.comparisons
  have hw : chiral m L * W=W := by unfold W; rw [←Matrix.mul_assoc,target_range]
  have h0 : 1 ≤ logCap L B r :=
    (show 1 ≤ (3+3*r)^2+1 by nlinarith [sq_nonneg (3+3*r)]).trans (le_max_left _ _)
  have h1 : ‖Z‖ ≤ logCap L B r := (h.upper hr).trans (le_max_left _ _)
  have h2 : ‖Ring.inverse Z‖ ≤ logCap L B r :=
    (h.isomorphism.1.inverse_lt ht.actual.isHermitian
      (mul_pos (by positivity) (zero_lt_one.trans_le (one_le_pow₀ width)))).le.trans (le_max_right _ _)
  have hb := retained_trace hw (log_operator ht.actual ht.unit h0 h1 h2)
  rw [h.pressure.2.2.1,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hb]

theorem smooth_wave_op (V : Links m L) {z : ℂ} (hz : ‖z-1‖ ≤ δ) (hd : δ ≤ 1) :
    ‖z • smoothColumn V‖ ≤ 2*endCost := by
  have he := norm_sub_norm_le z (1:ℂ)
  rw [norm_one] at he
  exact (norm_smul_le _ _).trans
    (mul_le_mul (by linarith) (smooth_op V) (norm_nonneg _) (by norm_num))

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.logCap
#print axioms XuGap.MagneticGrid.SignedCell.PairData.delta_le
#print axioms XuGap.MagneticGrid.SignedCell.PairData.upper
#print axioms XuGap.MagneticGrid.SignedCell.PairData.absolute
#print axioms XuGap.MagneticGrid.SignedCell.smooth_wave_op

/-!
# Both complete smooth logarithms and the normalized scalar bound
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

open XuGap.ActualNativePhysicalSignDefect

theorem smooth_pressure :
    ∃ b ε : ℝ, 0 < b ∧ 0 < ε ∧
      ∀ (l k m : ℕ) [NeZero m] (V : Links m (oddSide l)) (A : Config m)
        (C : Matrix (Node m (Digit (oddSide l))) (Node m (Digit (oddSide l))) ℂ)
        (z : ℂ) (δ : ℝ), 0 ≤ δ → δ*(oddSide l:ℝ)^56 ≤ ε → ‖z-1‖ ≤ δ →
        loops V.A δ → loops A δ → Compatible V A δ →
        Both (weight m (rate (oddSide l) b) (digits (oddSide l)) (digits (oddSide l))) C δ →
        let P := pairProjection V A k (joinHalf l k)
        let U := chiral m (oddSide l)
        let W := transfer (z • smoothColumn V) C * P
        let Z := W*Wᴴ+1-U
        let Y := Wᴴ*W+1-P
        let w := weight m (rate (oddSide l) b) (positions (oddSide l)) (positions (oddSide l))
        let H := logPrice (oddSide l) b (Real.exp (8*nativeRate)) endCost
          (2*endCost) inverseConstant δ
        Both w (gramLog Z) H ∧ Both w (gramLog Y) H ∧
        0 < Real.sqrt Z.det.re ∧ Real.sqrt Z.det.re = Real.sqrt Y.det.re ∧
        Real.log (Real.sqrt Z.det.re) = (∑ i, (gramLog Z i i).re)/2 ∧
        Real.log (Real.sqrt Y.det.re) = (∑ i, (gramLog Y i i).re)/2 ∧
        |Real.log (Real.sqrt Z.det.re)| ≤ 3*((oddSide l:ℝ)^4+1)*(m:ℝ)^4 *
          Real.log (logCap (oddSide l) inverseConstant (2*endCost)) := by
  obtain ⟨b,ε,hb,hε,h⟩ := smooth_threshold
  refine ⟨b,ε,hb,hε,?_⟩
  intro l k m _ V A C z δ hd hs hz hv hc he hg
  have q := h l k m V A C z δ hd hs hz hv hc he hg
  have hP := q.pressure
  exact ⟨q.logs.1,q.logs.2,hP.1,hP.2.1,hP.2.2.1,hP.2.2.2,
    q.absolute (smooth_wave_op V hz q.delta_le)⟩

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.smooth_pressure
