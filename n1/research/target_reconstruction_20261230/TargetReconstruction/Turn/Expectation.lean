import TargetReconstruction.Statements.TurnDefect
import TargetReconstruction.TargetCutoffs.Step
import Step08ActualLatticeReflection
import Step08ActualAxisSwapLatticeSource
import Step08ActualBilinearReflectionSplit

/-! # Invariance of the target expectation under a quarter turn -/

namespace TargetReconstruction
open Matrix Complex Paper
noncomputable section

variable {N : ℕ+} {i j : Fin 4}

/-- The reflection about the cut needs one preliminary step precisely for even periods. -/
private lemma cut_offset (N : ℕ+) (j : Fin 4) :
    2 * opposite N j + 1 = if Even N.val then 1 else 0 := by
  unfold opposite
  split <;> rename_i h
  · have e : 2 * (N.val / 2) = N.val := by
      rw [Nat.even_iff] at h
      omega
    rw [← Nat.cast_two, ← Nat.cast_mul, e, ZMod.natCast_self, zero_add]
  · have e : 2 * (N.val / 2) + 1 = N.val := by
      rw [Nat.even_iff] at h
      omega
    rw [← Nat.cast_two, ← Nat.cast_mul, ← Nat.cast_one, ← Nat.cast_add, e, ZMod.natCast_self]

private def initialSite (j : Fin 4) (x : Lattice N) : Lattice N :=
  if Even N.val then x + unitStep j else x

private def initialFine (j : Fin 4) (y : Paper.Lattice (N*2)) : Paper.Lattice (N*2) :=
  if Even N.val then y + unitStep j + unitStep j else y

private lemma site_turn (h : i ≠ j) (x : Lattice N) :
    permuteSite (Equiv.swap j i) (reflectSite (opposite N) j (initialSite j x)) = quarterSite i j x := by
  funext k
  by_cases hj : k = j
  · subst k
    simp [permuteSite, reflectSite, initialSite, quarterSite, h, unitStep, apply_ite (fun f : Lattice N => f i)]
  by_cases hi : k = i
  · subst k
    simp only [permuteSite, Equiv.symm_swap, Equiv.swap_apply_right, reflectSite, if_true,
      cutReflectionCoord, cut_offset, quarterSite, if_neg h]
    unfold initialSite
    split <;> simp [unitStep]
  simp [permuteSite, Equiv.swap_apply_of_ne_of_ne hj hi, reflectSite, quarterSite, hj, hi,
    initialSite, unitStep, apply_ite (fun f : Lattice N => f k)]

private lemma fine_turn (h : i ≠ j) (y : Paper.Lattice (N*2)) :
    permuteSite (Equiv.swap j i) (doubledReflectSite (opposite N) j (initialFine j y)) = quarterFine i j y := by
  funext k
  by_cases hj : k = j
  · subst k
    simp [permuteSite, doubledReflectSite, initialFine, quarterFine, h, unitStep, apply_ite (fun f : Paper.Lattice (N*2) => f i)]
    exact fun _ => (add_zero _).trans (add_zero _)
  by_cases hi : k = i
  · subst k
    have e := congrArg (doubleCoord N) (cut_offset N j)
    rw [map_add, two_mul, map_add, ← two_mul, doubleCoord_one] at e
    simp only [permuteSite, Equiv.symm_swap, Equiv.swap_apply_right, doubledReflectSite, if_true, quarterFine, if_neg h]
    by_cases hn : Even N.val
    · rw [if_pos hn, doubleCoord_one] at e
      simp only [initialFine, if_pos hn, Pi.add_apply, unitStep, Pi.single_eq_same]
      linear_combination e
    · rw [if_neg hn, map_zero] at e
      rw [initialFine, if_neg hn]
      linear_combination e
  simp [permuteSite, Equiv.swap_apply_of_ne_of_ne hj hi, doubledReflectSite, quarterFine, hj, hi,
    initialFine, unitStep, apply_ite (fun f : Paper.Lattice (N*2) => f k)]
  exact fun _ => (add_zero _).trans (add_zero _)

private def initialLinks (j : Fin 4) (U : GaugeField (N*2)) : GaugeField (N*2) :=
  fun e => U (initialFine j e.1, e.2)

private lemma links_turn (h : i ≠ j) (U : GaugeField (N*2)) :
    initialLinks j (doubledReflectGauge (opposite N) j (permuteGauge (Equiv.swap j i) U)) = quarterLinks i j U := by
  funext ⟨y,k⟩
  by_cases hj : k = j
  · subst k
    have e : initialFine j y + unitStep j = initialFine j (y + unitStep j) := by
      unfold initialFine
      split <;> rfl
    simp only [initialLinks, doubledReflectGauge, if_true, e, permuteGauge, fine_turn h, Equiv.swap_apply_left, quarterLinks]
  simp only [initialLinks, doubledReflectGauge, if_neg hj, permuteGauge, fine_turn h, quarterLinks]
  by_cases hi : k = i
  · simp [hi]
  · rw [Equiv.swap_apply_of_ne_of_ne hj hi, if_neg hi]

private lemma spin_turn (h : i ≠ j) : reflectionSpin j * axisSwapSpin j i = quarterSpin i j := by
  have hs : axisSwapScale = ((√2 : ℝ) : ℂ)⁻¹ := by
    rw [axisSwapScale, one_div, Real.sqrt_inv, Complex.ofReal_inv]
  unfold reflectionSpin axisSwapSpin axisSwapNormal quarterSpin
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, I_mul_I, neg_one_smul,
    ← mul_assoc, mul_assoc gammaFive (gamma j), gammaFive_right_anticomm,
    mul_neg, ← mul_assoc, five_sq, one_mul, neg_mul, neg_neg, mul_smul_comm,
    mul_sub, show gamma j * gamma j = 1 from YM.CF.gammaOne j,
    show gamma j * gamma i = -(gamma i * gamma j) from YM.CF.gammaSwap j i h.symm, sub_neg_eq_add, hs]

private lemma swap_frame (i j : Fin 4) (x : Lattice N) (a : Fin 3) :
    siteSpinInsert x a * axisSwapSourceFrame N i j =
      axisSwapSpin i j * siteSpinInsert (permuteSite (Equiv.swap i j) x) a := by
  unfold axisSwapSourceFrame
  rw [← Matrix.mul_assoc]
  have e : siteSpinInsert x a * axisSwapPermutationMatrix N i j =
      siteSpinInsert (permuteSite (Equiv.swap i j) x) a := by
    unfold axisSwapPermutationMatrix
    rw [PEquiv.mul_toMatrix_toPEquiv]
    ext α q
    change (if (permuteComponent (Equiv.swap i j)).symm q = (x,α,a) then (1:ℂ) else 0) =
      if q = (permuteSite (Equiv.swap i j) x,α,a) then 1 else 0
    exact if_congr (Equiv.symm_apply_eq (permuteComponent (Equiv.swap i j))) rfl rfl
  rw [e]
  exact SiteSelector.onSpin_right _ _ _

private def initialGluino (N : ℕ+) (j : Fin 4) : Grassmann N →ₐ[ℂ] Grassmann N :=
  if Even N.val then stepGluino j else AlgHom.id ℂ _

open Classical in
private lemma initial_gen (j : Fin 4) (p : Component N) :
    initialGluino N j (gluino p) =
      (if AtQuarterSeam j p.1 then (-1 : ℂ) else 1) • gluino (initialSite j p.1,p.2) := by
  by_cases hn : Even N.val
  · simp only [initialGluino, initialSite, if_true, AtQuarterSeam, hn, true_and]
    unfold stepGluino gluino
    rw [ExteriorAlgebra.map_apply_ι, ← map_smul]
    congr 1
    funext q
    change (if AtSeam j (q.1 - unitStep j) then (-1 : ℂ) else 1) * (Pi.single p 1 : Component N → ℂ) (q.1 - unitStep j, q.2) =
      (if AtSeam j p.1 then (-1 : ℂ) else 1) * (Pi.single (p.1 + unitStep j, p.2) 1 : Component N → ℂ) q
    by_cases h : q = (p.1 + unitStep j, p.2)
    · subst q
      simp
    · have hn' : (q.1 - unitStep j, q.2) ≠ p := by
        intro e
        exact h (by rw [← e, sub_add_cancel])
      rw [Pi.single_eq_of_ne hn', Pi.single_eq_of_ne h, mul_zero, mul_zero]
  · simp [initialGluino, initialSite, AtQuarterSeam, hn]

open Classical in
private lemma quarter_gen (i j : Fin 4) (p : Component N) :
    quarterGluino i j (gluino p) = ∑ β : Fin 4,
      ((if AtQuarterSeam j p.1 then -1 else 1) * quarterSpin i j p.2.1 β : ℂ) • gluino (quarterSite i j p.1,β,p.2.2) := by
  unfold quarterGluino gluino
  rw [ExteriorAlgebra.map_apply_ι, LinearMap.sum_apply, Finset.sum_eq_single p]
  · simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_eq_same, one_smul, map_sum, map_smul]
  · intro q _ h
    simp [LinearMap.sum_apply, Pi.single_eq_of_ne h]
  · simp

private lemma gluino_turn (h : i ≠ j) :
    (subst (axisSwapSourceFrame N j i)).comp
      ((subst (reflectionSourceFrame (opposite N) j)).comp (initialGluino N j)) = quarterGluino i j := by
  apply ExteriorAlgebra.hom_ext
  apply (Pi.basisFun ℂ (Component N)).ext
  rintro ⟨x,α,a⟩
  rw [Pi.basisFun_apply]
  change subst (axisSwapSourceFrame N j i)
    (subst (reflectionSourceFrame (opposite N) j) (initialGluino N j (gluino (x,α,a)))) = quarterGluino i j (gluino (x,α,a))
  rw [initial_gen, quarter_gen, map_smul, map_smul]
  dsimp only
  rw [← siteSpinInsert_gen (initialSite j x) a α, subst_comp (siteSpinInsert (initialSite j x) a), siteSpinInsert_frame, subst_comp,
    Matrix.mul_assoc, swap_frame, ← Matrix.mul_assoc, spin_turn h, site_turn h, ← subst_comp, subst_gen, map_sum]
  simp only [map_smul, siteSpinInsert_gen, Finset.smul_sum, smul_smul]

private lemma initial_expectation (β : ℝ) (c : SU2 → ℝ) (j : Fin 4) (X : GaugeField (N*2) → Grassmann N) :
    expectation β c (fun U => initialGluino N j (X (initialLinks j U))) = expectation β c X := by
  by_cases hn : Even N.val
  · have he : initialLinks (N := N) j = stepLinks j := by
      funext U e
      simp only [initialLinks, initialFine, if_pos hn, stepLinks]
    simp only [initialGluino, if_pos hn, he]
    exact stepExpectation N β c j X
  · have he : initialLinks (N := N) j = id := by
      funext U e
      simp only [initialLinks, initialFine, if_neg hn, id_eq]
    simp only [initialGluino, if_neg hn, he, id_eq, AlgHom.id_apply]

/-- The cut reflection followed by the ordered swap gives the chosen lift of the turn. -/
theorem turnExpectation : TurnExpectation := by
  intro N β c hc i j h X
  let Y := fun U => initialGluino N j (X (initialLinks j U))
  let Z := fun U => subst (reflectionSourceFrame (opposite N) j) (Y (doubledReflectGauge (opposite N) j U))
  have e := (actual_expectation_axisSwap j i h.symm β hc Z).trans
    ((actual_expectation_linear_reflection j β hc Y).trans (initial_expectation β c j X))
  rw [← gluino_turn h]
  simp only [Z, Y, links_turn h] at e
  exact e

end
end TargetReconstruction
