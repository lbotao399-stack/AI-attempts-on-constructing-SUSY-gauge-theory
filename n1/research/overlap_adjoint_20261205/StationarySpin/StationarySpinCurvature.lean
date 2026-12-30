import SignedChangeHistory
import OrderedDerivatives
import GraphIteration

/-!
# Curvature in the original three adjoint coordinates, including the other central lift
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open scoped InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental advance Mat2)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_mul adjoint_inverse adjoint_unitaryL adjoint_trace_real)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeQColor (COp)
open XuGap.ActualNativeBandHaar (basisSpin)
variable {n : ℕ} [NeZero n] {A : Config n} {ε : ℝ}

theorem color_diagonal (u : SU2) (i : Fin 3) :
    colorEntry (colorLift (adMatrix u)) (i,0) (i,0) = adMatrix u i i := by
  rw [colorEntry,colorBasis_inner,colorLift_apply]
  simp [colorBasis_apply,smul_ite,Finset.sum_ite_eq',basisSpin,EuclideanSpace.single_apply]

theorem color_chord (u : SU2) (i : Fin 3) :
    ‖(1 - (colorLift (adMatrix u) : COp)) (colorBasis (i,0))‖^2 =
      2*(1-(adMatrix u i i).re) := by
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    @norm_sub_sq ℂ,←colorEntry,color_diagonal,color_is_link,LinearIsometry.norm_map,colorBasis_norm]
  change (1:ℝ)^2-2*(adMatrix u i i).re+1^2 = _
  ring

theorem lie_total (u : SU2) :
    (∑ i, (lieSlot u i)^2) + (fundamental u 0 0).re^2 = 1 := by
  have h := row_unit u
  simp [Fin.sum_univ_four,rowFour,Fin.sum_univ_three,lieSlot] at h ⊢
  linarith

theorem lie_chord_sum (u : SU2) :
    8 * (∑ i, (lieSlot u i)^2) =
       ∑ i : Fin 3, ‖(1 - (colorLift (adMatrix u) : COp)) (colorBasis (i,0))‖^2 := by
  simp_rw [color_chord]
  have h := adjoint_trace_real u
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_three,Complex.add_re] at h
  rw [Fin.sum_univ_three (fun i => 2*(1-(adMatrix u i i).re))]
  linarith [lie_total u]

theorem lie_total_based (g u : SU2) :
    (∑ i, (lieSlot (g*u*g⁻¹) i)^2) = ∑ i, (lieSlot u i)^2 := by
  have h : Matrix.trace (adMatrix (g*u*g⁻¹)) = Matrix.trace (adMatrix u) := by
    rw [adjoint_mul,adjoint_mul,Matrix.trace_mul_comm,←Matrix.mul_assoc,←adjoint_mul,
      inv_mul_cancel,ActualU1AdjointAlgebraU01.adjoint_one,one_mul]
  have t := congrArg Complex.re h
  rw [adjoint_trace_real,adjoint_trace_real] at t
  linarith [lie_total u,lie_total (g*u*g⁻¹)]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.color_diagonal
#print axioms XuGap.MagneticGrid.SignedCell.color_chord
#print axioms XuGap.MagneticGrid.SignedCell.lie_total
#print axioms XuGap.MagneticGrid.SignedCell.lie_chord_sum
#print axioms XuGap.MagneticGrid.SignedCell.lie_total_based

/-!
# The adjoint square controls every based elementary slot without a fundamental chart
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open scoped InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental advance Mat2)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_mul adjoint_inverse adjoint_unitaryL adjoint_trace_real)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeQColor (COp)
open XuGap.ActualNativeBandHaar (basisSpin)
variable {n : ℕ} [NeZero n] {A : Config n} {ε : ℝ}

theorem adjoint_based_square (g u : SU2)
    (hu : ‖(colorLift (adMatrix u) : COp) - 1‖ ≤ ε) :
    8 * (∑ i, (lieSlot (g*u*g⁻¹) i)^2) ≤ 3*ε^2 := by
  rw [lie_total_based,lie_chord_sum]
  have h (i : Fin 3) : ‖(1-(colorLift (adMatrix u) : COp)) (colorBasis (i,0))‖ ≤ ε := by
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [colorBasis_norm,mul_one,norm_sub_rev]
    exact hu
  simpa using Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)

theorem adjoint_based_bound (g u : SU2)
    (hu : ‖(colorLift (adMatrix u) : COp) - 1‖ ≤ ε) (k : Fin 3) :
    |lieSlot (g*u*g⁻¹) k| ≤ ε := by
  apply le_of_sq_le_sq _ ((norm_nonneg _).trans hu)
  rw [sq_abs]
  have h := Finset.single_le_sum (f:=fun i => (lieSlot (g*u*g⁻¹) i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  linarith [adjoint_based_square g u hu,sq_nonneg ε]

theorem periodic_absolute (A : Config n) (t : LoopSlot n) : ‖t.periodic A‖ ≤ 1 := by
  cases t <;> rw [LoopSlot.periodic,Complex.norm_real,Real.norm_eq_abs] <;> exact lie_unit _ _

theorem periodic_elementary (hA : loops A ε) (t : LoopSlot n) (ht : t.long = false) :
    ‖t.periodic A‖ ≤ ε := by
  cases t with
  | winding => cases ht
  | localSquare x p i j ne k =>
    have h := hA (neutralSite n (endSite p x)) (turnStep (i,true)) (turnStep (j,true))
    rw [around_forward] at h
    rw [LoopSlot.periodic,Complex.norm_real,Real.norm_eq_abs]
    exact adjoint_based_bound _ _ h k

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.adjoint_based_square
#print axioms XuGap.MagneticGrid.SignedCell.adjoint_based_bound
#print axioms XuGap.MagneticGrid.SignedCell.periodic_absolute
#print axioms XuGap.MagneticGrid.SignedCell.periodic_elementary

/-!
# A local slot or the period reserve pays the same factor
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignMatrix (FullIndex fullWeight)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.NativeStationaryInheritanceWeight947 (rootedWeight)
open XuGap.ActualStationaryDeckCharacter948 (phase phase_norm)
variable {n k : ℕ} [NeZero n] {A : Config n} {α ε M : ℝ} {Λ : Type*}
variable {χ χ' : Fin 4 → ℂ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

theorem ordered_slot_unit (t : Fin k → LoopSlot n) (A : Config n) :
    ‖∏ j, (t j).periodic A‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => periodic_absolute _ _)

theorem ordered_slot_small (t : Fin k → LoopSlot n) (hA : loops A ε) (i : Fin k)
    (h : (t i).long = false) : ‖∏ j, (t j).periodic A‖ ≤ ε := by
  rw [norm_prod,←Finset.mul_prod_erase _ (fun j => ‖(t j).periodic A‖) (Finset.mem_univ i)]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one
    (fun _ _ => norm_nonneg _) (fun _ _ => periodic_absolute _ _))).trans (periodic_elementary hA _ h)

theorem ordered_slot_price (t : Fin k → LoopSlot n) (hk : 0 < k) (i j : FullIndex n)
    (hA : loops A ε) (ha : 0 ≤ α) (hn : Real.exp (-(α/2)*n) ≤ ε) :
    ‖∏ l, (t l).periodic A‖ ≤ Real.exp (α/2*chainRadius i.1 j.1 t)*ε := by
  let l : Fin k := ⟨0,hk⟩
  cases h : (t l).long with
  | false =>
    exact (ordered_slot_small t hA l h).trans
      (le_mul_of_one_le_left ((Real.exp_pos _).le.trans hn) (Real.one_le_exp (by positivity)))
  | true =>
    refine (ordered_slot_unit t A).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le)
    rw [←Real.exp_add]
    apply Real.one_le_exp
    have hw : (n:ℝ) ≤ chainRadius i.1 j.1 t := by exact_mod_cast chain_wind _ _ t ⟨l,h⟩
    linarith [mul_le_mul_of_nonneg_left hw ha]

theorem ordered_value_price (t : OrderedRow n k) (hk : 0 < k) (i j : FullIndex n)
    (hA : loops A ε) (ha : 0 ≤ α) (hn : Real.exp (-(α/2)*n) ≤ ε)
    {w : ℝ} (he : w ≤ Real.exp (α/2*chainRadius i.1 j.1 t.mark)) :
    w * ‖t.value A‖ ≤ t.size α i j * ε := by
  have hd := (Real.exp_pos _).le.trans hn
  have hc := mul_le_of_le_one_right (norm_nonneg t.coeff) (periodic_product A t.transport)
  rw [OrderedRow.value,norm_mul,norm_mul]
  apply (mul_le_mul he (mul_le_mul hc (ordered_slot_price t.mark hk i j hA ha hn)
    (norm_nonneg _) (norm_nonneg _)) (by positivity) (by positivity)).trans
  let r : ℝ := chainRadius i.1 j.1 t.mark
  have hr : 0 ≤ r := by unfold r; positivity
  have e : Real.exp (α/2*r)*Real.exp (α/2*r) = Real.exp (α*r) := by
    rw [←Real.exp_add]
    congr 1
    ring
  change Real.exp (α/2*r)*(‖t.coeff‖*(Real.exp (α/2*r)*ε)) ≤
    ‖t.coeff‖*((1+r)*Real.exp (α*r))*ε
  rw [←e]
  nlinarith only [show 0 ≤ ‖t.coeff‖*r*Real.exp (α/2*r)*Real.exp (α/2*r)*ε by positivity]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.ordered_slot_unit
#print axioms XuGap.MagneticGrid.SignedCell.ordered_slot_small
#print axioms XuGap.MagneticGrid.SignedCell.ordered_slot_price
#print axioms XuGap.MagneticGrid.SignedCell.ordered_value_price
