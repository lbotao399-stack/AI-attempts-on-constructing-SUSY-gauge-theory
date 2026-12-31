import TargetFreeFlux.FreeCalibrationBase
import TargetFreeFlux.FreeGaussianData
import ChargeCalibration.WickPair

/-! Bind the actual separated free Gaussian kernel to the
calibration reference, beginning with the literal 4-letter pair.
Same-slot contractions are absent and the two intersite Wick
terms have the actual opposite signs. -/
namespace ChargeCalibration
open LatticeGap
open LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

def oldGluinoTag (j : Fin 2) (α : Fin 4) (c : Fin 3) : Tagged 2 :=
  ⟨j,(.gluino [] α,c)⟩

/-- Exact four-letter normal Wick recurrence, before summing the
two independent adjoint color indices. -/
theorem old_pair_recurrence (x : Fin 2 → R4) (α β γ δ : Fin 4) (c d : Fin 3) :
    wickRec x 4 [oldGluinoTag 0 α c,oldGluinoTag 0 β c,
                 oldGluinoTag 1 γ d,oldGluinoTag 1 δ d] =
      if c=d then
        -spinorKernel α γ (x 0-x 1)*spinorKernel β δ (x 0-x 1) +
         spinorKernel α δ (x 0-x 1)*spinorKernel β γ (x 0-x 1)
      else 0 := by
  classical
  by_cases h : c = d <;>
    simp [wickRec, oldGluinoTag, pairKernel, pairSign, isOdd, Fin.sum_univ_succ,
      h, partials]

/-- The color sum is exactly three, not nine: both intersite
fermion pairs force equal colors. -/
theorem old_pair_color_sum (x : Fin 2 → R4) (α β γ δ : Fin 4) :
    (∑ c : Fin 3, ∑ d : Fin 3,
      wickRec x 4 [oldGluinoTag 0 α c,oldGluinoTag 0 β c,
                   oldGluinoTag 1 γ d,oldGluinoTag 1 δ d]) =
       3*(-spinorKernel α γ (x 0-x 1)*spinorKernel β δ (x 0-x 1) +
         spinorKernel α δ (x 0-x 1)*spinorKernel β γ (x 0-x 1)) := by
  simp_rw [old_pair_recurrence]
  simp
  ring

def oldCurvTag (j : Fin 2) (ρ σ : Fin 4) (c : Fin 3) : Tagged 2 :=
  ⟨j,(.curv [] ρ σ,c)⟩

/-- Mixed F-X pair: unique intersite covariance matching. Since
curvature is even, no sign crosses the two species. -/
theorem old_current_pair_recurrence (x : Fin 2 → R4)
    (ρ σ τ υ α β : Fin 4) (c d : Fin 3) :
    wickRec x 4 [oldCurvTag 0 ρ σ c,oldGluinoTag 0 α c,
                 oldCurvTag 1 τ υ d,oldGluinoTag 1 β d] =
      if c=d then curvatureKernel ρ σ τ υ (x 0-x 1)*
        spinorKernel α β (x 0-x 1) else 0 := by
  classical
  by_cases h : c=d <;>
    simp [wickRec,oldGluinoTag,oldCurvTag,pairKernel,pairSign,isOdd,
      Fin.sum_univ_succ,h,partials]

/-- Derivative-free minimal raw letters are unchanged by the
nonlinear radial expansion: A(0)=0 and B(0)=F(0). -/
theorem radial_expand_gluino_zero (α : Fin 4) (c : Fin 3) :
    LinearJets.RadialRaw.expand (FreeAlgebra.ι ℂ (.gluino [] α,c)) =
      FreeAlgebra.ι ℂ (.gluino [] α,c) := by
  simp [LinearJets.RadialRaw.expand,LinearJets.RadialRaw.letter,
    LinearJets.RadialRaw.covs,LinearJets.RadialRaw.X]

theorem radial_expand_curv_zero (ρ σ : Fin 4) (c : Fin 3) :
    LinearJets.RadialRaw.expand (FreeAlgebra.ι ℂ (.curv [] ρ σ,c)) =
      FreeAlgebra.ι ℂ (.curv [] ρ σ,c) := by
  fin_cases c <;>
    simp [LinearJets.RadialRaw.expand, LinearJets.RadialRaw.letter,
      LinearJets.RadialRaw.covs, LinearJets.RadialRaw.F, LinearJets.RadialRaw.B,
      LinearJets.RadialRaw.cross, LinearJets.RadialRaw.potential,
      LinearJets.RadialRaw.jetsMul, LinearJets.RadialRaw.leibniz,
      Matrix.vecHead, Matrix.vecTail]

theorem radial_expand_rawB (a b : Fin 4) : LinearJets.RadialRaw.expand (rawB a b)=rawB a b := by
  simp [rawB,colorDotRaw,word,map_sum,map_mul,radial_expand_gluino_zero]

/-- Native raw-point finite sum and universal multilinear extension
are the exact same coefficients, not two possible free models. -/
theorem rawMoment_eq_universal {k : ℕ} (x : Fin k→R4) (P : Fin k→Raw) :
    rawMoment x P=rawMomentML x P := by
  classical
  simp [rawMoment, rawMomentML, dfinsuppMoment, coefficients, monoidAlgebraCoeffLinear,
    finsuppLequivDFinsupp, MultilinearMap.compLinearMap_apply,
    MultilinearMap.fromDFinsuppEquiv_apply, MultilinearMap.mkPiRing_apply]

end
end ChargeCalibration


namespace ChargeCalibration
open LatticeGap GoT
open LinearJets.RadialGaussian XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2ChargeOrientation
open scoped BigOperators Matrix
noncomputable section

theorem oldCinv_eq_charge_inverse :
    (fun a b => oldCinv a b) = -chargeSpin := by
  funext a b
  rw [chargeSpin_literal]
  fin_cases a <;> fin_cases b <;> norm_num [oldCinv,Matrix.neg_apply]

theorem oldCoords_normSq (z : E4) : normSq (oldCoords z)=‖z‖^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  unfold normSq oldCoords
  simpa [Real.norm_eq_abs,sq_abs,pow_two] using
    (Equiv.sum_comp (Equiv.addRight (1:Fin 4)) (fun μ=>z μ*z μ))

/-- Actual old plus-to-minus block equals the merged calibration's
crossPair, with precisely the cyclic physical axis map μ→μ+1.
The sign of chargeSpin is literal old C, not target C. -/
theorem old_spinor_cross (z : E4) (a b : Fin 2) :
    spinorKernel (![0,1] a) (![2,3] b) (oldCoords z) =
      crossPair (1/Real.pi^2) z a b := by
  unfold spinorKernel crossPair numerator
  rw [oldCoords_normSq]
  have h : oldCinv = -chargeSpin := oldCinv_eq_charge_inverse
  rw [h]
  simp only [κ,oldCoords,literalT,Matrix.smul_apply,Matrix.sum_apply,
    smul_eq_mul,Matrix.mul_apply]
  have he : (∑ μ : Fin 4, ∑ γ : Fin 4,
      (z (μ+1):ℂ) * gammaSpin μ (![0,1] a) γ * (-chargeSpin) γ (![2,3] b)) =
     ∑ μ : Fin 4, (z μ:ℂ) * ∑ γ : Fin 4,
       gammaSpin (μ-1) (![0,1] a) γ * (-chargeSpin) γ (![2,3] b) := by
    rw [← Equiv.sum_comp (Equiv.subRight (1:Fin 4))]
    apply Finset.sum_congr rfl
    intro μ _
    simp [← Finset.mul_sum,mul_assoc]
  rw [he]
  by_cases hz : z=0
  · subst z
    simp
  have hn : (‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [zpow_neg _ (2:ℤ)]
  norm_num at *
  field_simp

theorem oldCoords_sub (x y : E4) : oldCoords (x-y)=oldCoords x-oldCoords y := by
  funext μ
  rfl

/-- The literal four odd words, summed over both colors, are
the collaborator's exact bilinearPair at physical difference x−y. -/
theorem old_bilinear_pair (x y : E4) :
    (∑ c : Fin 3, ∑ d : Fin 3,
      wickRec (![oldCoords x,oldCoords y]) 4
        [oldGluinoTag 0 0 c,oldGluinoTag 0 1 c,oldGluinoTag 1 2 d,oldGluinoTag 1 3 d]) =
      bilinearPair (crossPair (1/Real.pi^2) (x-y)) := by
  rw [old_pair_color_sum]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← oldCoords_sub]
  have h02 := old_spinor_cross (x-y) 0 0
  have h03 := old_spinor_cross (x-y) 0 1
  have h12 := old_spinor_cross (x-y) 1 0
  have h13 := old_spinor_cross (x-y) 1 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h02 h03 h12 h13
  rw [h02,h03,h12,h13,bilinearPair,Fin.sum_univ_three]
  ring

end
end ChargeCalibration


namespace ChargeCalibration
open LatticeGap GoT LinearJets.RadialGaussian
open scoped BigOperators
noncomputable section

def pairMonoid (α β : Fin 4) (c : Fin 3) : FreeMonoid Factor :=
  FreeMonoid.ofList [(.gluino [] α,c),(.gluino [] β,c)]

theorem rawB_basis_sum (α β : Fin 4) :
    rawB α β=∑ c : Fin 3, LinearJets.RadialGaussian.basisRaw (pairMonoid α β c) := by
  unfold rawB colorDotRaw
  apply Finset.sum_congr rfl
  intro c _
  unfold LinearJets.RadialGaussian.basisRaw pairMonoid
  simp [word, FreeMonoid.ofList_cons, map_mul, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

/-- Exact monoid-basis read of universal point Wick polynomial. -/
theorem rawMoment_basis {k : ℕ} (x : Fin k→R4) (w : Fin k→FreeMonoid Factor) :
    rawMomentML x (fun i=>LinearJets.RadialGaussian.basisRaw (w i)) = wickWord x w := by
  rw [rawMomentML, MultilinearMap.compLinearMap_apply]
  have harg : (fun i => coefficients (LinearJets.RadialGaussian.basisRaw (w i))) =
      (fun i => DFinsupp.single (β := fun _ : FreeMonoid Factor => ℂ) (w i) (1 : ℂ)) :=
    funext fun i => coefficient_basisRaw (w i)
  rw [harg, dfinsuppMoment]
  simp only [MultilinearMap.fromDFinsuppEquiv_single, MultilinearMap.mkPiRing_apply,
    Finset.prod_const_one, smul_eq_mul, one_mul]

/-- Bilinear expansion of the actual raw polynomial via its own
multilinear map, not a guessed Wick coefficient. -/
theorem rawMoment_pair_sum (x : Fin 2→R4) (α β γ δ : Fin 4) :
    rawMoment x ![rawB α β,rawB γ δ] =
      ∑ c : Fin 3, ∑ d : Fin 3,
       wickWord x ![pairMonoid α β c,pairMonoid γ δ d] := by
  rw [rawMoment_eq_universal,rawB_basis_sum,rawB_basis_sum]
  have e (P Q : Raw) :
      (![P,Q] : Fin 2→Raw) =
       Function.update (![0,Q]:Fin 2→Raw) 0 P := by
    funext i
    fin_cases i <;> simp
  rw [e]
  rw [(rawMomentML x).map_update_sum]
  apply Finset.sum_congr rfl
  intro c _
  have eq (P Q : Raw) : (![P,Q] : Fin 2→Raw) =
      Function.update (![P,0]:Fin 2→Raw) 1 Q := by
    funext i
    fin_cases i <;> simp
  rw [← e,eq]
  rw [(rawMomentML x).map_update_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [← eq]
  have hvec :
      (![LinearJets.RadialGaussian.basisRaw (pairMonoid α β c),
         LinearJets.RadialGaussian.basisRaw (pairMonoid γ δ d)] : Fin 2 → Raw) =
      fun i => LinearJets.RadialGaussian.basisRaw (![pairMonoid α β c, pairMonoid γ δ d] i) := by
    funext i
    fin_cases i <;> rfl
  rw [hvec]
  exact rawMoment_basis x ![pairMonoid α β c, pairMonoid γ δ d]

theorem actual_free_B12_point (x y : E4) :
    pointRaw (![x,y]) (![rawB 0 1,rawB 2 3]) =
      bilinearPair (crossPair (1/Real.pi^2) (x-y)) := by
  unfold pointRaw
  have h (i : Fin 2) : LinearJets.RadialRaw.expand (![rawB 0 1,rawB 2 3] i)=
      ![rawB 0 1,rawB 2 3] i := by
    fin_cases i <;> exact radial_expand_rawB _ _
  have hx : (fun i : Fin 2 => oldCoords (![x, y] i)) = ![oldCoords x, oldCoords y] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [h]
  rw [hx, rawMoment_pair_sum]
  rw [← old_bilinear_pair x y]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  simp only [wickWord, pairMonoid, oldGluinoTag, List.ofFn_succ, List.ofFn_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, FreeMonoid.toList_ofList,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  rfl

end
end ChargeCalibration

