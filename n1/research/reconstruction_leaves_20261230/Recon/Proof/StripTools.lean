import Recon.Stmt.PoincareParts
import Recon.Compose.Moves
import Recon.Proof.Slab

/-! # The nodes `UnitaryOfGram`, `StripMem` and `GraphClosed`: tools from functional analysis for the frames -/

noncomputable section

open scoped InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex

namespace Recon

/-! ## Equal Gram matrices -/

section
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem gram_norm {x y : ι → H} (h : ∀ i j, ⟪x i, x j⟫_ℂ = ⟪y i, y j⟫_ℂ) (c : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ x c‖ = ‖Finsupp.linearCombination ℂ y c‖ := by
  have e (z : ι → H) : ⟪Finsupp.linearCombination ℂ z c, Finsupp.linearCombination ℂ z c⟫_ℂ =
      ∑ i ∈ c.support, ∑ j ∈ c.support, c i * (conj (c j) * ⟪z j, z i⟫_ℂ) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
  have k : ⟪Finsupp.linearCombination ℂ x c, Finsupp.linearCombination ℂ x c⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ y c, Finsupp.linearCombination ℂ y c⟫_ℂ := by
    rw [e, e]; simp only [h]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at k
  have k' : ‖Finsupp.linearCombination ℂ x c‖ ^ 2 = ‖Finsupp.linearCombination ℂ y c‖ ^ 2 := by exact_mod_cast k
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp k'

end

/-- **The node `UnitaryOfGram`.** -/
theorem unitaryOfGram : UnitaryOfGram := by
  intro H _ _ _ ι x y dx dy h
  let X := Finsupp.linearCombination ℂ x
  let Y := Finsupp.linearCombination ℂ y
  have dX : Dense (LinearMap.range X : Set H) := by rwa [Finsupp.range_linearCombination]
  have dY : Dense (LinearMap.range Y : Set H) := by rwa [Finsupp.range_linearCombination]
  obtain ⟨g, eg, -⟩ := exists_extend X dX Y zero_le_one fun c => by rw [one_mul]; exact (gram_norm h c).ge
  obtain ⟨k, ek, -⟩ := exists_extend Y dY X zero_le_one fun c => by rw [one_mul]; exact (gram_norm h c).le
  have rX : DenseRange X := by simpa [DenseRange] using dX
  have rY : DenseRange Y := by simpa [DenseRange] using dY
  have kg (v) : k (g v) = v :=
    isClosed_property rX (p := fun v => k (g v) = v) (isClosed_eq (by fun_prop) continuous_id) (fun c => by simp only [eg, ek]) v
  have gk (v) : g (k v) = v :=
    isClosed_property rY (p := fun v => g (k v) = v) (isClosed_eq (by fun_prop) continuous_id) (fun c => by simp only [ek, eg]) v
  have ng (v) : ‖g v‖ = ‖v‖ :=
    isClosed_property rX (p := fun v => ‖g v‖ = ‖v‖) (isClosed_eq (by fun_prop) (by fun_prop))
      (fun c => (congrArg _ (eg c)).trans (gram_norm h c).symm) v
  refine ⟨⟨LinearEquiv.ofLinear g.toLinearMap k.toLinearMap (LinearMap.ext gk) (LinearMap.ext kg), ng⟩, fun i => ?_⟩
  have := eg (.single i 1)
  simpa [X, Y] using this

/-! ## Holomorphic functions with values in a closed subspace -/

/-- **The node `StripMem`.** The functionals that are zero on the subspace separate the other points from it. -/
theorem stripMem : StripMem := by
  intro E _ _ D hD δ δ0 q hq h t
  haveI : IsClosed (D : Set E) := hD
  let Q : E →L[ℂ] E ⧸ D := D.mkQ.mkContinuous 1 fun x => by rw [one_mul]; exact Submodule.Quotient.norm_mk_le D x
  rw [← Submodule.Quotient.mk_eq_zero]
  refine NormedSpace.eq_zero_of_forall_dual_eq_zero ℂ fun f => ?_
  have := strip_eq δ0 (f := fun z => f (Q (q z))) (g := fun _ => 0) ((f.comp Q).differentiable.comp_differentiableOn hq)
    (differentiableOn_const _) (fun s hs => by
      have : Q (q (s * I)) = 0 := (Submodule.Quotient.mk_eq_zero D).mpr (h s hs)
      simp only [this, map_zero]) t
  exact this

/-! ## The graph of a generator -/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem flow_zero (F : Flow H) (v : H) : F.u 0 v = v := (F.u 0).injective (by rw [← F.add, add_zero])

theorem flow_der (F : Flow H) {x y : H} (h : HasDerivAt (fun t => F.u t x) y 0) (s : ℝ) : HasDerivAt (fun t => F.u t x) (F.u s y) s := by
  have a := (((F.u s).toContinuousLinearEquiv : H →L[ℂ] H).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have b := HasDerivAt.scomp_of_eq (h := fun t => t - s) s a ((hasDerivAt_id s).sub_const s) (sub_self s).symm
  rw [one_smul] at b
  refine b.congr_of_eventuallyEq (.of_forall fun t => ?_)
  change _ = F.u s (F.u (t - s) x)
  rw [← F.add, add_sub_cancel]

end

/-- **The node `GraphClosed`.** The graph consists of the pairs with `u t x - x = ∫₀ᵗ u s y` for all `t`. -/
theorem graphClosed : GraphClosed := by
  intro H _ _ _ F
  have e : {p : H × H | HasDerivAt (fun t => F.u t p.1) p.2 0} = ⋂ t : ℝ, {p | ∫ s in (0 : ℝ)..t, F.u s p.2 = F.u t p.1 - p.1} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    refine ⟨fun h t => ?_, fun h => ?_⟩
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => flow_der F h s) ((F.cont p.2).intervalIntegrable _ _), flow_zero]
    · have d := ((F.cont p.2).integral_hasStrictDerivAt 0 0).hasDerivAt.add_const p.1
      rw [flow_zero] at d
      refine d.congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp only [h t, sub_add_cancel]
  rw [e]
  refine isClosed_iInter fun t => isClosed_eq ?_ (by fun_prop)
  let L : H →ₗ[ℝ] H :=
    { toFun := fun y => ∫ s in (0 : ℝ)..t, F.u s y
      map_add' := fun y z => by
        simp only [map_add]
        exact intervalIntegral.integral_add ((F.cont y).intervalIntegrable _ _) ((F.cont z).intervalIntegrable _ _)
      map_smul' := fun c y => by
        rw [RingHom.id_apply, ← intervalIntegral.integral_smul]
        exact intervalIntegral.integral_congr fun s _ => ((F.u s).toLinearEquiv.toLinearMap.restrictScalars ℝ).map_smul c y }
  have cL : Continuous L := (L.mkContinuous |t| fun y => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (f := fun s => F.u s y) (C := ‖y‖) fun s _ =>
      ((F.u s).norm_map y).le
    rw [sub_zero, mul_comm] at this
    exact this).continuous
  exact cL.comp continuous_snd

example : UnitaryOfGram := unitaryOfGram
example : StripMem := stripMem
example : GraphClosed := graphClosed

end Recon
