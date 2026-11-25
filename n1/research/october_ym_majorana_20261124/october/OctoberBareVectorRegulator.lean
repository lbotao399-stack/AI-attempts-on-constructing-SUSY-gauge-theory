-- SPDX-License-Identifier: Apache-2.0
import YM.Next.STATIONARY.OneLoop.Bubbles
import OctoberBareComplex

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Function Finset YM YM.Lattice YM.RG YM.Exterior YM.Precision YM.Wilson YM.Bloch YM.Laurent
  YM.Stationary YM.Stationary.Audience Matrix
open scoped BigOperators Matrix

set_option maxHeartbeats 600000 in
private theorem dash_component (G : Gauge) (A : CompM (Foot G) (Foot G))
    (k i j : Axis) (u v : G.ColorIndex) :
    ((dasher G k)ᵀ*A*dasher G k) (coord i,u) (coord j,v) =
      if i=k ∧ j=k then A (vac,u) (vac,v) else 0 := by
  classical
  letI : Unique (TypeFace 0) := ⟨⟨vac⟩,vac_only⟩
  have axis (a b : Axis) : coord a=coord b ↔ a=b := axisEquiv.injective.eq_iff
  by_cases hi : i=k <;> by_cases hj : j=k <;>
    simp [Matrix.mul_apply,Matrix.transpose_apply,dasher,Fintype.sum_prod_type,axis,hi,hj,
      mul_ite,ite_mul,eq_comm]
  · rfl
  · simp only [Ne.symm hj,false_and,if_false,Finset.sum_const_zero]
  · simp only [Ne.symm hi,false_and,if_false,Finset.sum_const_zero]
  · simp only [Ne.symm hj,false_and,if_false,Finset.sum_const_zero]

/-- The regulated vector film is the four-axis diagonal of the ghost regulator for
    each of the three source Film entries, at arbitrary complex routing momenta. -/
theorem granite_axis_diagonal (G : Gauge) (μ : ℝ) (i j : Axis) (u v : G.ColorIndex)
    (b c : Fslot G) (p q r : Momentum) :
    (graniteF G μ).tab r (coord i,u) (coord j,v) =
        (if i=j then (chisel G μ).tab r (vac,u) (vac,v) else 0) ∧
    (graniteF G μ).spot b p r (coord i,u) (coord j,v) =
        (if i=j then (chisel G μ).spot b p r (vac,u) (vac,v) else 0) ∧
    (graniteF G μ).arch b c p q r (coord i,u) (coord j,v) =
        (if i=j then (chisel G μ).arch b c p q r (vac,u) (vac,v) else 0) := by
  have four : List.finRange 4=[0,1,2,3] := by decide
  have tabs (h : Axis) (x : Momentum) : (stony G μ h).tab x =
      (dasher G h)ᵀ*(chisel G μ).tab x*dasher G h := rfl
  have spot (h : Axis) : (stony G μ h).spot b p r =
      (dasher G h)ᵀ*(chisel G μ).spot b p r*dasher G h := by
    simp [stony,Film.rear,Film.cardF,Film.pay]
  have arch (h : Axis) : (stony G μ h).arch b c p q r =
      (dasher G h)ᵀ*(chisel G μ).arch b c p q r*dasher G h := by
    simp [stony,Film.rear,Film.cardF,Film.pay]
  have combine (A : CompM (Foot G) (Foot G)) :
      ((if i=0 ∧ j=0 then A (vac,u) (vac,v) else 0)+
       ((if i=1 ∧ j=1 then A (vac,u) (vac,v) else 0)+
       ((if i=2 ∧ j=2 then A (vac,u) (vac,v) else 0)+
        (if i=3 ∧ j=3 then A (vac,u) (vac,v) else 0)))) =
      (if i=j then A (vac,u) (vac,v) else 0) := by
    fin_cases i <;> fin_cases j <;> simp (config := { decide := true })
  simp only [graniteF,four,chore,Film.plus,Film.cardF,Pi.add_apply,add_zero,
    tabs,spot,arch,Matrix.add_apply,dash_component,combine,and_self]

private theorem trace_axes (G : Gauge) (V : CompM (Fslot G) (Fslot G))
    (Q : CompM (Foot G) (Foot G)) (h : ∀ i u, V (coord i,u) (coord i,u)=Q (vac,u) (vac,u)) :
    trace V=4*trace Q := by
  classical
  letI : Unique (TypeFace 0) := ⟨⟨vac⟩,vac_only⟩
  change (∑ x : Fslot G, V x x)=4*(∑ y : Foot G,Q y y)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← Equiv.sum_comp axisEquiv]
  simp [h,vac_only]

/-- The two regulated tadpole insertions differ only by the four vector directions
    when the bare vacuum inverses take their common source symbol. -/
theorem four_regulator_tadpoles {G : Gauge} {H : Jar G} {σ A μ : ℝ}
    (hσ : 0<σ) (fees : H.fees σ A) (bare : H.grey) (hμ : 0<μ) (small : μ≤1)
    (b c : Fslot G) (p q k : Momentum) (realK : star k=k) :
    trace (((massif G μ H.cast).tab k)⁻¹ * (graniteF G μ).arch b c p q k) =
      4*trace (((coring G μ).tab k)⁻¹ * (chisel G μ).arch b c p q k) := by
  obtain ⟨V,Q⟩ := bare_final_symbols hσ fees bare hμ small
    (YM.Work.F07.realStrip _ (lt_min hσ (by positivity)) realK)
  have nonzero : throne μ k≠0 :=
    norm_pos_iff.mp ((mul_pos (by norm_num) (peb_pos k hμ)).trans_le (throne_pays realK hμ))
  rw [V,Q,inverse_stamp _ nonzero,inverse_stamp _ nonzero,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.one_mul,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  rw [trace_axes G _ _ (fun i u => by simpa using
    (granite_axis_diagonal G μ i i u u b c p q k).2.2)]
  ring

/-- After the determinant weights, one half of the scalar regulator tadpole remains. -/
theorem bare_weighted_tadpoles {G : Gauge} {H : Jar G} {σ A μ : ℝ}
    (hσ : 0<σ) (fees : H.fees σ A) (bare : H.grey) (hμ : 0<μ) (small : μ≤1)
    (b c : Fslot G) (p q k : Momentum) (realK : star k=k) :
    let V := ((massif G μ H.cast).tab k)⁻¹
    let Q := ((coring G μ).tab k)⁻¹
    (1/4:ℂ)*trace (V*(massif G μ H.cast).arch b c p q k) -
      (1/2:ℂ)*trace (Q*(coring G μ).arch b c p q k) =
      (1/4:ℂ)*trace (V*(granary G H.cast).arch b c p q k) -
      (1/2:ℂ)*trace (Q*(quarry G).arch b c p q k) +
      (1/2:ℂ)*trace (Q*(chisel G μ).arch b c p q k) := by
  intro V Q
  have reg := four_regulator_tadpoles hσ fees bare hμ small b c p q k realK
  change trace (V*(graniteF G μ).arch b c p q k) = 4*trace (Q*(chisel G μ).arch b c p q k) at reg
  change (1/4:ℂ)*trace (V*((granary G H.cast).arch b c p q k+(graniteF G μ).arch b c p q k)) -
    (1/2:ℂ)*trace (Q*((quarry G).arch b c p q k+(chisel G μ).arch b c p q k)) = _
  simp only [Matrix.mul_add,trace_add,reg]
  ring

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.granite_axis_diagonal
#print axioms OctoberRecovery.Stationary.four_regulator_tadpoles
#print axioms OctoberRecovery.Stationary.bare_weighted_tadpoles
