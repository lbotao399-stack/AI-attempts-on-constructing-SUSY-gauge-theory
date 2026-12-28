import LocalBounds.SiteMoves
import XuGap.WeakVariation
import XuGap.TensorDistance

/-!
# Equality of translations from equality of the four generators
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)

theorem back_vector (same : q.physical = Z.fields.susy) (i : Fin 4)
    (v : J.resolution.smooth) (r t : ℝ) :
    HasDerivAt (fun a : ℝ => m.U ((r-a) • Hook.e i) v)
      (Complex.I • (Z.fields.susy.P i (m.move ((r-t) • Hook.e i) v) : H)) t := by
  have b := ((hasDerivAt_id' t).const_sub r).smul_const (Hook.e i)
  have h := (full_derivative g v ((r-t) • Hook.e i)).comp_hasDerivAt t b
  have k : tangent (velocity g v) (Hook.e i) = velocity g v i := by
    rw [tangent_apply]
    simp [Hook.e,Pi.single_apply,ite_smul]
  have S : Z.fields.susy.P i = (g.π i).act := by rw [← same]; rfl
  rw [S,generator_motion g]
  simp only [Function.comp_def,ContinuousLinearMap.comp_apply,neg_smul,one_smul,
    ContinuousLinearMap.coe_restrictScalars',map_neg,k,Compose.velocity,map_smul,
    neg_neg] at h
  exact h

theorem moving_pair (same : q.physical = Z.fields.susy) (i : Fin 4)
    (u v : J.resolution.smooth) (r t : ℝ) :
    HasDerivAt (fun a : ℝ => ⟪J.move (a • XuGap.axis i) u,m.U ((r-a) • Hook.e i) v⟫_ℂ)
      0 t := by
  have h := (Z.move_slope i u t).inner ℂ (back_vector q same i v r t)
  have k := Z.symmetric i (J.translate (t • XuGap.axis i) u) (m.move ((r-t) • Hook.e i) v)
  rw [Z.momentum_shift] at k
  change ⟪J.move (t • XuGap.axis i) (Z.fields.susy.P i u),m.U ((r-t) • Hook.e i) v⟫_ℂ =
    ⟪J.move (t • XuGap.axis i) u,(Z.fields.susy.P i (m.move ((r-t) • Hook.e i) v) : H)⟫_ℂ at k
  simp only [inner_smul_left,inner_smul_right,Complex.conj_I,k,neg_mul,
    neg_add_cancel,add_neg_cancel] at h
  exact h

theorem axis_match (same : q.physical = Z.fields.susy) (i : Fin 4) (r : ℝ) :
    m.U (r • Hook.e i) = J.move (-(r • XuGap.axis i)) := by
  have core (v : J.resolution.smooth) :
      m.U (r • Hook.e i) v = J.move (-(r • XuGap.axis i)) v := by
    apply s.dense.eq_of_inner_left
    intro u
    have h := is_const_of_deriv_eq_zero (fun t => (moving_pair q same i u v r t).differentiableAt)
      (fun t => (moving_pair q same i u v r t).deriv) 0 r
    simp only [sub_zero,sub_self,zero_smul,J.move_zero,m.zero,ContinuousLinearMap.one_apply,
      J.move_inner] at h
    simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ) h
  apply ContinuousLinearMap.ext
  intro v
  apply tendsto_nhds_unique (((m.U (r • Hook.e i)).continuous.tendsto v).comp (s.exhaust v))
  refine (((J.move (-(r • XuGap.axis i))).continuous.tendsto v).comp (s.exhaust v)).congr' ?_
  exact Eventually.of_forall fun n => (core (s.cut.core (Nat.cast_nonneg n) v)).symm

theorem translation_match (same : q.physical = Z.fields.susy) (w : Momentum) :
    m.U (coordinates w) = J.move (-w) := by
  have coord (i : Fin 4) : coordinates (XuGap.axis i) = Hook.e i := by
    funext j
    change XuGap.axis i j = _
    simp [axis_read,Hook.e,Pi.single_apply,eq_comm]
  have h (I : Finset (Fin 4)) :
      m.U (coordinates (∑ i ∈ I, w i • XuGap.axis i)) =
        J.move (-(∑ i ∈ I, w i • XuGap.axis i)) := by
    induction I using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,map_zero,m.zero,neg_zero,J.move_zero]
    | @insert i I hi h =>
      rw [Finset.sum_insert hi,map_add,m.add,map_smul,coord,axis_match q same,h,
        neg_add,J.move_add]
  simpa only [sum_axes] using h Finset.univ

#print axioms XuGap.EnergyUnits.back_vector
#print axioms XuGap.EnergyUnits.moving_pair
#print axioms XuGap.EnergyUnits.axis_match
#print axioms XuGap.EnergyUnits.translation_match
end EnergyUnits
end XuGap
