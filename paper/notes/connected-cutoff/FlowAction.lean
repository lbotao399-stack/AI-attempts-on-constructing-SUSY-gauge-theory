import Fourth
import FaceMask
import HardAction
import YM.Extra.WILSON_STARTUP.Design
import YM.CF.Reef.Pole

/-! The bare gauge factor of Paper.Flow in real trace coordinates.
The two right hand sides below unfold ren and basicP of YM.CF.Vale.Bob.
No assertion about the occupied vector is used. -/
namespace Paper.ConnectedCutoff
open YM YM.CF YM.WilsonStartup YM.Wilson
open scoped ContDiff
noncomputable section
variable {N : ℕ+}

def flowAction (B : RG.Clip) (z : ℝ) : ℝ :=
  let x := 1 - z/2
  x - (1-B.direct) * (x^3 * (4-x)/8)

theorem flowAction_smooth (B : RG.Clip) : ContDiff ℝ ∞ (flowAction B) := by
  unfold flowAction
  fun_prop

theorem surplus_bound (u : SU.E) :
    0 ≤ surplus u ∧ surplus u ≤ SU.group.chord u ^ 6 / 16 := by
  obtain ⟨h1,h2⟩ := SU.group.price_range u
  rw [su2_surplus, show SU.group.chord u ^ 6 = (SU.group.chord u ^ 2) ^ 3 by ring,SU.group.chord_price]
  constructor
  · exact div_nonneg (mul_nonneg (pow_nonneg h1 _) (by linarith)) (by norm_num)
  · nlinarith only [pow_nonneg h1 4]

abbrev bareRen (B : RG.Clip) (U : Config SU.group N) :=
  energy U - ∑ i : YM.Pressure.Cell N, Design.bulk B * WilsonStartup.residual SU.group i U

def bareGauge (B : RG.Clip) (U : Config SU.group N) :=
  (bareRen B U + bareRen B (Reef.echo U))/2

theorem bare_conjugate (B : RG.Clip) (U : Config SU.group N) :
    bareRen B (Reef.echo U) = bareRen B U := by
  simp only [bareRen,energy,WilsonStartup.residual,su2_surplus,YM.Lattice.faceValue,Reef.echo_t,Reef.cold]

theorem bare_sum (B : RG.Clip) (U : GaugeField N) :
    bareGauge B (portLinks U) =
    ∑ p : YM.Lattice.Face (ZMod N.val),
      flowAction B (Matrix.trace (plaquette U p.1 p.2.val.1 p.2.val.2).val).re := by
  rw [bareGauge,bare_conjugate,add_self_div_two]
  unfold bareRen energy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [WilsonStartup.residual,su2_surplus,port_face,port_price]
  rfl

private theorem weight_faces (c : SU2 → ℝ) (U : GaugeField N) :
    wilsonWeight 0 c U = ∏ p : YM.Lattice.Face (ZMod N.val),
      c (plaquette U p.1 p.2.val.1 p.2.val.2) := by
  rw [wilsonWeight,Fintype.prod_prod_type,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp only [zero_div,zero_mul,Real.exp_zero,one_mul]
  rw [← Finset.prod_filter]
  exact Finset.prod_subtype (p := fun z : Fin 4 × Fin 4 => z.1 < z.2) _
    (fun z => by simp) (fun z => c (plaquette U x z.1 z.2))

/-- The volume constant is included. Both sides vanish on forbidden fields. -/
theorem bare_weight (B : RG.Clip) (b t : ℝ) (U : GaugeField (N*2)) :
    wilsonWeight 0 (actionCutoff t b (flowAction B)) U =
      if ∀ p, SU.group.chord (YM.Lattice.faceValue (portLinks U) p) ≤ t
      then Real.exp (-(b * bareGauge B (portLinks U))) else 0 := by
  rw [weight_faces]
  split_ifs with h
  · rw [bare_sum,← neg_mul,Finset.mul_sum,Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ => ?_
    have ht := h p
    rw [port_face_chord] at ht
    exact if_pos ht
  · obtain ⟨p,hp⟩ := not_forall.mp h
    rw [port_face_chord] at hp
    exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)

end
end Paper.ConnectedCutoff
