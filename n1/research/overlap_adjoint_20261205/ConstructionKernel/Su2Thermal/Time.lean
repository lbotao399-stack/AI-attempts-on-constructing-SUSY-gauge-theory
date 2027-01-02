import Su2Thermal.Transport

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TimeData.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}

def timeVector (s : ℤ) : Fin 4 → ℤ := fun d => if d = 3 then s else 0

def timeMove (s : ℤ) : Move n := translate (timeVector s)

def mirrorSlot (i : Slot n) : Slot n := (rsite 3 i.1,i.2.1.rev,i.2.2)

def mirrorSign (i : Slot n) : ℂ :=
  -rsgn 3 i.1 * (if i.2.1 = 0 ∨ i.2.1 = 3 then -1 else 1)

def mirrorRow (n : Shape) : Test (Slot n) →ₛₗ[starRingEnd ℂ] Test (Slot n) :=
  conjugateRow (-mirT 3)

def timeRow (s : ℤ) : Test (Slot n) →ₗ[ℂ] Test (Slot n) := (timeMove s).row

def reflectedLinks (U : Config n) : Config n := rcfg 3 ((timeMove 1).cfg U)

def reflectedRow (n : Shape) : Test (Slot n) →ₛₗ[starRingEnd ℂ] Test (Slot n) :=
  (timeRow 1).comp (mirrorRow n)

def moveSource (r : FixedRegulator) (τ : Move r.geometry.n) (P : SourcePolynomial r) :
    SourcePolynomial r := fun U => ExteriorAlgebra.map τ.row (P (τ.cfg U))

def mirrorSource (r : FixedRegulator) (P : SourcePolynomial r) : SourcePolynomial r :=
  fun U => (liftReverse (mirrorRow r.geometry.n)).action (P (rcfg 3 U))

def timeShift (r : FixedRegulator) (s : ℤ) := moveSource r (timeMove s)

def reflected (r : FixedRegulator) (P : SourcePolynomial r) :=
  timeShift r 1 (mirrorSource r P)

def timePair (r : FixedRegulator) (m : ℝ) (P Q : SourcePolynomial r) :=
  testIntegral r m (reflected r P * Q) Set.univ

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/MirrorRow.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}

theorem mirror_twice (i : Slot n) : mirrorSlot (mirrorSlot i) = i := by
  simp [mirrorSlot,rsite_rsite]

def mirrorEquiv (n : Shape) : Slot n ≃ Slot n :=
  ⟨mirrorSlot,mirrorSlot,mirror_twice,mirror_twice⟩

theorem mirror_entry (i j : Slot n) :
    (-mirT 3 : Op n) i j = if j = mirrorSlot i then mirrorSign i else 0 := by
  rcases i with ⟨x,a,c⟩
  rcases j with ⟨y,b,d⟩
  rw [Matrix.neg_apply,mirT,siteMat_left]
  simp only [liftSpin,rslot,gamma_three,mirrorSign,mirrorSlot,Prod.mk.injEq]
  by_cases hx : rsite 3 x = y
  · subst y
    by_cases hc : c = d
    · subst d
      by_cases h : b = a.rev <;> by_cases h' : a = 0 ∨ a = 3 <;> simp [h,h']
    · simp [hc,Ne.symm hc]
  · simp [hx,Ne.symm hx]

theorem mirror_at (v : Test (Slot n)) (i : Slot n) :
    mirrorRow n v (mirrorSlot i) = star (v i) * mirrorSign i := by
  change ((fun j => star (v j)) ᵥ* (-mirT 3 : Op n)) (mirrorSlot i) = _
  have he : ∀ j, mirrorSlot i = mirrorSlot j ↔ i = j :=
    fun j => (mirrorEquiv n).injective.eq_iff
  simp only [Matrix.vecMul,dotProduct,mirror_entry,he,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem mirror_sign_star (i : Slot n) : star (mirrorSign i) = mirrorSign i := by
  simp only [mirrorSign,star_mul',star_neg,rsgn_star]
  split <;> simp

theorem mirror_square (i : Slot n) : mirrorSign i * mirrorSign i = 1 := by
  unfold mirrorSign
  rw [mul_mul_mul_comm,neg_mul_neg,rsgn_sq,one_mul]
  split <;> simp

theorem sign_fixed (i : Slot n) : mirrorSign (mirrorSlot i) = mirrorSign i := by
  simp only [mirrorSign,mirrorSlot,rsgn_rsite]
  have h : ∀ a : Fin 4, (a.rev = 0 ∨ a.rev = 3) ↔ (a = 0 ∨ a = 3) := by decide
  simp only [h]

theorem mirror_row_sq (v : Test (Slot n)) : mirrorRow n (mirrorRow n v) = v := by
  funext i
  have h := mirror_at (mirrorRow n v) (mirrorSlot i)
  rw [mirror_twice,mirror_at,star_mul',star_star,mirror_sign_star,sign_fixed,
    mul_assoc,mirror_square,mul_one] at h
  exact h

theorem mirror_length (v : Test (Slot n)) : len (mirrorRow n v) = len v := by
  have e : len (mirrorRow n v) ^ 2 = len v ^ 2 := by
    rw [len_sq,len_sq,← Equiv.sum_comp (mirrorEquiv n) (fun i => ‖mirrorRow n v i‖^2)]
    apply Finset.sum_congr rfl
    intro i _
    change ‖mirrorRow n v (mirrorSlot i)‖^2 = _
    rw [mirror_at,norm_mul,norm_star,mul_pow,sq ‖mirrorSign _‖,← norm_mul,
      mirror_square,norm_one,mul_one]
  nlinarith [len_nonneg v,len_nonneg (mirrorRow n v)]

theorem mirror_continuous : Continuous (mirrorRow n) := by
  apply continuous_pi
  intro i
  obtain ⟨j,rfl⟩ := (mirrorEquiv n).surjective i
  change Continuous (fun v => mirrorRow n v (mirrorSlot j))
  simp only [mirror_at]
  exact (continuous_apply j).star.mul continuous_const

theorem rcfg_continuous (d : Fin 4) : Continuous (rcfg (n:=n) d) := by
  apply continuous_pi
  intro l
  unfold rcfg
  by_cases hl : l.2 = d
  · simp only [hl,if_true]; exact (continuous_apply _).inv
  · simp only [hl,if_false]; exact continuous_apply _

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TimeSigns.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
namespace Torus

theorem time_sgn (s : ℤ) (x : Site n) :
    (timeMove s).sgn x = turnSign n.time s (coord x 3) := by
  rw [timeMove,translate_sgn,Finset.prod_eq_single_of_mem (3 : Fin 4) (Finset.mem_univ _)]
  · simp [timeVector]; rfl
  · intro i _ hi
    simp only [timeVector,if_neg hi,turn_zero]

theorem time_site (s : ℤ) (x : Site n) :
    (timeMove s).site x = (x.1,x.2.1,x.2.2.1,x.2.2.2 + cls n.time s) := by
  apply site_ext
  intro i
  change coord (shiftSite (timeVector s) x) i = _
  rw [coord_shift]
  fin_cases i <;> simp [timeVector,coord,cls_zero]; rfl

end Torus
end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TimeGroup.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
open ActualMicroscopicRowsU01

theorem time_slot (s : ℤ) (i : Slot n) :
    (timeMove s).slot i = ((timeMove s).site i.1,i.2) := rfl

theorem time_add_site (s t : ℤ) (x : Site n) :
    (timeMove (s+t)).site x = (timeMove s).site ((timeMove t).site x) := by
  simp only [time_site,cls_add]
  congr 3
  abel

theorem time_add_slot (s t : ℤ) (i : Slot n) :
    (timeMove (s+t)).slot i = (timeMove s).slot ((timeMove t).slot i) := by
  simp only [time_slot,time_add_site]

theorem time_zero_slot (i : Slot n) : (timeMove 0).slot i = i := by
  simp [time_slot,time_site,cls_zero]

theorem time_period_slot (i : Slot n) : (timeMove (n.time:ℤ)).slot i = i := by
  simp [time_slot,time_site,cls_period]

theorem time_sgn_add (s t : ℤ) (x : Site n) : (timeMove (s+t)).sgn x =
    (timeMove t).sgn x * (timeMove s).sgn ((timeMove t).site x) := by
  rw [add_comm s t,time_sgn,turn_add,time_sgn,time_sgn,time_site]
  rfl

theorem time_row_add (s t : ℤ) (v : Test (Slot n)) :
    timeRow s (timeRow t v) = timeRow (s+t) v := by
  funext j
  obtain ⟨i,rfl⟩ := (timeMove (n:=n) (s+t)).slot.surjective j
  rw [timeRow,timeRow,timeRow,(timeMove (s+t)).row_at,time_add_slot,
    (timeMove s).row_at,(timeMove t).row_at,time_sgn_add,mul_assoc]
  rfl

theorem time_row_zero (v : Test (Slot n)) : timeRow 0 v = v := by
  funext i
  simpa only [timeRow,time_zero_slot,time_sgn,turn_zero,mul_one] using (timeMove 0).row_at v i

theorem time_row_period (v : Test (Slot n)) : timeRow (n.time:ℤ) v = -v := by
  funext i
  simpa only [timeRow,time_period_slot,time_sgn,turn_period,mul_neg_one,Pi.neg_apply]
    using (timeMove (n.time:ℤ)).row_at v i

theorem time_cfg_add (s t : ℤ) (U : Config n) :
    (timeMove t).cfg ((timeMove s).cfg U) = (timeMove (s+t)).cfg U := by
  funext l
  simp only [Move.cfg,time_add_site]

theorem time_cfg_zero (U : Config n) : (timeMove 0).cfg U = U := by
  funext l
  simp [Move.cfg,time_site,cls_zero]

theorem time_cfg_period (U : Config n) : (timeMove (n.time:ℤ)).cfg U = U := by
  funext l
  simp [Move.cfg,time_site,cls_period]

theorem mirror_time_site (s : ℤ) (x : Site n) :
    rsite 3 ((timeMove s).site x) = (timeMove (-s)).site (rsite 3 x) := by
  simp [rsite,time_site,cls_neg,neg_add,add_comm]

theorem mirror_time_slot (s : ℤ) (i : Slot n) :
    mirrorSlot ((timeMove s).slot i) = (timeMove (-s)).slot (mirrorSlot i) := by
  simp only [time_slot,mirrorSlot,mirror_time_site]

theorem mirror_time_sign (s : ℤ) (i : Slot n) :
    (timeMove s).sgn i.1 * mirrorSign ((timeMove s).slot i) =
      mirrorSign i * (timeMove (-s)).sgn (mirrorSlot i).1 := by
  have h := turn_mirror s i.1.2.2.2
  have hc (x : Site n) : coord x 3 = x.2.2.2 := rfl
  have hr (x : Site n) : (rsite 3 x).2.2.2 = -x.2.2.2 := rfl
  simp only [time_slot,mirrorSlot,mirrorSign,time_sgn,time_site,rsgn,hc,hr]
  linear_combination -(if i.2.1 = 0 ∨ i.2.1 = 3 then (-1:ℂ) else 1) * h

theorem mirror_time_row (s : ℤ) (v : Test (Slot n)) :
    mirrorRow n (timeRow s v) = timeRow (-s) (mirrorRow n v) := by
  funext j
  obtain ⟨z,rfl⟩ := (mirrorEquiv n).surjective j
  obtain ⟨i,rfl⟩ := (timeMove (n:=n) s).slot.surjective z
  change mirrorRow n (timeRow s v) (mirrorSlot ((timeMove s).slot i)) =
    timeRow (-s) (mirrorRow n v) (mirrorSlot ((timeMove s).slot i))
  rw [mirror_at,timeRow,(timeMove s).row_at,star_mul',Move.sgn_star,mirror_time_slot,
    timeRow,Move.row_at,mirror_at,mul_assoc,mirror_time_sign,mul_assoc]

theorem mirror_time_cfg (s : ℤ) (U : Config n) :
    (timeMove s).cfg (rcfg 3 U) = rcfg 3 ((timeMove (-s)).cfg U) := by
  funext l
  simp only [Move.cfg,rcfg,mirror_time_site,Move.back]

theorem reflected_links_read (U : Config n) (x : Site n) (d : Fin 4) :
    reflectedLinks U (x,d) =
      if d = 3 then (U (rsite 3 x,3))⁻¹ else U (advance (rsite 3 x) 3,d) := by
  have he (y : Site n) : (timeMove 1).site y = advance y 3 := by
    rw [time_site,cls_one]
    rfl
  simp only [reflectedLinks,rcfg,Move.cfg,he,advance_retreat]

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TimePresent.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
variable (τ : Move r.geometry.n)

theorem source_move_word (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
    moveSource r τ (insertion r c f) =
      insertion r (c ∘ τ.cfg) (fun U j => τ.row (f (τ.cfg U) j)) := by
  funext U
  simp only [moveSource,insertion,map_smul,lift_blade,Function.comp_apply]

theorem source_mirror_word (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
    mirrorSource r (insertion r c f) =
      insertion r (fun U => star (c (rcfg 3 U)))
        (fun U j => mirrorRow r.geometry.n (f (rcfg 3 U) j.rev)) := by
  funext U
  simp only [mirrorSource,insertion,map_smulₛₗ,starRingEnd_apply,lift_reverse_blade]

theorem source_reflected_word (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
    reflected r (insertion r c f) =
      insertion r (fun U => star (c (reflectedLinks U)))
        (fun U j => reflectedRow r.geometry.n (f (reflectedLinks U) j.rev)) := by
  rw [reflected,timeShift,source_mirror_word,source_move_word]
  rfl

theorem move_agree (h : sameSource r P Q) : sameSource r (moveSource r τ P) (moveSource r τ Q) :=
  fun U hu => congrArg (ExteriorAlgebra.map τ.row) (h _ (by rw [τ.density_cfg]; exact hu))

theorem mirror_agree (h : sameSource r P Q) : sameSource r (mirrorSource r P) (mirrorSource r Q) :=
  fun U hu => congrArg (liftReverse (mirrorRow r.geometry.n)).action
    (h _ (by rw [density_rcfg]; exact hu))

theorem move_presentation (h : Presentation r μ P s) : Presentation r μ (moveSource r τ P) s := by
  induction h with
  | zero => rw [show moveSource r τ 0 = 0 by funext; simp [moveSource]]; exact .zero
  | agree h _ ih => exact ih.agree (move_agree τ h)
  | add _ _ h g => exact (h.add g).agree fun U _ => by simp [moveSource]
  | word c f C L hc hf hC hL bc bf =>
    rw [source_move_word]
    refine .word _ _ C L (hc.comp τ.continuous_cfg.measurable) ?_ hC hL ?_ ?_
    · exact measurable_pi_iff.mpr fun i => τ.continuous_row.measurable.comp
        ((measurable_pi_iff.mp hf i).comp τ.continuous_cfg.measurable)
    · exact fun U hu => bc _ (by rw [τ.density_cfg]; exact hu)
    · intro U hu i
      rw [τ.row_length]
      exact bf _ (by rw [τ.density_cfg]; exact hu) i

theorem mirror_presentation (h : Presentation r μ P s) : Presentation r μ (mirrorSource r P) s := by
  induction h with
  | zero => rw [show mirrorSource r 0 = 0 by funext; simp [mirrorSource]]; exact .zero
  | agree h _ ih => exact ih.agree (mirror_agree h)
  | add _ _ h g => exact (h.add g).agree fun U _ => by simp [mirrorSource]
  | @word k c f C L hc hf hC hL bc bf =>
    rw [source_mirror_word,← Equiv.prod_comp Fin.revPerm (fun j => Real.sqrt μ⁻¹ * L j)]
    refine Presentation.word _ _ C (fun j => L j.rev) ?_ ?_ hC (fun j => hL j.rev) ?_ ?_
    · exact continuous_star.measurable.comp (hc.comp (rcfg_continuous _).measurable)
    · exact measurable_pi_iff.mpr fun i => mirror_continuous.measurable.comp
        ((measurable_pi_iff.mp hf i.rev).comp (rcfg_continuous _).measurable)
    · intro U hu
      rw [norm_star]
      exact bc _ (by rw [density_rcfg]; exact hu)
    · intro U hu i
      rw [mirror_length]
      exact bf _ (by rw [density_rcfg]; exact hu) _

theorem reflected_presentation (h : Presentation r μ P s) : Presentation r μ (reflected r P) s :=
  move_presentation _ (mirror_presentation h)

theorem reflected_mul (r : FixedRegulator) (P Q : SourcePolynomial r) :
    reflected r (P*Q) = reflected r Q * reflected r P := by
  funext U
  simp only [reflected,timeShift,moveSource,mirrorSource,Pi.mul_apply,XuGap.Su2Construction.AntiLift.mul,map_mul]

theorem reflected_smul (r : FixedRegulator) (z : ℂ) (P : SourcePolynomial r) :
    reflected r (z • P) = star z • reflected r P := by
  funext U
  simp only [reflected,timeShift,moveSource,mirrorSource,Pi.smul_apply,map_smulₛₗ,
    starRingEnd_apply,map_smul,RingHom.id_apply]

theorem reflected_add (r : FixedRegulator) (P Q : SourcePolynomial r) :
    reflected r (P+Q) = reflected r P + reflected r Q := by
  funext U
  simp only [reflected,timeShift,moveSource,mirrorSource,Pi.add_apply,map_add]

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TimeAction.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}

theorem exterior_time_add (s t : ℤ) (p : Bra (Slot n)) :
    ExteriorAlgebra.map (timeRow s) (ExteriorAlgebra.map (timeRow t) p) =
      ExteriorAlgebra.map (timeRow (s+t)) p := by
  induction p using ExteriorAlgebra.induction with
  | algebraMap => simp
  | ι => simp only [ExteriorAlgebra.map_apply_ι,time_row_add]
  | mul _ _ ha hb => rw [map_mul,map_mul,map_mul,ha,hb]
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]

theorem exterior_time_zero (p : Bra (Slot n)) :
    ExteriorAlgebra.map (timeRow 0) p = p := by
  induction p using ExteriorAlgebra.induction with
  | algebraMap => simp
  | ι => simp only [ExteriorAlgebra.map_apply_ι,time_row_zero]
  | mul _ _ ha hb => rw [map_mul,ha,hb]
  | add _ _ ha hb => rw [map_add,ha,hb]

theorem time_add (r : FixedRegulator) (s t : ℤ) (P : SourcePolynomial r) :
    timeShift r s (timeShift r t P) = timeShift r (s+t) P := by
  funext U
  simp only [timeShift,moveSource,time_cfg_add]
  exact exterior_time_add s t _

theorem time_zero (r : FixedRegulator) (P : SourcePolynomial r) : timeShift r 0 P = P := by
  funext U
  simp only [timeShift,moveSource,time_cfg_zero]
  exact exterior_time_zero _

theorem time_period (r : FixedRegulator) (c : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
    timeShift r (r.geometry.n.time:ℤ) (insertion r c f) = ((-1:ℂ)^k) • insertion r c f := by
  rw [timeShift,source_move_word]
  funext U
  simp only [insertion,Function.comp_apply,time_cfg_period,Pi.smul_apply]
  have h (v : r.slots → ℂ) : (timeMove (r.geometry.n.time:ℤ)).row v = (-1:ℂ) • v := by
    rw [neg_one_smul]
    exact time_row_period v
  have hh := (ExteriorAlgebra.ιMulti ℂ k (M := Test r.slots)).toMultilinearMap.map_smul_univ
    (fun _ => -1) (f U)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  simp only [h]
  rw [smul_comm ((-1:ℂ)^k)]
  exact congrArg (fun p => c U • p) hh

theorem mirror_square_ext (p : Bra (Slot n)) :
    (liftReverse (mirrorRow n)).action ((liftReverse (mirrorRow n)).action p) = p := by
  refine blade_span p (fun x => (liftReverse (mirrorRow n)).action
    ((liftReverse (mirrorRow n)).action x) = x) ?_ ?_ ?_
  · intro k f
    simp only [lift_reverse_blade,Fin.rev_rev,mirror_row_sq]
  · intro z x hx
    rw [map_smulₛₗ,map_smulₛₗ,starRingEnd_self_apply,hx]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]

theorem mirror_time_ext (s : ℤ) (p : Bra (Slot n)) :
    (liftReverse (mirrorRow n)).action (ExteriorAlgebra.map (timeRow s) p) =
      ExteriorAlgebra.map (timeRow (-s)) ((liftReverse (mirrorRow n)).action p) := by
  refine blade_span p (fun x => (liftReverse (mirrorRow n)).action
    (ExteriorAlgebra.map (timeRow s) x) =
      ExteriorAlgebra.map (timeRow (-s)) ((liftReverse (mirrorRow n)).action x)) ?_ ?_ ?_
  · intro k f
    simp only [lift_reverse_blade,lift_blade,mirror_time_row]
  · intro z x hx
    rw [map_smul,map_smulₛₗ,map_smulₛₗ,map_smul,hx]
  · intro x y hx hy
    rw [map_add,map_add,map_add,map_add,hx,hy]

theorem mirror_time (r : FixedRegulator) (s : ℤ) (P : SourcePolynomial r) :
    mirrorSource r (timeShift r s P) = timeShift r (-s) (mirrorSource r P) := by
  funext U
  simp only [timeShift,moveSource,mirrorSource,mirror_time_cfg]
  exact mirror_time_ext s _

theorem mirror_involution (r : FixedRegulator) (P : SourcePolynomial r) :
    mirrorSource r (mirrorSource r P) = P := by
  funext U
  simp only [mirrorSource,rcfg_rcfg,mirror_square_ext]

theorem reflected_time (r : FixedRegulator) (s : ℤ) (P : SourcePolynomial r) :
    reflected r (timeShift r s P) = timeShift r (-s) (reflected r P) := by
  rw [reflected,reflected,mirror_time,time_add,time_add,add_comm]

theorem reflected_twice (r : FixedRegulator) (P : SourcePolynomial r) :
    reflected r (reflected r P) = P := by
  rw [reflected,reflected,mirror_time,mirror_involution,time_add,add_neg_cancel,time_zero]

theorem time_preserves (s : ℤ) (P : SourcePolynomial r) (μ : ℝ) :
    finiteTest r μ (timeShift r s P) ↔ finiteTest r μ P := by
  constructor
  · rintro ⟨_,h⟩
    have g : Presentation r μ (timeShift r (-s) (timeShift r s P)) _ :=
      move_presentation (timeMove (-s)) h
    rw [time_add,neg_add_cancel,time_zero] at g
    exact ⟨_,g⟩
  · rintro ⟨_,h⟩
    exact ⟨_,move_presentation (timeMove s) h⟩

theorem time_isometry (s : ℤ) (P : SourcePolynomial r) (μ : ℝ) :
    testNorm r μ (timeShift r s P) = testNorm r μ P := by
  unfold testNorm
  congr 1
  refine Set.ext fun a => ⟨fun h => ?_,fun h => move_presentation (timeMove s) h⟩
  have g : Presentation r μ (timeShift r (-s) (timeShift r s P)) a :=
    move_presentation (timeMove (-s)) h
  rwa [time_add,neg_add_cancel,time_zero] at g

theorem reflected_finite (h : finiteTest r μ P) : finiteTest r μ (reflected r P) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,reflected_presentation h⟩

theorem reflected_isometry (P : SourcePolynomial r) (μ : ℝ) :
    testNorm r μ (reflected r P) = testNorm r μ P := by
  unfold testNorm
  congr 1
  refine Set.ext fun a => ⟨fun h => ?_,fun h => reflected_presentation h⟩
  have g := reflected_presentation (show Presentation r μ (reflected r P) a from h)
  rwa [reflected_twice] at g

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TimePair.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
variable (r : FixedRegulator) (m : ℝ)

theorem move_density (τ : Move r.geometry.n) (P : SourcePolynomial r) (U : r.gaugeConfig) :
    testDensity r m (moveSource r τ P) U = testDensity r m P (τ.cfg U) := by
  rw [testDensity,testDensity,τ.density_cfg]
  by_cases h : gaugeDensity r.beta U = 0
  · simp [h]
  rw [moveSource,τ.field U r.geometry.even h]

theorem mirror_density (P : SourcePolynomial r) (U : r.gaugeConfig) :
    testDensity r m (mirrorSource r P) U = star (testDensity r m P (rcfg 3 U)) := by
  rw [testDensity,testDensity,density_rcfg,star_mul',show star (gaugeDensity r.beta U:ℂ) =
    (gaugeDensity r.beta U:ℂ) from Complex.conj_ofReal _]
  by_cases h : gaugeDensity r.beta U = 0
  · simp [h]
  rw [mirrorSource,mirrorRow,mirror_field _ U r.geometry.even h]

theorem move_integral (τ : Move r.geometry.n) (P : SourcePolynomial r) :
    testIntegral r m (moveSource r τ P) Set.univ = testIntegral r m P Set.univ := by
  simp only [testIntegral,Measure.restrict_univ,integral_div,move_density]
  rw [τ.integral_cfg]

theorem reflection_integral (P : SourcePolynomial r) :
    testIntegral r m (reflected r P) Set.univ = star (testIntegral r m P Set.univ) := by
  rw [reflected,timeShift,move_integral]
  simp only [testIntegral,Measure.restrict_univ,integral_div,mirror_density,star_div₀]
  rw [← massZ_cast,show star (massZ r m : ℂ) = (massZ r m : ℂ) from Complex.conj_ofReal _]
  have h := integral_rcfg (n := r.geometry.n) 3 (fun U => star (testDensity r m P U))
  rw [h]
  exact congrArg (· / (massZ r m : ℂ)) (integral_conj (f := testDensity r m P))

theorem pairing_adjoint (P Q : SourcePolynomial r) :
    timePair r m P Q = star (timePair r m Q P) := by
  rw [timePair,timePair,← reflection_integral,reflected_mul,reflected_twice]

theorem pairing_real (P : SourcePolynomial r) :
    (timePair r m P P).im = 0 := by
  have h := congrArg Complex.im (pairing_adjoint r m P P)
  rw [Complex.star_def,Complex.conj_im] at h
  linarith

theorem pairing_scalar (P Q : SourcePolynomial r) (z w : ℂ) :
    timePair r m (z • P) (w • Q) = star z * w * timePair r m P Q := by
  rw [timePair,reflected_smul,smul_mul_assoc,mul_smul_comm,smul_smul,test_linear]
  rfl

variable {r m} {P Q : SourcePolynomial r}

theorem pairing_sum {P Q V W : SourcePolynomial r}
    (h : finiteTest r μ P) (g : finiteTest r μ Q) (a : finiteTest r μ V) (b : finiteTest r μ W) :
    timePair r m (P+Q) (V+W) = (timePair r m P V + timePair r m P W) +
      (timePair r m Q V + timePair r m Q W) := by
  unfold timePair
  rw [reflected_add,add_mul,test_add _ _ ((reflected_finite h).mul (a.add b))
    ((reflected_finite g).mul (a.add b)),mul_add,mul_add,
    test_add _ _ ((reflected_finite h).mul a) ((reflected_finite h).mul b),
    test_add _ _ ((reflected_finite g).mul a) ((reflected_finite g).mul b)]

theorem pairing_bound (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    ‖timePair r m P Q‖ ≤ testNorm r μ P * testNorm r μ Q := by
  have hq := test_product_bound hp ht hm Set.univ (reflected_finite h) g
  rw [reflected_isometry] at hq
  exact hq

theorem pairing_defect (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (h : finiteTest r μ P) :
    0 ≤ max 0 (-(timePair r m P P).re) ∧
      max 0 (-(timePair r m P P).re) ≤ testNorm r μ P ^ 2 := by
  refine ⟨le_max_left _ _,max_le (sq_nonneg _) ?_⟩
  rw [sq]
  exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (pairing_bound hp ht hm h h))

end Thermal.Su2Construction
end
end
