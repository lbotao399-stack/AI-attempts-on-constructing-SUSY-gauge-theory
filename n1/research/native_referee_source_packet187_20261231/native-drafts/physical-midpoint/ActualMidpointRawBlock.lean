import ActualPackedColorChannels
import ActualMidReflection

/-! The actual full retimed author H cross-block on strict MID halves.
The two possible temporal edges contribute the literal wrapped and
internal midpoint channels, no spatial or onsite cross term. -/
namespace Paper.ActualMidpointRawBlock
open Matrix Complex Step18Aux.Boundary Paper.ActualWilsonHeatRows Paper.ActualMidReflection Paper.ActualPackedColorChannels
noncomputable section
variable {N : ℕ+}

theorem H_expanded (cut : Lattice N) (U : GaugeField N) :
    hermitianWilson cut U = 3 • onSpin gammaFive -
      ∑ i, (onSpin gammaFive * (onSpin (minusProj i) * hopping cut U i) +
        onSpin gammaFive * (onSpin (plusProj i) * star (hopping cut U i))) := by
  rw [H_split]
  simp only [mul_add,mul_neg,Finset.mul_sum,mul_sub,mul_one,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  abel

theorem no_cross_spatial (P : ℕ) (x y : Lattice N) (i : Fin 4) (hi : i ≠ 3)
    (hx : ¬ midPlus P 3 x) (hy : midPlus P 3 y) :
    x+unitStep i ≠ y ∧ y+unitStep i ≠ x := by
  constructor
  · intro h
    have q : midPlus P 3 (x+unitStep i) := by simpa [h] using hy
    exact hx ((midPlus_spatial P 3 i x hi).1 q)
  · intro h
    apply hx
    simpa [h] using (midPlus_spatial P 3 i y hi).2 hy

/-- Whole actual H negative→positive row, before changing negative
spin basis. The cut is the physical target cut after one exact retiming. -/
theorem physical_cross_H_row (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (U : GaugeField N) (x y : Lattice N) (s t : Fin 4) (a b : Fin 3)
    (hx : ¬ midPlus P 3 x) (hy : midPlus P 3 y) :
    hermitianWilson (retimedCut P 3) U (x,s,a) (y,t,b) =
      (if x+unitStep 3 = y then (-(gammaFive * minusProj 3) : Matrix (Fin 4) (Fin 4) ℂ) s t *
        adjoint (U (x,3)) a b else 0) +
      (if y+unitStep 3 = x then (gammaFive * plusProj 3 : Matrix (Fin 4) (Fin 4) ℂ) s t *
        adjoint (U (y,3)) b a else 0) := by
  have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
  rw [H_expanded]
  simp only [Matrix.sub_apply,Matrix.sum_apply,Matrix.add_apply,H_forward_entry,H_backward_entry]
  have hsum : (∑ i : Fin 4,
      ((if x+unitStep i = y then edgeSign (retimedCut P 3) i x *
          (gammaFive * minusProj i : Matrix (Fin 4) (Fin 4) ℂ) s t * adjoint (U (x,i)) a b else 0) +
       (if y+unitStep i = x then edgeSign (retimedCut P 3) i y *
          (gammaFive * plusProj i : Matrix (Fin 4) (Fin 4) ℂ) s t * adjoint (U (y,i)) b a else 0))) =
      (if x+unitStep 3 = y then edgeSign (retimedCut P 3) 3 x *
          (gammaFive * minusProj 3 : Matrix (Fin 4) (Fin 4) ℂ) s t * adjoint (U (x,3)) a b else 0) +
      (if y+unitStep 3 = x then edgeSign (retimedCut P 3) 3 y *
          (gammaFive * plusProj 3 : Matrix (Fin 4) (Fin 4) ℂ) s t * adjoint (U (y,3)) b a else 0) := by
    rw [Finset.sum_eq_single 3]
    · intro i _ hi
      obtain ⟨h1,h2⟩ := no_cross_spatial P x y i hi hx hy
      simp [h1,h2]
    · simp
  rw [hsum]
  have hz : (3 • onSpin gammaFive : FieldOp N) (x,s,a) (y,t,b) = 0 := by
    simp [onSpin,hxy]
  rw [hz,zero_sub]
  by_cases h1 : x+unitStep 3 = y
  · have xwrap : (x 3).val+1=N.val :=
      mid_entry_index P hP hN 3 x hx (by simpa [h1] using hy)
    rw [if_pos h1,if_pos h1,wrap_no_ap P hP hN 3 x xwrap,one_mul,Matrix.neg_apply]
    by_cases h2 : y+unitStep 3 = x
    · have yexit : (y 3).val+1=P :=
        mid_exit_index P hP hN 3 y hy (by simpa [h2] using hx)
      rw [if_pos h2,if_pos h2,exit_has_ap P hP hN 3 y yexit]
      ring
    · simp [h2]
  · rw [if_neg h1,if_neg h1,zero_add,zero_add]
    by_cases h2 : y+unitStep 3 = x
    · have yexit : (y 3).val+1=P :=
        mid_exit_index P hP hN 3 y hy (by simpa [h2] using hx)
      rw [if_pos h2,if_pos h2,exit_has_ap P hP hN 3 y yexit]
      ring
    · simp [h2]

/-- Negative spin row is transformed by the literal R†. -/
def packedCross (P : ℕ) (U : GaugeField N) (x y : Lattice N)
    (s t : Fin 4) (a b : Fin 3) : ℂ :=
  ∑ u : Fin 4, temporalRᴴ s u * hermitianWilson (retimedCut P 3) U (x,u,a) (y,t,b)

theorem physical_packed_cross_row (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (U : GaugeField N) (x y : Lattice N) (s t : Fin 4) (a b : Fin 3)
    (hx : ¬ midPlus P 3 x) (hy : midPlus P 3 y) :
    packedCross P U x y s t a b =
      (if x+unitStep 3 = y then -minusProj 3 s t * adjoint (U (x,3)) a b else 0) +
      (if y+unitStep 3 = x then -plusProj 3 s t * adjoint (U (y,3)) b a else 0) := by
  unfold packedCross
  simp only [physical_cross_H_row P hP hN U x y _ t a b hx hy, mul_add,Finset.sum_add_distrib]
  have hw : (temporalRᴴ * (-(gammaFive * minusProj 3)) : Matrix (Fin 4) (Fin 4) ℂ) s t = -minusProj 3 s t := by
    rw [packed_wrap_entry,Matrix.neg_apply]
  have hm : (temporalRᴴ * (gammaFive * plusProj 3) : Matrix (Fin 4) (Fin 4) ℂ) s t = -plusProj 3 s t := by
    rw [packed_midpoint_exit,Matrix.neg_apply]
  rw [Matrix.mul_apply] at hw hm
  by_cases h1 : x+unitStep 3 = y <;> by_cases h2 : y+unitStep 3 = x
  all_goals simp only [h1,h2,ite_true,ite_false,mul_zero,Finset.sum_const_zero,zero_add,add_zero,
    ← mul_assoc,← Finset.sum_mul,hw,hm]

/-- Complete literal negative→positive cross entry on shared fine
boundary configurations, now in actual midpoint channel coordinates.
There is no assumed equality of the two unrelated half fields. -/
theorem physical_packed_cross_shared_color (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (G : BField N 3) (fx fy : PField N 3) (x y : Lattice N)
    (s t : Fin 4) (a b : Fin 3) (hx : ¬ midPlus P 3 x) (hy : midPlus P 3 y) :
    packedCross P (fermionLinks (merge G fx (reflectHalf N 3 fy))) x y s t a b =
      (if h : x+unitStep 3 = y then
        -(∑ c : SC, channel (minusProj 3)
          (wrapRow x 3 (mid_entry_index P hP hN 3 x hx (by simpa [h] using hy)) fy) (s,a) c *
          star (channel (minusProj 3)
            (wrapRow x 3 (mid_entry_index P hP hN 3 x hx (by simpa [h] using hy)) fx) (t,b) c))
        else 0) +
      (if h : y+unitStep 3 = x then
        -(∑ c : SC, channel (plusProj 3)
          (midRow y 3 (by
            have q := mid_exit_index P hP hN 3 y hy (by simpa [h] using hx)
            omega) fy) (s,a) c *
          star (channel (plusProj 3)
            (midRow y 3 (by
              have q := mid_exit_index P hP hN 3 y hy (by simpa [h] using hx)
              omega) fx) (t,b) c))
        else 0) := by
  rw [physical_packed_cross_row P hP hN _ _ _ _ _ _ _ hx hy]
  by_cases h1 : x+unitStep 3 = y <;> by_cases h2 : y+unitStep 3 = x
  all_goals simp [h1,h2,wrap_channel,mid_exit_channel,adjoint_real,neg_mul]

end
end Paper.ActualMidpointRawBlock
#print axioms Paper.ActualMidpointRawBlock.physical_cross_H_row
#print axioms Paper.ActualMidpointRawBlock.physical_packed_cross_row

#print axioms Paper.ActualMidpointRawBlock.physical_packed_cross_shared_color
