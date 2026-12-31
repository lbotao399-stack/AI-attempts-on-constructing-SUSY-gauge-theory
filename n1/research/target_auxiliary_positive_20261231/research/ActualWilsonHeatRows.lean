import Paper.Symmetry
import Mathlib.Tactic.Module

/-!
Actual fine/mid heat matrix rows from literal author hopping. This
supplies the spin component of the midpoint packed generator; the
shared fine-boundary color factors are already native separately.
-/
namespace Paper.ActualWilsonHeatRows
open Matrix Complex
noncomputable section
variable {N : ℕ+}

def edgeSign (cut : Lattice N) (i : Fin 4) (x : Lattice N) : ℂ :=
  if x i = cut i then -1 else 1

/-- Literal spin action, independent of link orientation. -/
theorem spin_mul_read (A : Matrix (Fin 4) (Fin 4) ℂ) (M : FieldOp N)
    (x : Lattice N) (s : Fin 4) (c : Fin 3) (q : Component N) :
    (onSpin (N:=N) A * M : FieldOp N) (x,s,c) q =
      ∑ t : Fin 4, A s t * M (x,t,c) q := by
  classical
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_eq_single c]
    · simp [Paper.onSpin,Matrix.one_apply]
    · intro d _ hd
      simp [Paper.onSpin,Matrix.one_apply,Ne.symm hd]
    · simp
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro t _
    simp [Paper.onSpin,Ne.symm hy]
  · simp

theorem spin_forward_entry (cut : Lattice N) (U : GaugeField N) (i : Fin 4)
    (A : Matrix (Fin 4) (Fin 4) ℂ) (x y : Lattice N)
    (s t : Fin 4) (a b : Fin 3) :
    (onSpin (N:=N) A * hopping cut U i : FieldOp N) (x,s,a) (y,t,b) =
      if x + unitStep i = y then edgeSign cut i x * A s t * adjoint (U (x,i)) a b else 0 := by
  rw [spin_mul_read]
  by_cases h : x+unitStep i=y
  · rw [if_pos h,Finset.sum_eq_single t]
    · simp [Paper.hopping,h,Matrix.one_apply,edgeSign] <;> ring
    · intro u _ hu
      simp [Paper.hopping,h,Matrix.one_apply,hu]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro u _
    simp [Paper.hopping,h]

theorem spin_backward_entry (cut : Lattice N) (U : GaugeField N) (i : Fin 4)
    (A : Matrix (Fin 4) (Fin 4) ℂ) (x y : Lattice N)
    (s t : Fin 4) (a b : Fin 3) :
    (onSpin (N:=N) A * star (hopping cut U i) : FieldOp N) (x,s,a) (y,t,b) =
      if y + unitStep i = x then edgeSign cut i y * A s t * adjoint (U (y,i)) b a else 0 := by
  rw [spin_mul_read]
  by_cases h : y+unitStep i=x
  · rw [if_pos h,Finset.sum_eq_single t]
    · by_cases hh : y i=cut i <;>
        simp [Matrix.star_apply,Paper.hopping,h,Matrix.one_apply,edgeSign,hh,adjoint_real] <;> ring
    · intro u _ hu
      simp [Matrix.star_apply,Paper.hopping,h,Matrix.one_apply,Ne.symm hu]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro u _
    simp [Matrix.star_apply,Paper.hopping,h]

def minusProj (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1/2:ℝ) • (1 - gamma i)
def plusProj (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1/2:ℝ) • (1 + gamma i)

theorem onSpin_add (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    onSpin (N:=N) (A+B) = onSpin A + onSpin B := by
  ext p q
  by_cases h : p.1=q.1 <;> simp [onSpin,h,add_mul]

theorem onSpin_sub (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    onSpin (N:=N) (A-B) = onSpin A - onSpin B := by
  ext p q
  by_cases h : p.1=q.1 <;> simp [onSpin,h,sub_mul]

theorem onSpin_real_smul (z : ℝ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    onSpin (N:=N) (z • A) = z • onSpin A := by
  ext p q
  by_cases h : p.1=q.1 <;> simp [onSpin,h,mul_assoc]

/-- Literal Wilson contribution at one axis, expressed as the two
orthogonal spin projectors before the chirality matrix. -/
theorem direction_split (cut : Lattice N) (U : GaugeField N) (i : Fin 4) :
    (1 - (1/2:ℝ) • (hopping cut U i + star (hopping cut U i))) +
      onSpin (gamma i) * ((1/2:ℝ) • (hopping cut U i - star (hopping cut U i))) =
    1 - (onSpin (minusProj i) * hopping cut U i +
      onSpin (plusProj i) * star (hopping cut U i)) := by
  simp only [minusProj,plusProj,onSpin_real_smul,onSpin_sub,onSpin_add,spin_one,
    smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,sub_mul,add_mul,mul_sub,one_mul]
  abel

theorem H_split (cut : Lattice N) (U : GaugeField N) :
    hermitianWilson cut U =
      onSpin gammaFive * (-1 + ∑ i, (1 - (onSpin (minusProj i) * hopping cut U i +
        onSpin (plusProj i) * star (hopping cut U i)))) := by
  unfold hermitianWilson wilson
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact direction_split cut U i

/-- Actual temporal reflection spin matrix R = γ₃Γ in author
coordinates. The two identities decide the entry/exit channel signs. -/
def temporalR : Matrix (Fin 4) (Fin 4) ℂ := gamma 3 * gammaFive

abbrev LocalSpin := Matrix (Fin 4) (Fin 4) ℂ

theorem gstar (a : Fin 4) : (gamma a)ᴴ=gamma a :=
  (YM.CF.gammaAdj a).star_eq
theorem gsq (a : Fin 4) : gamma a*gamma a=1 := YM.CF.gammaOne a
theorem fstar : gammaFiveᴴ=gammaFive := YM.CF.gradingAdj.star_eq
theorem fsq : gammaFive*gammaFive=1 := Paper.five_sq
theorem fg (a : Fin 4) : gammaFive*gamma a=-(gamma a*gammaFive) :=
  YM.CF.gradingSwap a
theorem gg (a b : Fin 4) (h : a≠b) :
    gamma a*gamma b=-(gamma b*gamma a) := YM.CF.gammaSwap a b h

theorem eig_m (a : Fin 4) : gamma a*minusProj a = -minusProj a := by
  simp [minusProj,mul_sub,gsq]
  module
theorem eig_p (a : Fin 4) : gamma a*plusProj a = plusProj a := by
  simp [plusProj,mul_add,gsq]
  module

theorem minusProj_sq (a : Fin 4) : minusProj a*minusProj a=minusProj a := by
  conv_lhs => lhs; unfold minusProj
  rw [smul_mul_assoc,sub_mul,one_mul,eig_m]
  module
theorem plusProj_sq (a : Fin 4) : plusProj a*plusProj a=plusProj a := by
  conv_lhs => lhs; unfold plusProj
  rw [smul_mul_assoc,add_mul,one_mul,eig_p]
  module
theorem minusProj_star (a : Fin 4) : (minusProj a)ᴴ=minusProj a := by
  simp [minusProj,Matrix.conjTranspose_smul,gstar]
theorem plusProj_star (a : Fin 4) : (plusProj a)ᴴ=plusProj a := by
  simp [plusProj,Matrix.conjTranspose_smul,gstar]

theorem temporalR_star : temporalRᴴ=-temporalR := by rw [temporalR,Matrix.conjTranspose_mul,fstar,gstar,fg]
theorem temporalR_sq : temporalR*temporalR=-1 := by
  calc
    _ = gamma 3*(gammaFive*gamma 3)*gammaFive := by simp [temporalR,Matrix.mul_assoc]
    _ = -(gamma 3*(gamma 3*gammaFive)*gammaFive) := by rw [fg,mul_neg,neg_mul]
    _ = -((gamma 3*gamma 3)*(gammaFive*gammaFive)) := by simp [Matrix.mul_assoc]
    _ = _ := by rw [gsq,fsq,one_mul]
theorem temporalR_unitary : temporalRᴴ*temporalR=1 := by rw [temporalR_star,neg_mul,temporalR_sq,neg_neg]

theorem packed_onsite : temporalRᴴ*gammaFive*temporalR=-gammaFive := by
  rw [temporalR_star,neg_mul,neg_mul]
  unfold temporalR
  rw [Matrix.mul_assoc (gamma 3) gammaFive gammaFive,fsq,mul_one,
    ← Matrix.mul_assoc (gamma 3) (gamma 3) gammaFive,gsq,one_mul]

theorem Rg_sp (a : Fin 4) (h : a≠3) : gamma a*temporalR=temporalR*gamma a := by
  calc
    _ = (gamma a*gamma 3)*gammaFive := by simp [temporalR,Matrix.mul_assoc]
    _ = -(gamma 3*(gamma a*gammaFive)) := by rw [gg a 3 h,neg_mul,Matrix.mul_assoc]
    _ = gamma 3*(gammaFive*gamma a) := by rw [fg,mul_neg]
    _ = _ := by simp [temporalR,Matrix.mul_assoc]

theorem Rg_time : gamma 3*temporalR=-(temporalR*gamma 3) := by
  have h1 : gamma 3*temporalR=gammaFive := by
    rw [temporalR,← Matrix.mul_assoc,gsq,one_mul]
  have h2 : temporalR*gamma 3=-gammaFive := by
    calc
      _ = gamma 3*(gammaFive*gamma 3) := by simp [temporalR,Matrix.mul_assoc]
      _ = -(gamma 3*(gamma 3*gammaFive)) := by rw [fg,mul_neg]
      _ = -((gamma 3*gamma 3)*gammaFive) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [gsq,one_mul]
  rw [h1,h2,neg_neg]

theorem R_minus : temporalR*minusProj 3=gammaFive*minusProj 3 := by
  unfold temporalR
  rw [← neg_eq_iff_eq_neg.mpr (fg 3),neg_mul,Matrix.mul_assoc,eig_m,mul_neg,neg_neg]
theorem R_plus : temporalR*plusProj 3=-(gammaFive*plusProj 3) := by
  unfold temporalR
  rw [← neg_eq_iff_eq_neg.mpr (fg 3),neg_mul,Matrix.mul_assoc,eig_p]

theorem packed_wrap_entry : temporalRᴴ*(-(gammaFive*minusProj 3))=-minusProj 3 := by
  rw [← R_minus,mul_neg,← Matrix.mul_assoc,temporalR_unitary,one_mul]
theorem packed_midpoint_exit : temporalRᴴ*(gammaFive*plusProj 3)=-plusProj 3 := by
  have h : gammaFive*plusProj 3=-(temporalR*plusProj 3) := by rw [R_plus,neg_neg]
  rw [h,mul_neg,← Matrix.mul_assoc,temporalR_unitary,one_mul]

theorem R_comm_m (a : Fin 4) (h : a≠3) : minusProj a*temporalR=temporalR*minusProj a := by
  simp [minusProj,sub_mul,mul_sub,Rg_sp a h]
theorem R_comm_p (a : Fin 4) (h : a≠3) : plusProj a*temporalR=temporalR*plusProj a := by
  simp [plusProj,add_mul,mul_add,Rg_sp a h]
theorem R_flip_m : minusProj 3*temporalR=temporalR*plusProj 3 := by
  simp [minusProj,plusProj,sub_mul,mul_add,Rg_time]
theorem R_flip_p : plusProj 3*temporalR=temporalR*minusProj 3 := by
  simp [minusProj,plusProj,add_mul,mul_add,mul_smul_comm,mul_neg,mul_one,Rg_time,sub_eq_add_neg]

theorem packed_spatial_minus (a : Fin 4) (h : a≠3) :
    temporalRᴴ*(gammaFive*minusProj a)*temporalR=-(gammaFive*minusProj a) := by
  calc
    _ = (temporalRᴴ*gammaFive)*(minusProj a*temporalR) := by simp [Matrix.mul_assoc]
    _ = (temporalRᴴ*gammaFive)*(temporalR*minusProj a) := by rw [R_comm_m a h]
    _ = (temporalRᴴ*gammaFive*temporalR)*minusProj a := by simp [Matrix.mul_assoc]
    _ = _ := by rw [packed_onsite,neg_mul]
theorem packed_spatial_plus (a : Fin 4) (h : a≠3) :
    temporalRᴴ*(gammaFive*plusProj a)*temporalR=-(gammaFive*plusProj a) := by
  calc
    _ = (temporalRᴴ*gammaFive)*(plusProj a*temporalR) := by simp [Matrix.mul_assoc]
    _ = (temporalRᴴ*gammaFive)*(temporalR*plusProj a) := by rw [R_comm_p a h]
    _ = (temporalRᴴ*gammaFive*temporalR)*plusProj a := by simp [Matrix.mul_assoc]
    _ = _ := by rw [packed_onsite,neg_mul]
theorem packed_temporal_minus :
    temporalRᴴ*(gammaFive*minusProj 3)*temporalR=-(gammaFive*plusProj 3) := by
  calc
    _ = (temporalRᴴ*gammaFive)*(minusProj 3*temporalR) := by simp [Matrix.mul_assoc]
    _ = (temporalRᴴ*gammaFive)*(temporalR*plusProj 3) := by rw [R_flip_m]
    _ = (temporalRᴴ*gammaFive*temporalR)*plusProj 3 := by simp [Matrix.mul_assoc]
    _ = _ := by rw [packed_onsite,neg_mul]
theorem packed_temporal_plus :
    temporalRᴴ*(gammaFive*plusProj 3)*temporalR=-(gammaFive*minusProj 3) := by
  calc
    _ = (temporalRᴴ*gammaFive)*(plusProj 3*temporalR) := by simp [Matrix.mul_assoc]
    _ = (temporalRᴴ*gammaFive)*(temporalR*minusProj 3) := by rw [R_flip_p]
    _ = (temporalRᴴ*gammaFive*temporalR)*minusProj 3 := by simp [Matrix.mul_assoc]
    _ = _ := by rw [packed_onsite,neg_mul]

/-- Actual forward contribution after chirality has been multiplied in;
the coefficient factors into the literal spin projector and SU2 adjoint
color entry on every forward edge. -/
theorem H_forward_entry (cut : Lattice N) (U : GaugeField N) (i : Fin 4)
    (x y : Lattice N) (s t : Fin 4) (a b : Fin 3) :
    (onSpin (N:=N) gammaFive * (onSpin (minusProj i) * hopping cut U i) : FieldOp N) (x,s,a) (y,t,b) =
     if x + unitStep i = y then edgeSign cut i x * (gammaFive * minusProj i) s t *
       adjoint (U (x,i)) a b else 0 := by
  rw [← mul_assoc,spin_mul,spin_forward_entry]

theorem H_backward_entry (cut : Lattice N) (U : GaugeField N) (i : Fin 4)
    (x y : Lattice N) (s t : Fin 4) (a b : Fin 3) :
    (onSpin (N:=N) gammaFive * (onSpin (plusProj i) * star (hopping cut U i)) : FieldOp N) (x,s,a) (y,t,b) =
     if y + unitStep i = x then edgeSign cut i y * (gammaFive * plusProj i) s t *
       adjoint (U (y,i)) b a else 0 := by
  rw [← mul_assoc,spin_mul,spin_backward_entry]

/-- Coarse positive half: the actual odd fine roots in the strict plus
slab are indices 0,…,P−1 for N=2P. No spatial edge crosses. -/
def midPlus (P : ℕ) (axis : Fin 4) (x : Lattice N) : Prop := (x axis).val < P

theorem midPlus_spatial (P : ℕ) (axis i : Fin 4) (x : Lattice N) (h : i ≠ axis) :
    midPlus P axis (x+unitStep i) ↔ midPlus P axis x := by
  unfold midPlus
  change (x axis+(unitStep (N:=N) i) axis).val < P ↔ _
  rw [unitStep,Pi.single_eq_of_ne (Ne.symm h),add_zero]

theorem mid_succ_val (hn : N.val ≠ 1) (x : Lattice N) (axis : Fin 4) :
    (((x+unitStep (N:=N) axis : Lattice N) axis)).val = ((x axis).val+1)%N.val := by
  change (x axis+(unitStep (N:=N) axis) axis).val = _
  rw [unitStep,Pi.single_eq_same,ZMod.val_add,ZMod.val_one'' hn]

theorem mid_exit_index (P : ℕ) (hP : 0 < P) (hN : N.val=2*P)
    (axis : Fin 4) (x : Lattice N) (hx : midPlus P axis x)
    (hy : ¬ midPlus P axis (x+unitStep axis)) :
    (x axis).val+1=P := by
  unfold midPlus at hx hy
  rw [mid_succ_val (by omega)] at hy
  have hlt : (x axis).val+1 < N.val := by omega
  rw [Nat.mod_eq_of_lt hlt] at hy
  omega

theorem mid_entry_index (P : ℕ) (hP : 0 < P) (hN : N.val=2*P)
    (axis : Fin 4) (x : Lattice N) (hx : ¬ midPlus P axis x)
    (hy : midPlus P axis (x+unitStep axis)) :
    (x axis).val+1=N.val := by
  unfold midPlus at hx hy
  rw [mid_succ_val (by omega)] at hy
  have hv := ZMod.val_lt (x axis)
  by_contra hne
  have hlt : (x axis).val+1 < N.val := by omega
  rw [Nat.mod_eq_of_lt hlt] at hy
  omega


end
end Paper.ActualWilsonHeatRows
#print axioms Paper.ActualWilsonHeatRows.H_split
#print axioms Paper.ActualWilsonHeatRows.R_minus
#print axioms Paper.ActualWilsonHeatRows.R_plus
#print axioms Paper.ActualWilsonHeatRows.H_forward_entry
#print axioms Paper.ActualWilsonHeatRows.H_backward_entry

#print axioms Paper.ActualWilsonHeatRows.packed_wrap_entry
#print axioms Paper.ActualWilsonHeatRows.packed_midpoint_exit
#print axioms Paper.ActualWilsonHeatRows.mid_entry_index
#print axioms Paper.ActualWilsonHeatRows.mid_exit_index
