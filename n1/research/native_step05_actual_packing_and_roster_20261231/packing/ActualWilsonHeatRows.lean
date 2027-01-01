import Paper.Symmetry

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

theorem spin_forward_entry (cut : Lattice N) (U : GaugeField N) (i : Fin 4)
    (A : Matrix (Fin 4) (Fin 4) ℂ) (x y : Lattice N)
    (s t : Fin 4) (a b : Fin 3) :
    (onSpin A * hopping cut U i) (x,s,a) (y,t,b) =
      if x + unitStep i = y then edgeSign cut i x * A s t * adjoint (U (x,i)) a b else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single t]
    · rw [Finset.sum_eq_single a]
      · by_cases h : x + unitStep i = y
        · simp [hopping,onSpin,edgeSign,h,Matrix.one_apply] <;> ring
        · simp [hopping,onSpin,h,Matrix.one_apply]
      · intro c _ hc
        simp [onSpin,Matrix.one_apply,Ne.symm hc]
      · simp
    · intro u _ hu
      apply Finset.sum_eq_zero
      intro c _
      by_cases h : x + unitStep i = y <;>
        simp [hopping,h,Matrix.one_apply,hu]
    · simp
  · intro z _ hz
    apply Finset.sum_eq_zero
    intro e _
    simp [onSpin,Ne.symm hz]
  · simp

theorem spin_backward_entry (cut : Lattice N) (U : GaugeField N) (i : Fin 4)
    (A : Matrix (Fin 4) (Fin 4) ℂ) (x y : Lattice N)
    (s t : Fin 4) (a b : Fin 3) :
    (onSpin A * star (hopping cut U i)) (x,s,a) (y,t,b) =
      if y + unitStep i = x then edgeSign cut i y * A s t * adjoint (U (y,i)) b a else 0 := by
  have he : onSpin A * star (hopping cut U i) =
      (onSpin Aᵀ * hopping cut U i)ᵀ := by
    rw [transpose_mul,spin_transpose,transpose_transpose,hop_transpose,spin_hop_star]
  rw [he,transpose_apply,spin_forward_entry]
  rfl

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
  by_cases h : p.1=q.1 <;> simp [onSpin,h,smul_mul_assoc]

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

theorem R_minus :
    temporalR * minusProj 3 = gammaFive * minusProj 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [temporalR,minusProj,gamma,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;> norm_num

theorem R_plus :
    temporalR * plusProj 3 = -(gammaFive * plusProj 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [temporalR,plusProj,gamma,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;> norm_num

/-- Actual forward contribution after chirality has been multiplied in;
the coefficient factors into the literal spin projector and SU2 adjoint
color entry on every forward edge. -/
theorem H_forward_entry (cut : Lattice N) (U : GaugeField N) (i : Fin 4)
    (x y : Lattice N) (s t : Fin 4) (a b : Fin 3) :
    (onSpin gammaFive * (onSpin (minusProj i) * hopping cut U i)) (x,s,a) (y,t,b) =
     if x + unitStep i = y then edgeSign cut i x * (gammaFive * minusProj i) s t *
       adjoint (U (x,i)) a b else 0 := by
  rw [← mul_assoc,spin_mul,spin_forward_entry]

theorem H_backward_entry (cut : Lattice N) (U : GaugeField N) (i : Fin 4)
    (x y : Lattice N) (s t : Fin 4) (a b : Fin 3) :
    (onSpin gammaFive * (onSpin (plusProj i) * star (hopping cut U i))) (x,s,a) (y,t,b) =
     if y + unitStep i = x then edgeSign cut i y * (gammaFive * plusProj i) s t *
       adjoint (U (y,i)) b a else 0 := by
  rw [← mul_assoc,spin_mul,spin_backward_entry]

/-- Hermiticity and idempotence of the exact spin projectors. -/
theorem minusProj_star (i : Fin 4) : (minusProj i)ᴴ = minusProj i := by
  fin_cases i <;> ext s t <;> fin_cases s <;> fin_cases t <;>
    simp [minusProj,gamma,Matrix.one_apply] <;> norm_num

theorem plusProj_star (i : Fin 4) : (plusProj i)ᴴ = plusProj i := by
  fin_cases i <;> ext s t <;> fin_cases s <;> fin_cases t <;>
    simp [plusProj,gamma,Matrix.one_apply] <;> norm_num

theorem minusProj_sq (i : Fin 4) : minusProj i * minusProj i = minusProj i := by
  fin_cases i <;> ext s t <;> fin_cases s <;> fin_cases t <;>
    simp [minusProj,gamma,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;> norm_num

theorem plusProj_sq (i : Fin 4) : plusProj i * plusProj i = plusProj i := by
  fin_cases i <;> ext s t <;> fin_cases s <;> fin_cases t <;>
    simp [plusProj,gamma,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;> norm_num

theorem temporalR_star : temporalRᴴ = -temporalR := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [temporalR,gamma,gammaFive,Matrix.mul_apply,Fin.sum_univ_four] <;> norm_num

theorem temporalR_sq : temporalR * temporalR = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [temporalR,gamma,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;> norm_num

theorem temporalR_unitary : temporalRᴴ * temporalR = 1 := by
  rw [temporalR_star,neg_mul,temporalR_sq,neg_neg]

/-- Reflected same-half onsite chirality contributes the opposite diagonal. -/
theorem packed_onsite :
    temporalRᴴ * gammaFive * temporalR = -gammaFive := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [temporalR,gamma,gammaFive,Matrix.mul_apply,Fin.sum_univ_four] <;> norm_num

/-- Spatial directions keep orientation under time reflection. -/
theorem packed_spatial_minus (i : Fin 4) (h : i ≠ 3) :
    temporalRᴴ * (gammaFive * minusProj i) * temporalR =
      -(gammaFive * minusProj i) := by
  fin_cases i
  all_goals try contradiction
  all_goals
    ext s t
    fin_cases s <;> fin_cases t <;>
      simp [temporalR,minusProj,gamma,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
      <;> norm_num

theorem packed_spatial_plus (i : Fin 4) (h : i ≠ 3) :
    temporalRᴴ * (gammaFive * plusProj i) * temporalR =
      -(gammaFive * plusProj i) := by
  fin_cases i
  all_goals try contradiction
  all_goals
    ext s t
    fin_cases s <;> fin_cases t <;>
      simp [temporalR,plusProj,gamma,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
      <;> norm_num

/-- Temporal orientation is reversed, exchanging the projectors. -/
theorem packed_temporal_minus :
    temporalRᴴ * (gammaFive * minusProj 3) * temporalR =
      -(gammaFive * plusProj 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [temporalR,minusProj,plusProj,gamma,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
    <;> norm_num

theorem packed_temporal_plus :
    temporalRᴴ * (gammaFive * plusProj 3) * temporalR =
      -(gammaFive * minusProj 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [temporalR,minusProj,plusProj,gamma,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
    <;> norm_num

/-- Original entry is the actual wrap negative→positive forward
crossing. No AP seam sign after the exact retiming. -/
theorem packed_wrap_entry :
    temporalRᴴ * (-(gammaFive * minusProj 3)) = -minusProj 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [temporalR,minusProj,gamma,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
    <;> norm_num

/-- Original exit is the actual internal midpoint negative→positive
backward crossing. The retimed AP sign is minus on the original hop. -/
theorem packed_midpoint_exit :
    temporalRᴴ * (gammaFive * plusProj 3) = -plusProj 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [temporalR,plusProj,gamma,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
    <;> norm_num

/-- Coarse positive half: the actual odd fine roots in the strict plus
slab are indices 0,…,P−1 for N=2P. No spatial edge crosses. -/
def midPlus (P : ℕ) (axis : Fin 4) (x : Lattice N) : Prop := (x axis).val < P

theorem midPlus_spatial (P : ℕ) (axis i : Fin 4) (x : Lattice N) (h : i ≠ axis) :
    midPlus P axis (x+unitStep i) ↔ midPlus P axis x := by
  unfold midPlus
  change (x axis+(unitStep (N:=N) i) axis).val < P ↔ _
  rw [unitStep,Pi.single_eq_of_ne (Ne.symm h),add_zero]

theorem mid_succ_val (hn : N.val ≠ 1) (x : Lattice N) (axis : Fin 4) :
    ((x+unitStep axis) axis).val = ((x axis).val+1)%N.val := by
  change (x axis+(unitStep (N:=N) axis) axis).val = _
  rw [unitStep,Pi.single_eq_same,ZMod.val_add,ZMod.val_one'' hn]
  rfl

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
