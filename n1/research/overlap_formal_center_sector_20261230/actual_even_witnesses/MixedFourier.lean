import Sector

/-! Fourier columns with independent periodic and antiperiodic directions.
The row phase is the conjugate zero-label antiperiodic wave, evaluated
on just the periodic coordinates. It cancels the wrap sign on those
coordinates while retaining the original normalization. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.Lat
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

/-- True denotes an antiperiodic direction. -/
def mix (s : Axis → Bool) (x : Site N) (i : Axis) : ℂ :=
  if s i then seam (anticut N) x i else 1

def periodicPart (s : Axis → Bool) (x : Site N) : Site N :=
  fun i => if s i then 0 else x i

def rowPhase (s : Axis → Bool) (x : Site N) : ℂ :=
  star (frequency 0 (periodicPart s x))

def periodicPhase (k : Site N) (i : Axis) : ℂ :=
  star (BZ.phase (pm (0 : Site N) i)) * BZ.phase (pm k i)

def mixedMomentum (s : Axis → Bool) (k : Site N) : BZ.Mom :=
  fun i => if s i then pm k i else (periodicPhase k i).arg

theorem periodic_phase (k : Site N) (i : Axis) :
    BZ.phase (periodicPhase k i).arg = periodicPhase k i := by
  have norm : ‖periodicPhase k i‖ = 1 := by
    rw [periodicPhase,norm_mul,norm_star,BZ.phase,BZ.phase,
      Complex.norm_exp_ofReal_mul_I,Complex.norm_exp_ofReal_mul_I,one_mul]
  have h := Complex.norm_mul_exp_arg_mul_I (periodicPhase k i)
  rw [norm,Complex.ofReal_one,one_mul] at h
  exact h

theorem mixed_zone (s : Axis → Bool) (k : Site N) :
    BZ.Zone (mixedMomentum s k) := by
  intro i
  unfold mixedMomentum
  split
  · exact pm_zone k i
  · exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩

theorem mixed_nonzero (s : Axis → Bool) (hs : ∃ i, s i = true) (k : Site N) :
    mixedMomentum s k ≠ 0 := by
  obtain ⟨i,hi⟩ := hs
  intro e
  have t := congrFun e i
  rw [mixedMomentum,if_pos hi,Pi.zero_apply] at t
  exact prin_nonzero (k i) t

theorem rowPhase_unitary (s : Axis → Bool) (N : Side) :
    Matrix.diagonal (rowPhase (N:=N) s) ∈ unitary (Op (Site N)) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
  congr 1
  funext x
  rw [Pi.star_apply,rowPhase,star_star,frequency_unit]

theorem rowPhase_ap (s : Axis → Bool) (x : Site N) (i : Axis) (hi : s i = true) :
    rowPhase s (x + step i) = rowPhase s x := by
  have e : periodicPart s (x + step i) = periodicPart s x := by
    funext j
    by_cases h : j = i
    · simp [periodicPart,h,hi]
    · simp [periodicPart,h]
  rw [rowPhase,e,rowPhase]

theorem rowPhase_periodic (s : Axis → Bool) (x : Site N) (i : Axis) (hi : s i = false) :
    seam (anticut N) x i * rowPhase s (x + step i) =
      rowPhase s x * star (BZ.phase (pm (0 : Site N) i)) := by
  have e : periodicPart s (x + step i) = periodicPart s x + step i := by
    funext j
    by_cases h : j = i
    · simp [periodicPart,h,hi]
    · simp [periodicPart,h]
  have same : seam (anticut N) (periodicPart s x) i = seam (anticut N) x i := by
    simp [seam,periodicPart,hi]
  have hw := congrArg star (frequency_hop 0 (periodicPart s x) i)
  rw [star_mul,star_mul,seam_real,same,mul_comm,mul_comm (star (BZ.phase _))] at hw
  rw [rowPhase,e,rowPhase]
  exact hw

theorem mixed_column (s : Axis → Bool) (k x : Site N) (i : Axis) :
    mix s x i * (rowPhase s (x + step i) * Fourier N (x + step i) k) =
      (rowPhase s x * Fourier N x k) * BZ.phase (mixedMomentum s k i) := by
  have hf : seam (anticut N) x i * Fourier N (x + step i) k =
      Fourier N x k * BZ.phase (pm k i) := HF x k i
  cases h : s i
  · have sq : seam (anticut N) x i * seam (anticut N) x i = 1 := by
      unfold seam
      split <;> simp
    simp only [mix,h,Bool.false_eq_true,if_false,one_mul,mixedMomentum,periodic_phase]
    calc
      _ = (seam (anticut N) x i * rowPhase s (x + step i)) *
          (seam (anticut N) x i * Fourier N (x + step i) k) := by
            rw [mul_mul_mul_comm,sq,one_mul]
      _ = _ := by rw [rowPhase_periodic s x i h,hf,periodicPhase]; ring
  · rw [mix,if_pos h,mixedMomentum,if_pos h,rowPhase_ap s x i h,mul_left_comm,hf,mul_assoc]

def mixedF (N : Side) (s : Axis → Bool) : UNI (Site N) :=
  ⟨Matrix.diagonal (rowPhase s) * Fourier N,
    (unitary _).mul_mem (rowPhase_unitary s N) (fourier_mem N)⟩

theorem mixed_fourier (N : Side) (s : Axis → Bool) (hs : ∃ i, s i = true) :
    ∃ (F : UNI (Site N)) (p : Site N → BZ.Mom),
      (∀ k, BZ.Zone (p k) ∧ p k ≠ 0) ∧
      ∀ (k x : Site N) (i : Axis),
        mix s x i * F.val (x + step i) k = F.val x k * BZ.phase (p k i) := by
  refine ⟨mixedF N s, mixedMomentum s, fun k => ⟨mixed_zone s k,mixed_nonzero s hs k⟩,?_⟩
  intro k x i
  simp only [mixedF,Matrix.diagonal_mul]
  exact mixed_column s k x i

#print axioms periodic_phase
#print axioms mixed_zone
#print axioms mixed_nonzero
#print axioms rowPhase_unitary
#print axioms rowPhase_ap
#print axioms rowPhase_periodic
#print axioms mixed_column
#print axioms mixed_fourier
end Actual1655.EvenFlux
