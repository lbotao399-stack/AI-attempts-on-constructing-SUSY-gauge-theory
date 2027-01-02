import n1.research.u07_literal_observer_mass_20270102.NativeBinding
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
Literal finite physical signed mass row, on the exact source already
used by NativeBinding, not an abstract pair chosen independently.
The CAR hypothesis is only the physical anticommutator of the two
distinct spin coordinates of each site/color. No commutative algebra
instance is imposed on the raw letters.
-/
noncomputable section
open scoped Matrix BigOperators
namespace U07ActualMassRow
open XuGap.ActualFiniteSU2OverlapU01

/-- Exact native charge matrix in the ordered two Weyl pairs. -/
theorem chargeSpin_entries :
    chargeSpin = (!![0,-1,0,0;1,0,0,0;0,0,0,1;0,0,-1,0] :
      Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chargeSpin, spinJ, gradingSpin, Matrix.mul_apply,
      Fin.sum_univ_succ]

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The original native matrix contraction at a single site and color. -/
def localQuadratic (x : Fin 4 → A) : A :=
  (-1/2 : ℂ) • ∑ i, ∑ j, chargeSpin i j • (x i * x j)

def signedPair (x : Fin 4 → A) : A :=
  x 0 * x 1 - x 2 * x 3

theorem localQuadratic_eq_signed (x : Fin 4 → A)
    (h01 : x 1 * x 0 = -(x 0 * x 1))
    (h23 : x 3 * x 2 = -(x 2 * x 3)) :
    localQuadratic x = signedPair x := by
  unfold localQuadratic signedPair
  simp [chargeSpin_entries, Fin.sum_univ_succ, h01, h23]
  module

/-- The full exact native charge matrix on every site/color and
spin slot. This is the charge matrix in majoranaMatrix, not a
standalone Weyl tensor. -/
def fullQuadratic {n : ℕ} (x : Slot n → A) : A :=
  (-1/2 : ℂ) • ∑ i, ∑ j, (charge (n:=n) i j) • (x i * x j)

theorem fullQuadratic_site_color {n : ℕ} (x : Slot n → A) :
    fullQuadratic x =
      ∑ o : Site n, ∑ c : Fin 3,
        localQuadratic (fun i => x (o,i,c)) := by
  classical
  have hsum (i : Slot n) :
      (∑ j : Slot n, charge (n:=n) i j • (x i * x j)) =
        ∑ t : Fin 4, chargeSpin i.2.1 t • (x i * x (i.1,t,i.2.2)) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ s : Site n, if s=i.1 then
          ∑ t : Fin 4, chargeSpin i.2.1 t • (x i * x (i.1,t,i.2.2))
          else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Fintype.sum_prod_type]
        by_cases hs : s=i.1
        · subst s
          simp [charge,liftSpin,Finset.sum_ite_eq]
        · simp [charge,liftSpin,Ne.symm hs,hs]
      _ = _ := by simp
  unfold fullQuadratic localQuadratic
  simp_rw [hsum]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem fullQuadratic_eq_signed {n : ℕ} (x : Slot n → A)
    (h01 : ∀ o : Site n, ∀ c : Fin 3,
      x (o,1,c)*x (o,0,c)= -(x (o,0,c)*x (o,1,c)))
    (h23 : ∀ o : Site n, ∀ c : Fin 3,
      x (o,3,c)*x (o,2,c)= -(x (o,2,c)*x (o,3,c))) :
    fullQuadratic x =
      ∑ o : Site n, ∑ c : Fin 3,
        (x (o,0,c)*x (o,1,c)-x (o,2,c)*x (o,3,c)) := by
  rw [fullQuadratic_site_color]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro c _
  exact localQuadratic_eq_signed _ (h01 o c) (h23 o c)

theorem massive_exact_increment {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) :
    massive U m = overlap U + (m:ℂ) • (1-overlap U) := by
  unfold massive
  push_cast
  module

theorem majorana_exact_increment {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) :
    majoranaMatrix U m = majoranaMatrix U 0 +
        (m:ℂ) • (charge * (1-overlap U)) := by
  have h0 : massive U (0:ℝ) = overlap U := by simp [massive]
  change charge * massive U m = charge * massive U 0 +
    (m:ℂ) • (charge * (1-overlap U))
  rw [massive_exact_increment U m,h0,Matrix.mul_add,Matrix.mul_smul]

/-- Actual smallest all-AP momentum numerators comprise all sixteen
choices; the partner is the opposite sign on every axis. -/
abbrev APOrbit := Fin 4 → Bool
def antipode (b : APOrbit) : APOrbit := fun i => !(b i)
def signedNumerator (b : APOrbit) (i : Fin 4) : ℝ :=
  if b i then 1 else -1
def momentum (n : ℕ) (b : APOrbit) (i : Fin 4) : ℝ :=
  signedNumerator b i * (Real.pi/(n:ℝ))

theorem orbit_card : Fintype.card APOrbit = 16 := by
  simp [APOrbit]

theorem antipode_ne (b : APOrbit) : antipode b ≠ b := by
  intro h
  have h0 := congrFun h (0:Fin 4)
  cases h1 : b 0 <;> simp [antipode,h1] at h0

theorem antipode_involutive (b : APOrbit) : antipode (antipode b) = b := by
  funext i
  cases h : b i <;> simp [antipode,h]

theorem actual_opposite_momentum (n : ℕ) (b : APOrbit) (i : Fin 4) :
    momentum n (antipode b) i = -momentum n b i := by
  cases h : b i <;> simp [momentum,signedNumerator,antipode,h]

theorem momentum_sq (n : ℕ) (b : APOrbit) :
    (∑ i : Fin 4, (momentum n b i)^2) = 4*(Real.pi/(n:ℝ))^2 := by
  have hh (i : Fin 4) : (momentum n b i)^2 = (Real.pi/(n:ℝ))^2 := by
    cases h : b i <;> simp [momentum,signedNumerator,h]
  simp [hh]

/-- Each choice has the actual minus character after a full axis
winding: n*p_mu is plus or minus pi, not zero as on a periodic axis. -/
theorem ap_full_winding (n : ℕ) [NeZero n] (b : APOrbit) (i : Fin 4) :
    Complex.exp (Complex.I * ((n:ℂ) * (momentum n b i : ℂ))) = -1 := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  by_cases h : b i
  · have hm : (n:ℂ) * (momentum n b i : ℂ) = (Real.pi:ℂ) := by
      simp [momentum,signedNumerator,h]
      field_simp
    rw [hm, mul_comm, Complex.exp_pi_mul_I]
  · have hm : (n:ℂ) * (momentum n b i : ℂ) = -(Real.pi:ℂ) := by
      simp [momentum,signedNumerator,h]
      field_simp
    rw [hm,mul_neg,mul_comm Complex.I,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num

/-- Exact plane wave in the actual finite Site coordinate. -/
def phase1 {n : ℕ} (b : APOrbit) (i : Fin 4) (k : Fin n) : ℂ :=
  Complex.exp (Complex.I * ((k.val:ℂ) * (momentum n b i : ℂ)))

theorem actual_axis_same {n : ℕ} [NeZero n] (x : Site n) (i : Fin 4) :
    coord (advance x i) i = coord x i + 1 := by
  fin_cases i <;> simp [coord,advance]

theorem actual_axis_other {n : ℕ} [NeZero n] (x : Site n) (i j : Fin 4)
    (h : j ≠ i) : coord (advance x i) j = coord x j := by
  fin_cases i <;> fin_cases j <;> simp_all [coord,advance]

theorem ap_phase_step {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (b : APOrbit) (i : Fin 4) (k : Fin n) :
    (if k.val+1=n then (-1:ℂ) else 1) * phase1 b i (k+1) =
      Complex.exp (Complex.I*(momentum n b i:ℂ)) * phase1 b i k := by
  have hone : ((1:Fin n).val) = 1 := by
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  by_cases h : k.val+1=n
  · have hz : (k+1).val=0 := by
      rw [Fin.val_add,hone,h]
      simp
    have hh : (k.val:ℂ)+1=(n:ℂ) := by exact_mod_cast h
    simp only [if_pos h,phase1,hz,Nat.cast_zero,zero_mul,mul_zero,
      Complex.exp_zero,mul_one]
    rw [← Complex.exp_add,← ap_full_winding n b i]
    congr 1
    rw [← hh]
    ring
  · have hk : k.val+1<n := by
      have hlt := k.isLt
      omega
    have hz : (k+1).val=k.val+1 := by
      rw [Fin.val_add,hone,Nat.mod_eq_of_lt hk]
    simp only [if_neg h,one_mul,phase1,hz,Nat.cast_add,Nat.cast_one]
    rw [← Complex.exp_add]
    congr 1
    ring

def actualPlaneWave {n : ℕ} (b : APOrbit) (x : Site n) : ℂ :=
  ∏ i : Fin 4, phase1 b i (coord x i)

/-- The genuine native spinSeam times the advance wave is exactly
the elementary phase of the AP momentum, including wraparound. -/
theorem actual_seam_phase {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (b : APOrbit) (x : Site n) (μ : Fin 4) :
    spinSeam x μ * actualPlaneWave b (advance x μ) =
      Complex.exp (Complex.I*(momentum n b μ:ℂ)) * actualPlaneWave b x := by
  classical
  have hrest :
      (∏ i ∈ (Finset.univ : Finset (Fin 4)).erase μ,
        phase1 b i (coord (advance x μ) i)) =
      ∏ i ∈ (Finset.univ : Finset (Fin 4)).erase μ,
        phase1 b i (coord x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [actual_axis_other x μ i (Finset.mem_erase.mp hi).1]
  have hleft := Finset.prod_erase_mul (Finset.univ : Finset (Fin 4))
    (fun i => phase1 b i (coord (advance x μ) i)) (Finset.mem_univ μ)
  have hright := Finset.prod_erase_mul (Finset.univ : Finset (Fin 4))
    (fun i => phase1 b i (coord x i)) (Finset.mem_univ μ)
  unfold actualPlaneWave spinSeam
  rw [← hleft,← hright,hrest,actual_axis_same]
  have hm := ap_phase_step hn b μ (coord x μ)
  linear_combination
    (∏ i ∈ (Finset.univ : Finset (Fin 4)).erase μ, phase1 b i (coord x i)) * hm

/-- Exact physical equation row at the massive regulator; no inverse
or fitted vacuum divisor is used. -/
theorem actual_equation_increment {n : ℕ} [NeZero n] (a m : ℝ)
    (U : Config n) (f : Slot n → ℂ) (i : Slot n) :
    equationRow a m U f i = equationRow a 0 U f i +
      (m:ℂ) * (((a * Real.sqrt a:ℝ):ℂ) *
        ∑ j : Slot n, f j * ((1-overlap U) j i)) := by
  have h0 : massive U (0:ℝ) = overlap U := by simp [massive]
  unfold equationRow
  rw [massive_exact_increment U m,h0]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  have ht : (∑ j : Slot n, f j * ((m:ℂ) * (1-overlap U) j i)) =
      (m:ℂ) * ∑ j : Slot n, f j * (1-overlap U) j i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [ht]
  ring

/-- The flat physical link field, not the independent spin seam. -/
def flatConfig (n : ℕ) : Config n := fun _ => 1

theorem actual_flat_shift_entry {n : ℕ} [NeZero n] (μ : Fin 4)
    (i j : Slot n) :
    shift (flatConfig n) μ i j =
      if j=(advance i.1 μ,i.2.1,i.2.2) then spinSeam i.1 μ else 0 := by
  classical
  rcases i with ⟨x,s,c⟩
  rcases j with ⟨y,t,d⟩
  have hc (a b : Fin 3) : (adjColor (1:SU2) a b:ℂ) = if a=b then 1 else 0 := by
    simpa [XuGap.ActualU1AdjointAlgebraU01.adMatrix,Matrix.one_apply] using
      congrArg (fun M => M a b) XuGap.ActualU1AdjointAlgebraU01.adjoint_one
  by_cases h₁ : y=advance x μ
  · by_cases h₂ : s=t
    · subst t
      by_cases h₃ : c=d
      · subst d
        simp [shift,flatConfig,hc,h₁]
      · have h₃' : d≠c := Ne.symm h₃
        simp [shift,flatConfig,hc,h₁,h₃,h₃']
    · have h₂' : t≠s := Ne.symm h₂
      simp [shift,h₁,h₂,h₂']
  · simp [shift,h₁]

/-- For any spin/color fiber, the actual flat native shift acts by
the *actual* AP phase. The seam is in shift, and the wave contains
the finite Site coordinates, so this checks their conventions together. -/
theorem actual_flat_shift_mode {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (b : APOrbit) (μ : Fin 4) (f : Fin 4 × Fin 3 → ℂ) (i : Slot n) :
    Matrix.mulVec (shift (flatConfig n) μ)
      (fun j : Slot n => actualPlaneWave b j.1 * f j.2) i =
        Complex.exp (Complex.I*(momentum n b μ:ℂ)) *
          (actualPlaneWave b i.1 * f i.2) := by
  classical
  simp only [Matrix.mulVec,dotProduct,actual_flat_shift_entry,ite_mul,zero_mul]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
  rw [← mul_assoc,actual_seam_phase hn b i.1 μ,mul_assoc]

#print axioms U07ActualMassRow.actual_equation_increment
#print axioms U07ActualMassRow.actual_flat_shift_mode
#print axioms U07ActualMassRow.actual_seam_phase
#print axioms U07ActualMassRow.chargeSpin_entries
#print axioms U07ActualMassRow.localQuadratic_eq_signed
#print axioms U07ActualMassRow.fullQuadratic_eq_signed
#print axioms U07ActualMassRow.massive_exact_increment
#print axioms U07ActualMassRow.majorana_exact_increment
#print axioms U07ActualMassRow.orbit_card
#print axioms U07ActualMassRow.antipode_ne
#print axioms U07ActualMassRow.ap_full_winding
end U07ActualMassRow
