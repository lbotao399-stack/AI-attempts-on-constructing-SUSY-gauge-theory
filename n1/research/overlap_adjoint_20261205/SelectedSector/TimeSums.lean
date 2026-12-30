import SelectedSector.SineWindow

/-! Finite complex linear combinations at integer multiples of
one fixed physical time step. No independent field at a momentum
or at an energy cutoff is added to the measurement alphabet. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

def meshTime (n : ℕ) (k : ℤ) : FourMomentum :=
  (k:ℝ) • ((1/((n:ℝ)+1)) • coordinateAxis 0)

def timeSums (n : ℕ) : Submodule ℂ (FourMomentum → ℂ) :=
  Submodule.span ℂ (range (fun k : ℤ => translationWave (meshTime n k)))

theorem mesh_mem (n : ℕ) (k : ℤ) : translationWave (meshTime n k) ∈ timeSums n :=
  Submodule.subset_span (mem_range_self k)

theorem constant_mem (n : ℕ) (c : ℂ) : (fun _ => c) ∈ timeSums n := by
  have e : (fun _ : FourMomentum => c) = c • translationWave (meshTime n 0) := by
    funext p
    simp [meshTime,translationWave_zero]
  rw [e]
  exact (timeSums n).smul_mem c (mesh_mem n 0)

variable {n : ℕ} {f g : FourMomentum → ℂ}

theorem mesh_times (k : ℤ) (h : f ∈ timeSums n) :
    translationWave (meshTime n k) * f ∈ timeSums n := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    have e : translationWave (meshTime n k) * translationWave (meshTime n j) =
        translationWave (meshTime n (k+j)) := by
      funext p
      simp only [Pi.mul_apply,meshTime,Int.cast_add,add_smul,translationWave_add]
    rw [e]
    exact mesh_mem _ _
  | zero => simp
  | add _ _ _ _ a b => rw [mul_add]; exact (timeSums n).add_mem a b
  | smul c _ _ a => rw [mul_smul_comm]; exact (timeSums n).smul_mem c a

theorem times_mem (h : f ∈ timeSums n) (k : g ∈ timeSums n) : f*g ∈ timeSums n := by
  induction h using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact mesh_times i k
  | zero => simp
  | add _ _ _ _ a b => rw [add_mul]; exact (timeSums n).add_mem a b
  | smul c _ _ a => rw [smul_mul_assoc]; exact (timeSums n).smul_mem c a

theorem time_power (h : f ∈ timeSums n) (k : ℕ) : f^k ∈ timeSums n := by
  induction k with
  | zero => rw [pow_zero]; exact constant_mem n 1
  | succ k ih => rw [pow_succ]; exact times_mem ih h

theorem time_polynomial {q : FourMomentum → ℝ} (h : (fun p => (q p:ℂ)) ∈ timeSums n)
    (P : Polynomial ℝ) : (fun p => Complex.ofReal (P.eval (q p))) ∈ timeSums n := by
  induction P using Polynomial.induction_on' with
  | add P Q h₁ h₂ =>
    simp only [Polynomial.eval_add,Complex.ofReal_add]
    exact (timeSums n).add_mem h₁ h₂
  | monomial k c =>
    simp only [Polynomial.eval_monomial,Complex.ofReal_mul,Complex.ofReal_pow]
    exact times_mem (constant_mem n (c:ℂ)) (time_power h k)

theorem time_sine (n : ℕ) (d : ℝ) :
    (fun p : FourMomentum => (Real.sin ((1/((n:ℝ)+1)) * (p.1-d)):ℂ)) ∈ timeSums n := by
  let t := 1/((n:ℝ)+1)
  have e (s : ℝ) (hs : translationWave (s • coordinateAxis 0) ∈ timeSums n) :
      (fun p : FourMomentum => timePhase (p.1-d) s) ∈ timeSums n := by
    have he : (fun p : FourMomentum => timePhase (p.1-d) s) =
        (fun _ => timePhase (-d) s) * translationWave (s • coordinateAxis 0) := by
      funext p
      rw [Pi.mul_apply,axis_wave,component_zero,timePhase,timePhase,timePhase,←Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he]
    exact times_mem (constant_mem _ _) hs
  have a := e (-t) (by simpa [meshTime,t] using mesh_mem n (-1))
  have b := e t (by simpa [meshTime,t] using mesh_mem n 1)
  convert times_mem ((timeSums n).sub_mem a b) (constant_mem n (Complex.I/2)) using 1
  funext p
  simp only [Pi.mul_apply,Pi.sub_apply,Complex.ofReal_sin,Complex.sin,timePhase,t,neg_mul,
    Complex.ofReal_neg]
  ring

#print axioms XuGap.SelectedSector.meshTime
#print axioms XuGap.SelectedSector.timeSums
#print axioms XuGap.SelectedSector.mesh_mem
#print axioms XuGap.SelectedSector.constant_mem
#print axioms XuGap.SelectedSector.mesh_times
#print axioms XuGap.SelectedSector.times_mem
#print axioms XuGap.SelectedSector.time_power
#print axioms XuGap.SelectedSector.time_polynomial
#print axioms XuGap.SelectedSector.time_sine
end XuGap.SelectedSector
