import SelectedSector.ScalarWindows
import SelectedSector.TimeSums
import XuGap.DampSymbol

/-! A finite time lattice for each approximation. The coefficients
do not depend on any central sample, spectral law, or word.
The bound is on the multiplier, with no claim on the sum of the
absolute values of its Fourier coefficients. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

def timeSymbol (n : ℕ) (a : ℤ →₀ ℂ) : FourMomentum → ℂ :=
  Finsupp.linearCombination ℂ (fun k => translationWave (meshTime n k)) a

structure TimeWeights (m : ℕ) (e : ℝ) where
  a : ℕ → ℤ →₀ ℂ
  bound : ∀ n p, ‖timeSymbol n (a n) p‖ ≤ 4
  limit : ∀ p, Tendsto (fun n => timeSymbol n (a n) p) atTop
    (𝓝 (energySymbol e p * dampSymbol m p))

theorem weights_exist (m : ℕ) (e : ℝ) : Nonempty (TimeWeights m e) := by
  obtain ⟨P,hP,lP⟩ := moving_polynomials ramp
    (fun _ => by unfold ramp; fun_prop) ramp_mem
  obtain ⟨Q,hQ,lQ⟩ := moving_polynomials (fun _ => scalarDamping m)
    (fun _ => scalarDamping.continuous m) (fun _ => scalarDamping.mem m)
  let f (d : ℝ) (n : ℕ) (p : FourMomentum) := Real.sin (1/((n:ℝ)+1)*(p.1-d))
  have hf (d : ℝ) (n : ℕ) (p : FourMomentum) : f d n p ∈ Icc (-1:ℝ) 1 :=
    ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  let k (n : ℕ) (p : FourMomentum) :=
    Complex.ofReal ((P n).eval (f e n p)) * Complex.ofReal ((Q n).eval (f 0 n p))
  have hk (n : ℕ) : ∃ a : ℤ →₀ ℂ, timeSymbol n a = k n := by
    change k n ∈ LinearMap.range (Finsupp.linearCombination ℂ
      (fun j => translationWave (meshTime n j)))
    rw [Finsupp.range_linearCombination]
    exact times_mem (time_polynomial (time_sine n e) (P n))
      (time_polynomial (time_sine n 0) (Q n))
  choose a ha using hk
  refine ⟨⟨a,fun n p => ?_,fun p => ?_⟩⟩
  · rw [ha]
    unfold k
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul (hP _ _ (hf _ _ _)) (hQ _ _ (hf _ _ _)) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  simp_rw [ha]
  have hp := (lP (p.1-e) _ (closed_window _)).ofReal
  have hq := (lQ (p.1-0) _ ((scalarDamping.continuous m).continuousAt.tendsto.comp
    (sine_energy (p.1-0)))).ofReal
  simpa only [k,f,sub_nonpos,sub_zero,Function.comp_def,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero,energySymbol,dampSymbol,scalarDamping] using hp.mul hq

def weights (m : ℕ) (e : ℝ) := Classical.choice (weights_exist m e)

#print axioms XuGap.SelectedSector.timeSymbol
#print axioms XuGap.SelectedSector.TimeWeights
#print axioms XuGap.SelectedSector.weights_exist
#print axioms XuGap.SelectedSector.weights
end XuGap.SelectedSector
