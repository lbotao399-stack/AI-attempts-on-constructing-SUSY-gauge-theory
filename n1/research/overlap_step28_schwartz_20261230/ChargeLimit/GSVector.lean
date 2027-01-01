import ChargeLimit.GSEven

/-! Ordinary small-amplitude limits of the unsubtracted real periodic determinants, with both matrix factors nonsingular near the origin. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Secant

open Matrix
open Screening (Sites mesh mesh_pos)
open RealWave (R W G Q energy link corners waves)
variable {N : ℕ+} {i j a b k l : Fin 4} {c : Root}
  {x y : Lattice N} {h t m : ℝ} {f : Sites N} {s : Bool}

def shape (N : ℕ+) (j : Fin 4) (s : Bool) := Screening.shape (opposite N) j s

def live (N : ℕ+) (i j : Fin 4) (h t : ℝ) :=
  ∀ s c, (G (shape N j s) i c h t).det ≠ 0 ∧ (Q (shape N j s) i c h t).det ≠ 0

def sum (N : ℕ+) (i j : Fin 4) (h t : ℝ) :=
  energy (shape N j false) i h t + energy (shape N j true) i h t

lemma live_near (N : ℕ+) (i j : Fin 4) (hh : h ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, live N i j h t := by
  simpa only [live,shape,RealWave.first] using RealWave.regular N i j hh 1

lemma one_path (N : ℕ+) (i j : Fin 4) (hh : h ≠ 0) (s : Bool) :
    Tendsto (fun t => energy (shape N j s) i h t / t^2) (𝓝[≠] 0)
      (𝓝 (Screening.quad (energy (shape N j s) i h))) := by
  have hp : ContDiffAt ℝ 2 (energy (shape N j s) i h) 0 := by
    rw [shape,← RealWave.first]
    exact RealWave.twice_energy N i j hh 1 s
  have ht := Thermal.Vacuum.quadratic hp (stationary hp (even _ _ _))
  rw [show iteratedDeriv 2 (energy (shape N j s) i h) = deriv (deriv (energy (shape N j s) i h)) by
    rw [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]] at ht
  simpa only [zero,sub_zero,Screening.quad,smul_eq_mul,div_eq_inv_mul,mul_one] using! ht

theorem variation (N : ℕ+) (i j : Fin 4) (hh : h ≠ 0) :
    Tendsto (fun t => sum N i j h t / t^2) (𝓝[≠] 0) (𝓝 (waves N i j h)) := by
  simp only [sum,add_div]
  exact (one_path N i j hh false).add (one_path N i j hh true)

end ChargeLimit.VectorLoop.Secant
