import ChargeLimit.GRJoint

/-! Periodic Fourier labels, translation by one site, and the origins of all four plaquette insertions. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FlatGauge

open Matrix
open Infrared (z)
open FiniteDet (momentum coeff signal)
open Screening (Sites mesh)
open RealWave (R W G Q energy link corners)
variable {N : ℕ+} {i j a b m n p q : Fin 4} {c : Root}
  {k l x y : Lattice N} {h t : ℝ} {f g : Sites N}

def χ (k x : Lattice N) := signal (momentum k) x

lemma power (k : Lattice N) (a : Fin 4) (b : ZMod N.val) :
    z 1 (momentum k) a ^ (b+1).val =
      z 1 (momentum k) a * z 1 (momentum k) a ^ b.val := by
  have he : z 1 (momentum k) a = Screening.rootOf N ^ Propagator.label (k a) := by
    simp only [z,one_smul]
    change Screening.phaseOf ((momentum k) a) = _
    rw [FiniteDet.component,mul_comm,Screening.phaseOf,Screening.rootOf,Screening.phaseOf,
      ← Complex.exp_int_mul]
    push_cast
    rw [mul_assoc]
  have hr (n : ℕ) : z 1 (momentum k) a ^ n =
      (Screening.rootOf N ^ n) ^ Propagator.label (k a) := by
    rw [he,← zpow_natCast,← zpow_natCast (Screening.rootOf N),zpow_comm]
  rw [hr,hr,Screening.power,mul_zpow,he]

lemma step (k x : Lattice N) (a : Fin 4) :
    χ k (x + unitStep a) = z 1 (momentum k) a * χ k x := by
  let z₀ := z 1 (momentum k)
  let o := opposite N
  change Dispersion.wave o z₀ (x+unitStep a) = z₀ a * Dispersion.wave o z₀ x
  unfold Dispersion.wave
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ (fun j => z₀ j ^ (x j - o j - 1).val) (Finset.mem_univ a),
    Pi.add_apply,step_self,show x a + 1 - o a - 1 = x a - o a - 1 + 1 by abel,← mul_assoc]
  congr 1
  · exact power k a _
  exact Finset.prod_congr rfl fun j hj => by
    rw [Pi.add_apply,step_other (Finset.mem_erase.mp hj).1.symm,add_zero]

def origin (x : Lattice N) (m n : Fin 4) : Fin 4 → Lattice N :=
  ![x,x+unitStep m,x+unitStep n,x]

lemma insert (k x : Lattice N) (a m n p : Fin 4) :
    χ k x * leg 1 (momentum k) a m n p =
      leg 1 0 a m n p * χ k (origin x m n p) := by
  fin_cases p <;> simp [leg,origin,step,show z 1 0 = fun _ => 1 by
    funext i; simp [z,Dispersion.phase]] <;> ring

end ChargeLimit.VectorLoop.FlatGauge
