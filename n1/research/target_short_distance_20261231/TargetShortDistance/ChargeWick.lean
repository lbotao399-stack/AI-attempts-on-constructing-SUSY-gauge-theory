import TargetShortDistance.Chiral
import TargetShortDistance.Spin
import TargetShortDistance.ReflectedFree

/-! The charged Wick tensor from the two literal chiral matrices and three colours. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

abbrev Cov := Fin 4 → Fin 4 → ℂ

def exchange (S : Cov) (i k r t : Fin 4) : ℂ :=
  S i t * S k r - S i r * S k t

/-- Same-point subtractions remove the internal pair. The other two
contractions carry opposite fermionic signs. -/
def bilinearWick (S : Cov) (a b : Bool) : ℂ :=
  3 * ∑ i, ∑ k, chiral a i k * ∑ r, ∑ t, chiral b r t * exchange S i k r t

theorem bilinear_formula (S : Cov) (a b : Bool) :
    bilinearWick S a b = 12 * chirality a * chirality b *
      exchange S (firstSpin a) (nextSpin a) (firstSpin b) (nextSpin b) := by
  unfold bilinearWick
  rw [chiral_sum a (fun i k => ∑ r, ∑ t, chiral b r t * exchange S i k r t)]
  rw [chiral_sum b (exchange S _ _),chiral_sum b (exchange S _ _)]
  unfold exchange
  ring

def leftChiral (i : Fin 2) : Bool := decide (i ≠ 0)
def rightChiral (i : Fin 2) : Bool := decide (i = 0)

def freePlane (c : ℂ) : PlaneKernel := fun r x =>
  bilinearWick (propagator c (x 0) (x 1)) (leftChiral r.1) (rightChiral r.2)

theorem plane_regular (c : ℂ) : separatedPlane (freePlane c) := by
  intro u x e
  have h (i k : Fin 4) : ContinuousAt
      (fun z : Fin 2 → Space => propagator c (z 0) (z 1) i k) x :=
    (spin_cont _ e i k).comp (f := fun z : Fin 2 → Space => (z 0,z 1))
      ((continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt)
  unfold freePlane
  simp_rw [bilinear_formula]
  unfold exchange
  exact continuousAt_const.mul (((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _)))

theorem base_flip : flip base = time := by
  simp only [flip,base,PiLp.neg_apply]
  have h : time 3 = 1 := by simp [time]
  rw [h]
  change -time - (2 * -(1:ℝ)) • time = time
  module

theorem spot_prop (c : ℂ) (i j : Fin 4) :
    propagator c (flip base) base i j = c / 8 * temporal i j := by
  have e := spin_axis_entry c 1 (-1) (by norm_num) i j
  rw [base_flip]
  norm_num at e
  exact e

end
end TargetReconstruction.ShortTest
