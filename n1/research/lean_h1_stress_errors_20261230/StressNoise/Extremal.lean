import StressNoise.Estimate

/-! A sharp perturbation realized by nonnegative quadratics. The coefficient is valid at every finite window including zero. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.StressNoise

set_option maxHeartbeats 600000

open XuGap.VacuumStress Calibration

def base (k : ℝ) : Curve := ⟨1/4,(k+1)/4,(k+1)^2/4⟩

def edge (k δ : ℝ) : Curve :=
  ⟨1/4 + 2*δ,(k+1)/4 - 4*δ,(k+1)^2/4 + 7*δ⟩

def read (p : Curve) : Triple := ⟨quad p 1,quad p 2,quad p 3⟩

theorem read_eq (p : Curve) : fit (read p) = p := recover_curve p

theorem family (k δ x : ℝ) :
    quad (edge k δ) x = (x+k+1)^2/4 + δ * (2*(x-2)^2 - 1) := by
  unfold edge quad
  ring

theorem edge_nn {k δ : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ δ) (hs : δ ≤ 1/4)
    (x : ℝ) : 0 ≤ quad (edge k δ) x := by
  rw [family]
  rcases le_total x 0 with h|h
  · exact add_nonneg (by positivity) (mul_nonneg hd (by nlinarith [sq_nonneg x]))
  · nlinarith [sq_nonneg (x+k),mul_nonneg hd (sq_nonneg (x-2))]

theorem edge_accuracy (k : ℝ) {δ : ℝ} (hd : 0 ≤ δ) :
    accurate (read (edge k δ)) (base k) δ := by
  unfold accurate read edge base quad
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> apply abs_le.mpr <;> constructor <;> linarith

theorem edge_low {k δ : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ δ)
    (hb : (4*k+8)*δ ≤ 1/2) :
    lowest (edge k δ) k = 1/4 + δ * gain k := by
  have h₀ : quad (edge k δ) (-k) = 1/4 + δ * gain k := by
    rw [family]
    unfold gain
    ring
  rw [← h₀]
  refine le_antisymm (lowest_le _ (by rw [abs_neg,abs_of_nonneg hk])) ?_
  obtain ⟨x,hx,h⟩ := realized (edge k δ) hk
  rw [h,family,family]
  have ht := mul_nonneg (show 0 ≤ 1/2-(4*k+8)*δ from sub_nonneg.mpr hb)
    (show 0 ≤ x+k by linarith [(abs_le.mp hx).1])
  have hu := mul_nonneg (show 0 ≤ 1/4+2*δ by linarith) (sq_nonneg (x+k))
  linarith only [ht,hu]

theorem base_low {k : ℝ} (hk : 0 ≤ k) : lowest (base k) k = 1/4 := by
  have h : edge k 0 = base k := by simp [edge,base]
  simpa only [h,zero_mul,add_zero] using edge_low hk (le_refl (0:ℝ)) (by simp)

#print axioms XuGap.StressNoise.base
#print axioms XuGap.StressNoise.edge
#print axioms XuGap.StressNoise.read
#print axioms XuGap.StressNoise.read_eq
#print axioms XuGap.StressNoise.family
#print axioms XuGap.StressNoise.edge_nn
#print axioms XuGap.StressNoise.edge_accuracy
#print axioms XuGap.StressNoise.edge_low
#print axioms XuGap.StressNoise.base_low

end XuGap.StressNoise
