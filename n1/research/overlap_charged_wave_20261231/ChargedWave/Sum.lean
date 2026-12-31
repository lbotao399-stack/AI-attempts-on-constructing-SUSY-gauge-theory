import ChargedWave.Direction
import ChargedWave.Window

/-! One real even column gives a scalar on the original lattice. The determinant uses the same named sum in its two ordered slots. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

variable {tr : Trajectory} (R : Renormalization tr) (n : Names)
  (f g : Test) (h : ℝ) (m i N : ℕ)

def total (n : Names) : Label := n.φ + n.φb

theorem total_mem : InPlane n (total n) := ⟨1,1,by simp [total]⟩

def scalar (u : ℝ) : ℂ :=
  measured R f g h m i N (evenMode u n.φ n.φb) (evenMode u n.φ n.φb)

def rawSum (z : Shift) :=
  ‖detPair R z (total n) (total n) (dilate (radius h m) f) (dilate (radius h m) g) i N‖

theorem scalar_cost (z : Shift) (u : ℝ) :
    u^2 * rawSum R n f g h m i N z =
      ‖scalar R n f g h m i N u‖ * scale tr h m i N := by
  rw [rawSum, priced, ← measured_apply, scalar]
  simp only [evenMode, total, map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  simp only [← mul_assoc, ← sq, sq_abs]

theorem sum_forward (l : Chart) :
    (finite R n f g h l m i N).plus =
      scalar R n f g h m i N (weight (l.step i N) (l.tier m) Step.even) := by
  simp only [finite, channels, plus_prod, scalar]

end ChargedWave

#print axioms ChargedWave.total_mem
#print axioms ChargedWave.scalar_cost
#print axioms ChargedWave.sum_forward
