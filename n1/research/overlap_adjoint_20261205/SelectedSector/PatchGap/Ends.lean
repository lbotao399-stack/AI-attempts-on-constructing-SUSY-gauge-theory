import PatchGap.Tangent
import PatchGap.Square

/-! Gauge equivariance along every composable signed walk, through all revisits and seam crossings. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualU1GaugeAdmissionU01 Matrix

variable [NeZero n] (g : Site n → SU2) (V : Config n) (z : Coordinate n)

def path : List (Link n × Bool) → Site n → Site n → Prop
  | [], x, y => x = y
  | e :: p, x, y => start e = x ∧ path p (finish e) y

theorem path_gauge {p : List (Link n × Bool)} {x y : Site n} (hp : path p x y) :
    word (gauge g V) p = wrap (g x) (g y) (word V p) ∧
    ∑ i, rot (g z.1.1) i z.2 • linear (gauge g V) (z.1,i) p =
      wrap (g x) (g y) (linear V z p) := by
  induction p generalizing x with
  | nil =>
    change x = y at hp
    subst x
    simp [word,linear,wrap,fund_unitaryR]
  | cons e p ih =>
    obtain ⟨h₁,h₂⟩ := hp
    subst x
    obtain ⟨k,t⟩ := ih h₂
    constructor
    · rw [word,word,k,gauge_value,wrap_mul]
    simp only [linear,k,gauge_value]
    rw [joined,gauge_tangent,t,wrap_mul,wrap_mul,wrap_add]

open ActualNativeLocalGapRow851 ActualNativeAdditiveAxialCurl851

theorem square_closed (p : CurlRead n) : path (loop p) p.1 p.1 := by
  simp [loop,path,start,finish,advance_comm p.1 p.2.1 p.2.2]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.path
#print axioms XuGap.PatchGap.path_gauge
#print axioms XuGap.PatchGap.square_closed
