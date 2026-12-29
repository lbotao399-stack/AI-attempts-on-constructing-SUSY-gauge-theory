import PairOrder
import PairSum

/-!
# Anticommutators at distinct indices
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {g : ℕ → Test} {m n : I → ℕ} {v : T.U.smooth}

def anti (T : Theory) (g : ℕ → Test) (x y : Row) (m n : ℕ) :=
  localized T g x m * localized T g y n + localized T g y n * localized T g x m

theorem anti_limit (h : Inputs T p R g) (x y : Row)
    (left : Tendsto m f atTop) (right : Tendsto n f atTop)
    (apart : ∀ᶠ i in f, m i ≠ n i) (hv : v ∈ T.localVectors) (k : ℕ) :
    Tendsto (fun i => (graph T).p k (anti T g x y (m i) (n i) v -
      (charge T x * charge T y + charge T y * charge T x) v)) f (nhds 0) :=
  sum_limit (T := T) k (two_limit h x y left right apart hv k)
    (two_limit h y x right left (apart.mono fun _ a => a.symm) hv k)

#print axioms LocalCharge.anti
#print axioms LocalCharge.anti_limit
end LocalCharge
