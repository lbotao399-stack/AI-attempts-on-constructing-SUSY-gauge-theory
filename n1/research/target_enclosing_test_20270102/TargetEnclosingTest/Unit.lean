import TargetEnclosingTest.Dilation

/-! The tensor has degree zero under simultaneous scaling of all centers and the separation radius. The identity keeps the same finite index set. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
variable (A : Finset J) (x : J → E4) {r : ℝ} (p : 0 < r) (a : I4 → ℂ)

theorem scaled_slope (i j k : I4) :
    Scaled r 1 (d k (curl (potential A x p a) i j))
      (d k (curl (potential A (r⁻¹ • x) zero_lt_one a) i j)) := by
  have m := (scaled_curl A x p a i j).derivative k
  rwa [div_self (by exact_mod_cast p.ne' : (r:ℂ) ≠ 0)] at m

theorem scaled_w (j : I4) :
    Scaled r 1 (w (potential A x p a) j)
      (w (potential A (r⁻¹ • x) zero_lt_one a) j) :=
  scaled_sum fun i => scaled_slope A x p a i j i

theorem scaled_tensor (i j k : I4) :
    Scaled r 1 (tensor A x p a i j k)
      (tensor A (r⁻¹ • x) zero_lt_one a i j k) :=
  Scaled.times (1/2) <| ((Scaled.times 3 (scaled_slope A x p a i j k)).sub
    (Scaled.times (delta i k) (scaled_w A x p a j))).add
      (Scaled.times (delta j k) (scaled_w A x p a i))

theorem jet_scale (i j k : I4) (t : List I4) (y : E4) :
    ‖jet t (tensor A x p a i j k) y‖ = (r⁻¹)^t.length *
      ‖jet t (tensor A (r⁻¹ • x) zero_lt_one a i j k) (r⁻¹ • y)‖ := by
  rw [(scaled_tensor A x p a i j k).list t y,norm_mul,norm_pow,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg p.le]

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.scaled_slope
#print axioms TargetEnclosingTest.scaled_w
#print axioms TargetEnclosingTest.scaled_tensor
#print axioms TargetEnclosingTest.jet_scale
