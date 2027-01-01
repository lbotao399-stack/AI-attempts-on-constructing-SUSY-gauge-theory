import ChargeLimit.WhitneyCorners
import ChargeLimit.WhitneyStrip

/-! A single coarse test against the four translated tiles recovers
its pairing with the piecewise constant fine table exactly. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

def base (b : Bit) (i j : Fin 4) := lo (lo b i) j

lemma count (Z : Faces (N*2)) (x : Sites N) (h : i ≠ j) :
    ∑ b : Bit, flux Z (offset (base b i j)) i j x =
      4 * ∑ b, Z i j (node x b) := by
  have he (b : Bit) : flux Z (offset (base b i j)) i j x =
      sweep i (sweep j (fun c => Z i j (node x c))) b := each (Z i j) x b h
  simp only [he,sum_sweep]
  ring

theorem anchor (f : Scalar N) (Z : Faces (N*2)) (h : i ≠ j) :
    ∑ b : Bit, dot f (flux Z (offset (base b i j)) i j) =
      4 * ∑ b : Bit, dot f (slice (Z i j) (offset b)) := by
  simp only [dot]
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun b x => f x * slice (Z i j) (offset b) x),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,count _ x h,mul_left_comm]
  rfl

end ChargeLimit.Whitney
