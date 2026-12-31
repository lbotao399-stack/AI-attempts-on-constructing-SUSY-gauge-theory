import ChargeLimit.ScalarControl

/-! Selection from disk bounds with no input integral estimate.
The excluded set is exactly the zero set of the given scalar. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Selection
variable {a b x y d k V : ℝ} {r e : ℝ → ℝ}
variable {R D K : ℝ} {e₀ H : ℝ → ℝ} {f : ℂ → ℂ}

structure Trial (a b R D K : ℝ) where
  denominator : ℂ → ℂ
  ratio : ℝ → ℝ
  energy : ℝ → ℝ
  deficit : ℝ → ℝ
  size : ℝ
  slope : ℝ
  size_pos : 0 < size
  slope_pos : 0 < slope
  scalar : Scalar a b R D K denominator energy deficit
  cap : ∀ x ∈ Icc a b, ratio x ≤ 1
  cont : ContinuousOn ratio (Icc a b)
  derivative : ∀ x ∈ Ioo a b, 0 < ratio x →
    HasDerivAt ratio (-(slope*size) * energy x * ratio x) x

namespace Trial
variable (T : Trial a b R D K)

def box : Box a b where
  ratio := T.ratio
  energy := T.energy
  deficit := T.deficit
  size := T.size
  slope := T.slope
  size_pos := T.size_pos
  slope_pos := T.slope_pos
  cap := T.cap
  rate := ⟨T.cont,T.scalar.integrable,T.derivative⟩

def accepted (x : ℝ) : Prop := T.denominator x ≠ 0

variable (F : ℕ → ℕ → Trial a b R D K)

def boxes (i l : ℕ) := (F i l).box
def domain (i l : ℕ) := (F i l).accepted

theorem exponential : Deficit (boxes F) (domain F) (Disk.exponent D) K (36*R) where
  positive := Disk.exponent_pos (F 0 0).scalar.slack
  cost := (F 0 0).scalar.constant
  bound := mul_nonneg (by norm_num) (F 0 0).scalar.radius.le
  accepted i l := (F i l).scalar.moment.1
  energy i l := (F i l).scalar.energy
  integrable i l := (F i l).scalar.moment.2.1
  moment i l := (F i l).scalar.moment.2.2

variable {m : ℕ} {ρ lo hi : ℝ} (h : Matching (boxes F) m ρ lo hi)
    (g : Sign (boxes F) (domain F))
include h g

theorem select (l : ℕ → ℕ → ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioc a b), Common (boxes F) (domain F) x l :=
  h.select (exponential F) g l

theorem zero (l : ℕ → ℕ → ℕ) :
    ∃ x ∈ Ioc a b, (∀ i j, (F i j).denominator x ≠ 0) ∧
      ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ j,
        (∃ C, ∀ n, (F (i n) (l j (i n))).deficit x ≤ C) ∧
        Tendsto (fun n => (F (i n) (l j (i n))).energy x) atTop (𝓝 0) := by
  obtain ⟨x,hx,hd,i,hi,hs⟩ := h.choose (exponential F) g l
  refine ⟨x,hx,hd,i,hi,fun j => ⟨?_,(hs j).energy⟩⟩
  obtain ⟨C,_,hc⟩ := hs j
  exact ⟨C,fun n => (hc n).1⟩

end Trial
end ChargeLimit.Selection
