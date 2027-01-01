import ChargeLimit.ReachWeighted
import ChargeLimit.MIDLimit

/-! The external phase difference across a wrapped fine displacement. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.GaugeWave

open LocalResponse (Coarse steps cross spike kernel)
open Screening (probe shape tone mesh mesh_pos phaseOf rootOf)
open Fluctuation (gaugeForm)
variable {N : ℕ+} {i j : Fin 4} {x y cut : Lattice N} {c : SU2 → ℝ} {n : ℕ}

def strand (N : ℕ+) (i : Fin 4) : Lattice N ↪ Coarse N where
  toFun x := ((x,i),2)
  inj' _ _ h := (Prod.mk.inj (Prod.mk.inj h).1).1

def base (i : Fin 4) (x : Lattice N) := cross N (strand N i x)

def sep (i : Fin 4) (x y : Lattice N) := steps (base i x) (base i y)

lemma wrap (x y : Lattice N) (i j : Fin 4) :
    ∃ z : ℤ, -(sep i x y:ℤ) ≤ z ∧ z ≤ sep i x y ∧
      (((2:ℤ) * ((y j).val - (x j).val : ℤ) - z : ℤ) : ZMod (N*2:ℕ+).val) = 0 := by
  obtain ⟨w,h,e⟩ := LocalResponse.near (base i x) (base i y)
  refine ⟨w j,(h j).1,(h j).2,?_⟩
  have he := e j
  change (fineSite y + unitStep i : Paper.Lattice (N*2)) j = (fineSite x + unitStep i : Paper.Lattice (N*2)) j + (w j:ZMod (N*2:ℕ+).val) at he
  simp only [Pi.add_apply,fineSite] at he
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_ofNat] at he ⊢
  linear_combination he

lemma tone_eq (cut x : Lattice N) (j : Fin 4) :
    tone cut j x = phaseOf (mesh N * ((x j).val - (cut j).val - 1)) := by
  let a : ℤ := ((x j - cut j - 1).val:ℤ) - (x j).val + (cut j).val + 1
  have ha : (a:ZMod N.val) = 0 := by simp [a]; abel
  have he : mesh N * (x j - cut j - 1).val =
      mesh N * ((x j).val - (cut j).val - 1) + mesh N * (a:ℝ) := by
    simp only [a,Int.cast_one,Int.cast_add,Int.cast_sub,Int.cast_natCast]
    ring
  have eq (m : ℕ) : rootOf N ^ m = phaseOf (mesh N * m) := by
    rw [rootOf,phaseOf,phaseOf,← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [tone,eq,he,Screening.phase_add,Screening.integer N a ha,mul_one]

end ChargeLimit.GaugeWave
