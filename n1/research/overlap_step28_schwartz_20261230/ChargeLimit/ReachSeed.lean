import ChargeLimit.ReachDistance
import ChargeLimit.ShellDecay
import ChargeLimit.GreenTangent

/-! The coarse coordinate basis enters the stationary solve at the actual crossing link. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}
open Haar (Edge straight)
open Chart (seed unit encode)
open FreeHessian (I idx inverse)
variable {D M K : ℝ}

abbrev Coarse (N : ℕ+) := Edge N × Fin 3

def cross (N : ℕ+) : Coarse N ↪ Index N where
  toFun a := (straight N a.1,a.2)
  inj' _ _ h := Prod.ext ((straight N).injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

def spike (a : Coarse N) : Tree.Links N :=
  fun b i x => if a = ((x,i),b) then 1 else 0

lemma seed_eq (a : Coarse N) : seed N (spike a) = unit (cross N a) := by
  funext i
  rw [Chart.component,Chart.unit]
  split
  · next h =>
      rw [spike]
      have he : i = cross N (h.choose,i.2) := Prod.ext h.choose_spec.symm rfl
      simp only [Prod.mk.eta,show cross N a = i ↔ a = (h.choose,i.2) from
        ⟨fun H => (cross N).injective (H.trans he),
          fun H => (congrArg (cross N) H).trans he.symm⟩]
  · next h =>
      rw [if_neg]
      intro he
      apply h
      exact ⟨a.1,congrArg Prod.fst he⟩

def lift (a : Coarse N) := encode (Forest.optimum N (spike a))

lemma lift_eq (L : Bounds c) (a : Coarse N) :
    lift a = L.response L.zero_le L.origin (unit (cross N a)) := by
  rw [lift,← L.identify,seed_eq]

lemma pulse_vanish (h : ¬ Near n x y) : ∀ i, Near n x i → unit y i = 0 := by
  intro i hi
  rw [Chart.unit,if_neg (show y ≠ i from fun e => h (e.symm ▸ hi))]

end ChargeLimit.LocalResponse
