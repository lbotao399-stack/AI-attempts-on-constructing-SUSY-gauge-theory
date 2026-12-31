import TargetProductReadings.Boxes

/-! Actual target fields, with one row of the prescribed mixing matrix per source. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {N : ℕ+} {c : SU2 → ℝ} {k : ℕ}

def marked (Z : Matrix Paper.Field Paper.Field ℂ) (l : Paper.Field)
    (x : Lattice N) (U : GaugeField (N*2)) : Grassmann N :=
  ∑ m, Z l m • latticeField x U m

def rawWord (Z : Matrix Paper.Field Paper.Field ℂ) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) (U : GaugeField (N*2)) : Grassmann N :=
  (List.ofFn fun i => marked Z (l i) (x i) U).prod

def smear (a : ℝ) (Z : Matrix Paper.Field Paper.Field ℂ) (l : Paper.Field)
    (f : Space → ℂ) (U : GaugeField (N*2)) : Grassmann N :=
  ∑ x : Lattice N, ((a:ℂ)^4 * f (position a x)) • marked Z l x U

def insertions (a : ℝ) (Z : Matrix Paper.Field Paper.Field ℂ) (l : Fin k → Paper.Field)
    (f : Fin k → Space → ℂ) (U : GaugeField (N*2)) : Grassmann N :=
  (List.ofFn fun i => smear (N := N) a Z (l i) (f i) U).prod

def markWeight (a : ℝ) (f : Fin k → Space → ℂ) (x : Fin k → Lattice N) : ℂ :=
  (a:ℂ)^(4*k) * ∏ i, f i (position a (x i))

theorem markWeight_eq (a : ℝ) (f : Fin k → Space → ℂ) (x : Fin k → Lattice N) :
    (∏ i, (a:ℂ)^4 * f i (position a (x i))) = markWeight a f x := by
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
  rfl

end
end TargetReconstruction.UniformOrder
