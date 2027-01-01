import ChargeLimit.APField

/-! Expansion of the signed Wilson hopping term, with both orientations present. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N}

def term (i : Fin 4) (P : FieldOp N) :=
  1 - (1/2:ℝ) • (P + star P) + onSpin (gamma i) * ((1/2:ℝ) • (P - star P))

def step (i : Fin 4) (P Q : FieldOp N) :=
  -((1/2:ℝ) • (P + Q)) + onSpin (gamma i) * ((1/2:ℝ) • (P - Q))

def hit (cut : Lattice N) (i : Fin 4) (Y : FieldOp N) :=
  step i (Y * T cut i) (star (Y * T cut i))

lemma term_jet (cut : Lattice N) (i : Fin 4) (f : Sites N) :
    Jet (fun t => term i (hopping cut (Tree.lift (probe i f) t) i)) (term i (T cut i))
      (hit cut i (first f)) (hit cut i (second f)) := by
  have h := shift_jet cut i f
  have hh := ((Jet.const (1:FieldOp N)).sub ((h.add h.adj).smul (1/2))).add
    ((Jet.const (onSpin (N:=N) (gamma i))).mul ((h.sub h.adj).smul (1/2)))
  simp only [Matrix.zero_mul,zero_add,zero_sub] at hh
  exact hh

lemma other {i j : Fin 4} (e : j ≠ i) (cut : Lattice N) (f : Sites N) (t : ℝ) :
    hopping cut (Tree.lift (probe i f) t) j = T cut j := by
  rw [shift]
  simp only [probe_eq,if_neg e,Tree.axis,Adapter.old,zero_mul,mul_zero,arc_zero,
    adjoint_one,paint_one,Matrix.one_mul]

end ChargeLimit.Screening
