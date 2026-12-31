import ChargeLimit.CloverLoop

/-! The actual fine-link current lies in the smooth class used
by the supervariation. No condition on the plaquette size. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.Clover
variable {N : ℕ+} {x y : Lattice N} {U : GaugeField N} {i j : Fin 4} {s t : Bool}
open ChargeLimit.Finite
open scoped Matrix.Norms.L2Operator ContDiff

abbrev Links (N : ℕ+) := Lattice N × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ

def read (x : Lattice N) (i : Fin 4) (s : Bool) (M : Links N) :=
  if s then star (M (x-unitStep i,i)) else M (x,i)

lemma conjugate_smooth :
    ContDiff ℝ 1 (star : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) :=
  (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] _).contDiff

lemma read_smooth (x : Lattice N) (i : Fin 4) (s : Bool) : ContDiff ℝ 1 (read x i s) := by
  cases s
  · exact contDiff_apply _ _ _
  exact conjugate_smooth.comp (contDiff_apply _ _ _)

def square (x : Lattice N) (i j : Fin 4) (s t : Bool) (M : Links N) :=
  read x i s M * read (x+step i s) j t M *
    star (read x j t M * read (x+step j t) i s M)

lemma square_smooth (x : Lattice N) (i j : Fin 4) (s t : Bool) :
    ContDiff ℝ 1 (square x i j s t) :=
  ((read_smooth _ _ _).mul (read_smooth _ _ _)).mul
    (conjugate_smooth.comp ((read_smooth _ _ _).mul (read_smooth _ _ _)))

lemma read_link (x : Lattice N) (i : Fin 4) (s : Bool) (U : GaugeField N) :
    (link U x i s).val = read x i s (fun e => (U e).val) := by cases s <;> rfl

lemma square_loop (x : Lattice N) (i j : Fin 4) (s t : Bool) (U : GaugeField N) :
    (loop U x i j s t).val = square x i j s t (fun e => (U e).val) := by
  change (link U x i s).val * (link U (x+step i s) j t).val *
    star ((link U x j t).val * (link U (x+step j t) i s).val) = _
  simp only [read_link,square]

lemma color_smooth (x : Lattice N) (i j : Fin 4) (s t : Bool) (a : Fin 3) :
    Smooth (fun U => color (loop U x i j s t) a) :=
  smooth_scalar (Ψ:=fun M => trace (pauli a * square x i j s t M) / (2*Complex.I))
    (((trace_smooth _).comp (square_smooth _ _ _ _ _)).div_const _)
    (fun U => by rw [color,square_loop])

theorem curvature_smooth (x : Lattice N) (i j : Fin 4) (a : Fin 3) :
    Smooth (fun U => curvature U x i j a) := by
  refine (Smooth.sum _ (fun s => Smooth.sum _ (fun t =>
    (color_smooth x i j s t a).map (LinearMap.mulLeft ℂ (ori s * ori t))))).map
      (LinearMap.mulLeft ℂ (1/4:ℂ))

end ChargeLimit.Clover
