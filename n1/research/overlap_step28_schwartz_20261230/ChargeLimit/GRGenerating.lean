import ChargeLimit.GRActions
import ChargeLimit.GRPolar

/-! The relative determinant is smooth in the two independent complex amplitudes near zero, and agrees on the original real plane. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.RealWave

open Matrix
open FiniteDet
variable {i j : Fin 4} {h m t : ℝ} {d : ℤ} {c : Root} {N : ℕ+}

lemma scalar_s (N : ℕ+) (c : Root) (i j : Fin 4) (h : ℝ) (d : ℤ) :
    Twice (scalar N c i j h d) :=
  ((backward_s N c i j d).mul (forward_s N c i j d)).add (Twice.const _)

lemma tensor_s (N : ℕ+) (c : Root) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    Twice (tensor N c i j h d) := by
  have ht : Twice (regulate N c i j h d) :=
    ((scalar_s N c i j h d).inv (nonzero N c i j hh d).1).scale _
  have h₁ := Twice.const (1 : Mat (Lattice N × Sc) (Lattice N × Sc))
  have h₂ := ht.mul ht
  have h₃ := h₂.mul ht
  have hs := ((h₁.add ht).add h₂).add h₃
  exact (wilson_s N c i j d).add
    (((((forward_s N c i j d).mul hs).mul hs).mul (backward_s N c i j d)).add (h₃.lift.scale _))

theorem smooth (N : ℕ+) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    ContDiffAt ℂ 2 (generating N i j h d) 0 := by
  unfold generating sector
  refine ContDiffAt.sum fun c _ => ?_
  obtain ⟨a,b⟩ := nonzero N c i j hh d
  exact (((tensor_s N c i j hh d).relative b).div_const 2).sub ((scalar_s N c i j h d).relative a)

lemma zero_pair : (0:Pair) = (((0:ℝ):ℂ),((0:ℝ):ℂ)) := by ext <;> simp

theorem real_plane (N : ℕ+) (i j : Fin 4) (h : ℝ) (d : ℤ) :
    restrict (generating N i j h d) = full N i j h d := by
  funext x y
  simp only [restrict,generating,sector,relative,Complex.re_sum,Complex.sub_re,half_re,
    Complex.log_re,zero_pair,tensor_re,scalar_re,full,fullSector,priceOf]

theorem paired (N : ℕ+) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    Screening.quad (line (generating N i j h d) cosine) +
      Screening.quad (line (generating N i j h d) sine) =
        FiniteDet.mixed (full N i j h d) / 8 := by
  rw [polarize (smooth N i j hh d),real_plane]

end ChargeLimit.VectorLoop.RealWave
