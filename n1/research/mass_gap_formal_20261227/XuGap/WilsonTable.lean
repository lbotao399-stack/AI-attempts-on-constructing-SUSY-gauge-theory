import XuGap.ProbeSeries

/-!
# A single finite Wilson table for ordered pairs

The tensor maps a constant and spherical modes to a bilinear
coefficient on the point labels. The table is only tested on
specified words. In particular the truncation is finite even
when the space of point labels is infinite dimensional.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

attribute [local instance] sphere_compact

variable {α : Type}
variable {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (A : AngleModes ρ G E)
variable [Fintype α]
variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P₀ : Separated I V}
    {L : I → ℝ → SpherePair V} {s a v w : V}

structure WilsonTable (E V : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup V] [Module ℂ V] where
  n : ℕ
  c : Fin n → ℝ → ℂ
  op : Fin n → ℂ × E →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] V

variable (O : WilsonTable E V)

def WilsonTable.value (v w : V) (p : ℂ × E) (t : ℝ) :=
  ∑ j, O.c j t • O.op j p v w

def WilsonTable.both (v w : V) (p : ℂ × E) (j : Fin O.n) :=
  O.op j p w v + O.op j p v w

def WilsonTable.observed (P₀ : Separated I V) (k : I) (v w : V) (t : ℝ) : ℂ × E →ₗ[ℂ] ℂ :=
  (P₀.eval k).comp (((∑ j, O.c j t • O.op j).flip v).flip w)

omit [FiniteDimensional ℂ E] in
theorem WilsonTable.observe (k : I) (p : ℂ × E) (t : ℝ) :
    O.observed P₀ k v w t p = P₀.eval k (O.value v w p t) := by
  simp only [observed,value,LinearMap.comp_apply,LinearMap.flip_apply,LinearMap.sum_apply,
    LinearMap.smul_apply]

omit [Fintype α] in
theorem AngleModes.shape_test (h : AngleTest) (F : ℂ × E →ₗ[ℂ] ℂ) :
    (∫ ω, h ω * F (1,A.eval ω) ∂ρ.μ) = F (A.shape h) := by
  letI := FiniteDimensional.complete ℂ E
  let R := F.toContinuousLinearMap
  have hi := ρ.integrable h.continuous
  have hj := ρ.integrable (h.continuous.smul A.cont)
  have e := R.integral_comp_comm (hi.prodMk hj)
  have g (ω) : R (h ω,h ω • A.eval ω) = h ω * F (1,A.eval ω) := by
    simpa [R] using (map_smul R (h ω) ((1,A.eval ω) : ℂ × E))
  rw [integral_pair hi hj] at e
  simp_rw [g] at e
  exact e

#print axioms XuGap.WilsonTable.observe
#print axioms XuGap.AngleModes.shape_test

end XuGap
