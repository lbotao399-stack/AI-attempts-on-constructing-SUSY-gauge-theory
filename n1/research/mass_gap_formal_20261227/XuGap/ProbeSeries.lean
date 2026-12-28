import XuGap.HarmonicTest

/-!
# Finite combinations in an expansion at a fixed spectator

In particular multiplying by the radius uses only convergence of the
remainder to zero. The radial coefficients may individually diverge.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P₀ : Separated I V}
    {n : ℕ} {c : Fin n → ℝ → ℂ} {i : I} {a b : ℝ → ℂ} {v w : Fin n → V}

def ProbeSeries (P₀ : Separated I V) (i : I) (c : Fin n → ℝ → ℂ)
    (a : ℝ → ℂ) (v : Fin n → V) :=
  Tendsto (fun t => a t - ∑ j, c j t • P₀.eval i (v j)) atTop (𝓝 0)

theorem ProbeSeries.add (h : ProbeSeries P₀ i c a v) (f : ProbeSeries P₀ i c b w) :
    ProbeSeries P₀ i c (fun t => a t + b t) (fun j => v j + w j) := by
  unfold ProbeSeries at *
  simpa only [map_add,smul_add,Finset.sum_add_distrib,add_sub_add_comm,add_zero] using
    h.add f

theorem ProbeSeries.sub (h : ProbeSeries P₀ i c a v) (f : ProbeSeries P₀ i c b w) :
    ProbeSeries P₀ i c (fun t => a t - b t) (fun j => v j - w j) := by
  unfold ProbeSeries at *
  simpa only [map_sub,smul_sub,Finset.sum_sub_distrib,sub_sub_sub_comm,sub_zero] using
    h.sub f

def radialSeries (c : Fin n → ℝ → ℂ) (j : Fin n) (t : ℝ) := radiusC t * c j t

theorem ProbeSeries.radial (h : ProbeSeries P₀ i c a v) :
    ProbeSeries P₀ i (radialSeries c) (fun t => radiusC t * a t) v := by
  unfold ProbeSeries at *
  simpa only [radialSeries,smul_eq_mul,mul_assoc,mul_sub,Finset.mul_sum,mul_zero] using
    radiusC_tendsto.mul h

theorem ProbeSeries.total {α : Type} [Fintype α] (a : α → ℝ → ℂ) (v : α → Fin n → V)
    (h : ∀ k, ProbeSeries P₀ i c (a k) (v k)) :
    ProbeSeries P₀ i c (fun t => ∑ k, a k t) (fun j => ∑ k, v k j) := by
  unfold ProbeSeries at *
  simp only [map_sum,Finset.smul_sum]
  have e := tendsto_finset_sum Finset.univ (fun k _ => h k)
  simpa only [Finset.sum_sub_distrib,Finset.sum_const_zero,
    Finset.sum_comm (s := Finset.univ (α := α)) (t := Finset.univ (α := Fin n))] using e

#print axioms XuGap.ProbeSeries.add
#print axioms XuGap.ProbeSeries.sub
#print axioms XuGap.ProbeSeries.radial
#print axioms XuGap.ProbeSeries.total

end XuGap
