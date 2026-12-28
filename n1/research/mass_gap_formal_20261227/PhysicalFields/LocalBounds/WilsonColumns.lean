import LocalBounds.WilsonTrace
/-! Apply the same finite row reduction to original vector fields.
Reduction is invisible to the finite part and to norm limits of
any fixed linear observation into a normed space. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V W I : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {n : ℕ} {c : Fin n → ℝ → ℂ} {a b : Fin n → ℂ}
    {X Y : Fin n → V} {P : Separated I V}

def Compose.reduceFields (c : Fin n → ℝ → ℂ) (X : Fin n → V) (k : Fin n) : V :=
  ∑ i, reduceRow c (Pi.single i 1) k • X i

theorem Compose.reduce_evaluation (c : Fin n → ℝ → ℂ) (X : Fin n → V)
    (l : V →ₗ[ℂ] ℂ) (k : Fin n) :
    l (reduceFields c X k) = reduceRow c (fun i => l (X i)) k := by
  have e : (fun i => l (X i)) = ∑ i, l (X i) • (Pi.single i 1 : Fin n → ℂ) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  rw [e,map_sum,Finset.sum_apply]
  simp only [reduceFields,map_sum,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem Compose.reduce_map (c : Fin n → ℝ → ℂ) (X : Fin n → V)
    (l : V →ₗ[ℂ] W) (k : Fin n) :
    l (reduceFields c X k) = reduceFields c (fun i => l (X i)) k := by
  simp only [reduceFields,map_sum,map_smul]

theorem Compose.reduce_evaluation_small (c : Fin n → ℝ → ℂ) (X : Fin n → V)
    (l : V →ₗ[ℂ] ℂ) :
    Tendsto (fun t => (∑ i, c i t * l (X i)) -
      ∑ i, c i t * l (reduceFields c X i)) atTop (𝓝 0) := by
  simpa only [wilson_trace_apply,reduce_evaluation] using reduce_small c (fun i => l (X i))

theorem Compose.reduce_linear_eq (c : Fin n → ℝ → ℂ) (X : Fin n → V) (Y : Fin n → W)
    (l : V →ₗ[ℂ] ℂ) (m : W →ₗ[ℂ] ℂ)
    (small : Tendsto (fun t => (∑ i, c i t * l (X i)) -
      ∑ i, c i t * m (Y i)) atTop (𝓝 0)) (k : Fin n) :
    l (reduceFields c X k) = m (reduceFields c Y k) := by
  rw [reduce_evaluation,reduce_evaluation,
    reduce_equal (c:=c) (a:=fun i => l (X i)) (b:=fun i => m (Y i)) small]

theorem Compose.reduce_difference (c : Fin n → ℝ → ℂ) (X : Fin n → V) (t : ℝ) :
    (∑ i, c i t • X i) - (∑ i, c i t • reduceFields c X i) =
      ∑ i, (wilsonTrace c (Pi.single i 1) t -
        wilsonTrace c (reduceRow c (Pi.single i 1)) t) • X i := by
  have e (i : Fin n) : wilsonTrace c (Pi.single i 1) t = c i t := by
    rw [wilson_trace_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  simp only [e,sub_smul,Finset.sum_sub_distrib,reduceFields,Finset.smul_sum,
    wilson_trace_apply,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]

theorem Compose.reduce_norm_small {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (c : Fin n → ℝ → ℂ) (X : Fin n → V) (l : V →ₗ[ℂ] H) :
    Tendsto (fun t => l ((∑ i, c i t • X i) - (∑ i, c i t • reduceFields c X i)))
      atTop (𝓝 0) := by
  simp only [reduce_difference,map_sum,map_smul]
  have h := tendsto_finset_sum Finset.univ (fun i _ =>
    (reduce_small c (Pi.single i 1)).smul (tendsto_const_nhds (x:=l (X i))))
  simpa only [zero_smul,Finset.sum_const_zero] using h

#print axioms XuGap.Compose.reduce_evaluation
#print axioms XuGap.Compose.reduce_map
#print axioms XuGap.Compose.reduce_evaluation_small
#print axioms XuGap.Compose.reduce_linear_eq
#print axioms XuGap.Compose.reduce_difference
#print axioms XuGap.Compose.reduce_norm_small
end XuGap
