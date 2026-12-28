import XuGap.OrbitSamples

/-!
# One common finite sampling formula for every bilinear observation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {X V : Type} [TopologicalSpace X] [AddCommGroup V] [Module ℂ V]

variable {n m : ℕ} (L : PairValue V) (u : Fin n → V) (v : Fin m → V)

def pairCoefficients : ((Fin n × Fin m) → ℂ) →ₗ[ℂ] ℂ where
  toFun z := ∑ i, ∑ j, z (i,j) * L (u i) (v j)
  map_add' _ _ := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    mul_assoc,Finset.mul_sum]

theorem pairCoefficients_apply (c : Fin n → ℂ) (d : Fin m → ℂ) :
    pairCoefficients L u v (fun p => c p.1 * d p.2) =
      L (∑ i, c i • u i) (∑ j, d j • v j) := by
  change (∑ i, ∑ j, c i * d j * L (u i) (v j)) = _
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (c _) (d _)]

theorem FiniteOrbit.paired {f g : X → V} (a : FiniteOrbit f) (b : FiniteOrbit g) :
    ∃ (k : ℕ) (s : Fin k → X) (c : Fin k → X → ℂ),
      (∀ i, Continuous (c i)) ∧ ∀ (L : PairValue V) (x : X),
        (∑ i, c i x * L (f (s i)) (g (s i))) = L (f x) (g x) := by
  obtain ⟨n,u,c,hc,ec⟩ := a
  obtain ⟨m,v,d,hd,ed⟩ := b
  let z (x : X) (p : Fin n × Fin m) := c p.1 x * d p.2 x
  obtain ⟨k,s,r,hr,er⟩ := orbit_samples (f := z)
    (continuous_pi fun _ => (hc _).mul (hd _))
  refine ⟨k,s,r,hr,fun L x => ?_⟩
  have eq (y : X) : pairCoefficients L u v (z y) = L (f y) (g y) := by
    rw [← ec y,← ed y]
    exact pairCoefficients_apply L u v (fun i => c i y) (fun i => d i y)
  have he := congrArg (pairCoefficients L u v) (er x)
  simp only [map_sum,map_smul,smul_eq_mul,eq] at he
  exact he

#print axioms XuGap.pairCoefficients_apply
#print axioms XuGap.FiniteOrbit.paired

end XuGap
