import ChargeLimit.WardChain

/-! A derivative in a single point variable replaces just that
test in the packet. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}

def partials (u : Input k) (j : Fin k) (μ : Fin 4) :=
  Function.update u.tests j (partialTest (u.tests j) μ)

lemma packet_path_identity (u : Input k) (j : Fin k) (μ : Fin 4) (x : Points k) (t : ℝ) :
    jointTest u (x + t • axis j μ) =
      u.tests j (x j + t • EuclideanSpace.single μ 1) *
        ∏ i ∈ Finset.univ.erase j, u.tests i (x i) := by
  change (∏ i, u.tests i ((x + t • axis j μ) i)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  apply congrArg₂ (· * ·)
  · simp [axis]
  exact Finset.prod_congr rfl fun i hi => by simp [axis,(Finset.mem_erase.mp hi).1]

theorem gradient (u : Input k) (j : Fin k) (μ : Fin 4) (x : Points k) :
    differentiated u j μ x = packet (partials u j μ) x := by
  have hd := diff_path (jointTest u) x (axis j μ)
  simp_rw [packet_path_identity] at hd
  have hx : HasDerivAt (fun t : ℝ => x j + t • EuclideanSpace.single μ 1)
      (EuclideanSpace.single μ 1) 0 := by
    simpa only [one_smul] using!
      (((hasDerivAt_id' (0:ℝ)).smul_const (EuclideanSpace.single μ 1 : Paper.Space)).const_add (x j))
  have he := ((((u.tests j).smooth 1).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt 0 hx
  rw [zero_smul,add_zero] at he
  rw [packet,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  apply hd.unique
  rw [partials,Function.update_self,
    show (∏ i ∈ Finset.univ.erase j,
      (Function.update u.tests j (partialTest (u.tests j) μ) i) (x i)) =
      ∏ i ∈ Finset.univ.erase j, u.tests i (x i) from
        Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]]
  exact he.mul_const _

end ChargeLimit.LatticeWard
