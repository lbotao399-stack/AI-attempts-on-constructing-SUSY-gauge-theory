import LocalBounds.StressDivergence
/-! Convert the conserved spin tensor with both indices lowered to
the Minkowski divergence of its four Cartesian rows. -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000

variable {H V τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} [AddCommGroup V] [Module ℂ V]
    (M : PointMultiplet S V τ)

theorem Compose.stress_cartesian_row (κ : ℝ) (u : D1.Vec) :
    let f := fun j => D1.partialField M j (D1.cart (measuredTensor M κ u) j)
    f 0 - f 1 - f 2 - f 3 = 0 := by
  let B := fun x y => D1.d M x (measuredTensor M κ u y)
  have ht : StressTrace.shift B = 0 := spin_conservation M κ u
  rw [StressTrace.shift_eq] at ht
  have h := (smul_eq_zero.mp ht).resolve_left (by norm_num : (-2:ℂ) ≠ 0)
  have diag (j : Fin 4) : D1.cart2 B j j =
      D1.partialField M j (D1.cart (measuredTensor M κ u) j) := by
    rw [D1.partial_apply]
    exact congrArg (fun f => D1.cart f j) (funext fun x =>
      (Cartesian.map_cart (D1.d M x) (measuredTensor M κ u) j).symm)
  simp only [StressTrace.trace,diag] at h
  exact h

theorem Compose.stress_cartesian (κ : ℝ) (j : Fin 4) :
    (∑ i : Fin 4, (Hook.sg i : ℂ) •
      D1.partialField M i (D1.cart2 (measuredTensor M κ) j i)) = 0 := by
  let f (i : Fin 4) (u : D1.Vec) := D1.partialField M i (D1.cart (measuredTensor M κ u) i)
  have row : (fun u => f 0 u - f 1 u - f 2 u - f 3 u) = fun _ => (0:V) :=
    funext (stress_cartesian_row M κ)
  have h := congrArg (fun v => D1.cart v j) row
  have zero : D1.cart (fun _ => (0:V)) j = 0 := by
    unfold D1.cart
    split_ifs <;> simp
  simp only [Cartesian.sub,f,← Cartesian.map_cart,zero] at h
  norm_num [Fin.sum_univ_four,Hook.sg,show (2:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 0 by decide]
  simpa only [D1.cart2,sub_eq_add_neg] using h

#print axioms XuGap.Compose.stress_cartesian_row
#print axioms XuGap.Compose.stress_cartesian
end XuGap
