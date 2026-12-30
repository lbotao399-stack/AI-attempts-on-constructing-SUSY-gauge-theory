import Paper.ChiralSelection

/-! # Pointwise comparison with the positive-mass vacuum

No power of volume or gauge-field dependent constant occurs here.
The factor m^k is essential when the massless Pfaffian can vanish. -/

namespace Paper.PairFlip
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+} {k : ℕ}
variable (cut : Lattice N) (V : GaugeField N) (h : Regular V)
variable (x : Fin k → Lattice N × Bool) (hx : Function.Injective x)
variable (U : GaugeField (N*2))

/-- Insert precisely the target bilinears and divide by the fixed unit-mass coefficient. -/
def reading (cut : Lattice N) (V : GaugeField N) (x : Fin k → Lattice N × Bool)
    (U : GaugeField (N*2)) : ℂ :=
  berezin (gaussian (onSpin chargeConj * overlap cut V) *
    (List.ofFn fun j => latticeField (x j).1 U (.bilinear (x j).2)).prod) / massIntegral N

include hx in
theorem reading_eq : reading cut V x U =
    (2:ℂ)^k * ∑ a : Fin k → Fin 3, coefficient cut V (pick x a) := by
  rw [reading,select x hx,mul_smul_comm,map_smul,smul_eq_mul,Finset.mul_sum,map_sum,
    mul_div_assoc,Finset.sum_div]
  rfl

include hx h

theorem weight : 0 ≤ reading cut V x U := by
  rw [reading_eq cut V x hx]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => positive_term cut V h _)

theorem massive {m : ℝ} (hm : 0 ≤ m) :
    (m:ℂ)^k * reading cut V x U ≤ (2:ℂ)^k * gluinoIntegral cut V m 0 := by
  rw [reading_eq cut V x hx,mul_left_comm,← generating]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a : ∀ t : Finset (Pair N), 0 ≤ (m:ℂ)^t.card * coefficient cut V t :=
    fun t => mul_nonneg (pow_nonneg (by exact_mod_cast hm) _) (positive_term cut V h t)
  have b := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun t : Finset (Pair N) => (m:ℂ)^t.card * coefficient cut V t)
    (s:=Finset.univ.image (pick x)) (t:=(Finset.univ : Finset (Pair N)).powerset)
    (fun t _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) (fun t _ _ => a t)
  rw [Finset.sum_image (pick_injective x hx).injOn] at b
  simp only [card_pick x hx] at b
  rwa [Finset.mul_sum]

theorem bound : reading cut V x U ≤ (2:ℂ)^k := by
  simpa [gluinoIntegral,massive_one,div_self charge_ne] using
    massive cut V h x hx U (m:=1) zero_le_one

end
end Paper.PairFlip
