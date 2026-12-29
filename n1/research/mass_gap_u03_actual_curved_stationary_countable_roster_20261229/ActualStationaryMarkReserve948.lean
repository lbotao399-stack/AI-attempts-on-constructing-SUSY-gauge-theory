import XuGap.ActualStationaryMarkedHistory948

/-! One fixed exponential rate reserve pays the actual two marked
occurrence placements of each rooted path. No successive rate loss
depending on path length or period. -/
noncomputable section
namespace XuGap.ActualStationaryMarkReserve948
open scoped Matrix Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.ActualStationaryPathForceJets948
open XuGap.ActualStationaryCurvedPath948 XuGap.ActualStationaryMarkedHistory948

theorem square_reserve (a l:ℝ) (ha:0<a) (hl:0≤l) :
    (1+l)^2*Real.exp (a*l/2) ≤ (max 1 (4/a))^2 * Real.exp (a*l) := by
  let C:=max 1 (4/a)
  have hC:1≤C:=le_max_left _ _
  have hC':4/a≤C:=le_max_right _ _
  have hA:1≤ C*(a/4):=by
    have h:=mul_le_mul_of_nonneg_right hC' (show 0≤a/4 by positivity)
    have e:4/a*(a/4)=1:=by field_simp
    linarith
  have h0:1+l≤C*(1+a*l/4):=by
    nlinarith [mul_le_mul_of_nonneg_right hA hl]
  have h1: C*(1+a*l/4)≤C*Real.exp (a*l/4) :=
    mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (a*l/4)) (by linarith)
  have h2:=pow_le_pow_left₀ (show 0≤1+l by linarith) (h0.trans h1) 2
  calc
    _≤(C*Real.exp (a*l/4))^2*Real.exp (a*l/2):=mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _= _:=by
      rw [mul_pow,←Real.exp_nat_mul, mul_assoc,←Real.exp_add]
      congr 2
      ring

theorem rooted_mark_sum (D:ℕ→Datum) (a:ℝ) (ha:0<a)
    (h : Summable (fun n=>abs (D n).coefficient * Real.exp (a*(D n).path.length))) :
    Summable (fun n=>abs (D n).coefficient *(1+((D n).path.length:ℝ))^2*
      Real.exp (a*(D n).path.length/2)) := by
  apply Summable.of_nonneg_of_le (fun _=>by positivity) _ (h.mul_left ((max 1 (4/a))^2))
  intro n
  have e:=mul_le_mul_of_nonneg_left (square_reserve a (D n).path.length ha (by positivity))
    (abs_nonneg (D n).coefficient)
  convert e using 1 <;> ring

end XuGap.ActualStationaryMarkReserve948
end
#print axioms XuGap.ActualStationaryMarkReserve948.square_reserve
#print axioms XuGap.ActualStationaryMarkReserve948.rooted_mark_sum
