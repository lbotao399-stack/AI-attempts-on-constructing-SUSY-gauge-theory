import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Original OA division period (2): same identity paired line normalization
and a finite extra reset prefix. The actual source identities remain inputs. -/
noncomputable section
namespace B7ActualOldVacuumShift

theorem paired_line_scalar (u v r s R S:ℝ)
    (hEq:Real.exp (u+r)=Real.exp (v+s))
    (hr:|r|≤R)(hs:|s|≤S):|u-v|≤R+S:=by
  have h:=Real.exp_injective hEq
  rw [show u-v=s-r by linarith]
  exact (abs_sub _ _).trans (by linarith)

theorem finite_reset_prefix (K:ℕ)(u:ℕ→ℝ)(B:ℝ)
    (step:∀s<K,|u (s+1)-u s|≤B):|u K-u 0|≤(K:ℝ)*B:=by
  induction K with
  | zero=>simp
  | succ k ih=>
      have hprev:=ih (fun s hs=>step s (by omega))
      calc
        |u (k+1)-u 0| = |(u (k+1)-u k)+(u k-u 0)| := by congr 1 <;> ring
        _ ≤ |u (k+1)-u k|+|u k-u 0| := abs_add_le _ _
        _ ≤ B+(k:ℝ)*B := add_le_add (step k (by omega)) hprev
        _ = ((k+1:ℕ):ℝ)*B := by push_cast; ring

theorem scalar_shift_same_actual_identity (K:ℕ)(u r s:ℝ)(v:ℕ→ℝ)
    (V h R S B:ℝ)(hv:0≤V)(hh:0≤h)
    (hEq:Real.exp (u+r)=Real.exp (v K+s))
    (hr:|r|≤R*V)(hs:|s|≤S*V)
    (hReset:∀j<K,|v (j+1)-v j|≤B*V)
    (hVolume:V=h):
    u≤v 0+(R+S+(K:ℝ)*B)*h:=by
  have a:=paired_line_scalar u (v K) r s (R*V) (S*V) hEq hr hs
  have b:=finite_reset_prefix K v (B*V) hReset
  have c:=le_abs_self (u-v K)
  have d:=le_abs_self (v K-v 0)
  rw [←hVolume]
  linarith only [a,b,c,d]

end B7ActualOldVacuumShift

#print axioms B7ActualOldVacuumShift.paired_line_scalar
#print axioms B7ActualOldVacuumShift.finite_reset_prefix
#print axioms B7ActualOldVacuumShift.scalar_shift_same_actual_identity
