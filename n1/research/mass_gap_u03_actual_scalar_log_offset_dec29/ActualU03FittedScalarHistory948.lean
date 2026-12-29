import XuGap.ActualStationaryTrialHistory948
import XuGap.ActualU03ScalarGeometric948

/-! Same actual trial array on the fitted hierarchy. The accumulated
field-independent scalar is read from exactly the state returned by
the physical step, not supplied as an independent sequence. -/
noncomputable section
namespace XuGap.ActualU03FittedScalarHistory948
open XuGap.ActualStationaryTrialHistory948
open XuGap.ActualU03FixedTrajectory948
open XuGap.ActualU03ScalarGeometric948
variable {N:ℕ} {State:Type*}

def scalarAt (T:TrialSource N State) (b:Trial N) (scalar:State→ℝ) (s:ℕ):ℝ :=
  scalar (T.array b (N-s))

theorem scalar_actual_step (T:TrialSource N State) (b:Trial N) (scalar:State→ℝ)
    (j:Fin N) :
    scalarAt T b scalar j.val - scalarAt T b scalar (j.val+1) =
    scalar ((T.reset j (b j.succ) (T.array b (N-1-j.val))).array) -
    scalar (T.array b (N-1-j.val)) := by
  unfold scalarAt
  rw [show N-(j.val+1)=N-1-j.val by omega,actual_array_step]

theorem scalar_fitted_all_scales (T:TrialSource N State) (b:Trial N)
    (scalar:State→ℝ) (w:ℕ→ℝ) (V₀ L:ℝ)
    (hV:0≤V₀) (hL:1<L) (hw:∀ s,0≤w s) (hmono:Monotone w)
    (hstep:∀ j:Fin N,
      |scalar ((T.reset j (b j.succ) (T.array b (N-1-j.val))).array) -
      scalar (T.array b (N-1-j.val))|≤w (j.val+1)*(V₀*L^j.val)) :
    ∀ s≤N, |scalarAt T b scalar s-scalarAt T b scalar 0|≤
      w s*(V₀*L^s)/(L-1) := by
  have hs : ∀ j, |scalarAt T b scalar (j+1)-scalarAt T b scalar j|≤
      w (j+1)*(V₀*L^j) := by
    intro j
    by_cases h:j<N
    · rw [abs_sub_comm,scalar_actual_step T b scalar ⟨j,h⟩]
      exact hstep ⟨j,h⟩
    · have h1:N-(j+1)=0:=by omega
      have h2:N-j=0:=by omega
      rw [scalarAt,scalarAt,h1,h2,sub_self,abs_zero]
      exact mul_nonneg (hw _) (by positivity)
  intro s _
  exact actual_offset_all_scales (scalarAt T b scalar) w V₀ L hV hL hw hmono hs s

end XuGap.ActualU03FittedScalarHistory948
end

#print axioms XuGap.ActualU03FittedScalarHistory948.scalar_actual_step
#print axioms XuGap.ActualU03FittedScalarHistory948.scalar_fitted_all_scales
