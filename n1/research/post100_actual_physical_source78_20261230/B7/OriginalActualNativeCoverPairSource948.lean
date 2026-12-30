import OriginalActualNativeCoverRoutes948
import OriginalActualNativeCoverSeam948
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualNativeCoverRoutes948
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativeSignedPathStokes948 ActualNativePathEdit948 ActualNativeSignedPathSeam948
  ActualNativeNonabelianPathStokes948 OriginalActualNativeCoverSeam948
noncomputable section
variable {n:ℕ} [NeZero n]
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup

theorem end_append (x:Site n) (p q:List Step) :
    endSigned x (p++q)=endSigned (endSigned x p) q := by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>exact ih (stepEnd x s)

theorem editEnd (x:Site n) {p q:List Step} (e:Edit p q) :
    endSigned x p=endSigned x q := by
  cases e with
  | swap a b s t =>
    rw [end_append,end_append]
    simp only [endSigned,signed_step_comm (endSigned x a) s t]
  | cancel a b s =>
    rw [end_append,end_append]
    simp only [endSigned,cancel_end]
  | insert a b s =>
    rw [end_append,end_append]
    simp only [endSigned,cancel_end]

theorem chainEnd (x:Site n) {p q:List Step} (t:Chain p q) :
    endSigned x p=endSigned x q := by
  induction t with
  | nil p=>rfl
  | cons e t ih=>exact (editEnd x e).trans ih

theorem paddingEnd (x:Site n) (p:List Step) : endSigned x (padding p)=x := by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih =>
    rcases s with j|j
    · simp only [padding,endSigned]
      rw [show stepEnd (stepEnd x (.inl j)) (.inr j)=x from cancel_end x (.inl j)]
      exact ih x
    · exact ih x

theorem sameLiftEnd (x:Site n) (p q:List Step) (h:SameLift p q) :
    endSigned x p=endSigned x q := by
  obtain ⟨t,_⟩:=perm_chain_count _ _ (padding_perm p q h)
  simpa only [end_append,paddingEnd] using chainEnd x t

/-- Actual generated composed pair and reference at the whole
lifted sum: same native endpoint and exact original AP seam. -/
theorem coverPair_endpoint_seam (x:Site n) (d e:Lift) (σ τ ρ:Order) :
    endSigned x (coverRoute d σ++coverRoute e τ)=endSigned x (coverRoute (d+e) ρ) ∧
    signedPathSeam x (coverRoute d σ++coverRoute e τ)=
      signedPathSeam x (coverRoute (d+e) ρ) :=
  ⟨sameLiftEnd x _ _ (pair_sameLift d e σ τ ρ),
    sameLiftSeam x _ _ (pair_sameLift d e σ τ ρ)⟩

/-- Literal complete covered pair price on the original physical
repaired all-plaquette weak branch. No winding penalty and no
chosen shortest-endpoint comparison. -/
theorem coverPair_chord (U:Config n) (x:Site n) (d e:Lift) (σ τ ρ:Order)
    (η:ℝ) (hη:0≤η) (hweak:∀ x j i, ‖plaquette U x j i-1‖≤η) :
    chord (signedTransport U x (coverRoute d σ++coverRoute e τ))
      (signedTransport U x (coverRoute (d+e) ρ)) ≤
        (3*((liftLength d+liftLength e:ℕ):ℝ))^2*η := by
  have h:=sameLiftChord U x _ _ (pair_sameLift d e σ τ ρ) η hη hweak
  have hq:=pair_route_length d e σ τ ρ
  simp only [List.length_append,coverRoute_length] at h hq
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ hη
  apply pow_le_pow_left₀ (by positivity)
  norm_cast
  omega

end
end XuGap.OriginalActualNativeCoverRoutes948
#print axioms XuGap.OriginalActualNativeCoverRoutes948.sameLiftEnd
#print axioms XuGap.OriginalActualNativeCoverRoutes948.coverPair_endpoint_seam
#print axioms XuGap.OriginalActualNativeCoverRoutes948.coverPair_chord
