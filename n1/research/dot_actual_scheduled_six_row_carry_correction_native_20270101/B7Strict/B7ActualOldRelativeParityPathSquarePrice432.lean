import OriginalActualNativePathEdit948

/-! Literal adjacent path moves for the exact parity-tree route comparison.
Retain its actual signed square prices and cap each only at the end. -/
noncomputable section
namespace B7ActualOldRelativeParityPath
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeNonabelianPathStokes948 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualNativePathEdit948
open scoped Matrix BigOperators
local instance : NormedAddCommGroup Mat2:=Matrix.frobeniusNormedAddCommGroup
variable {n:ℕ}[NeZero n]

theorem end_head_push (x:Site n)(s:Step)(P:List Step):
    endSigned (stepEnd x s) P=stepEnd (endSigned x P) s := by
  induction P generalizing x with
  | nil=>rfl
  | cons t P ih=>
    simp only [endSigned]
    rw [signed_step_comm x s t,ih (stepEnd x t)]

theorem move_head_suffix (U:Config n)(x:Site n)(s:Step)(P Q:List Step):
    chord (signedTransport U x ((s::P)++Q))
      (signedTransport U x ((P++[s])++Q))≤signedSquarePrice U x s P:=by
  rw [signedTransport_append,signedTransport_append]
  have he:endSigned x (s::P)=endSigned x (P++[s]):=by
    simp only [endSigned,endSigned_append]
    exact end_head_push x s P
  rw [he,chord_right]
  simp only [signedTransport_append,signedTransport,mul_one]
  exact signedStokesChord U x s P

theorem move_head_prefix_suffix (U:Config n)(x:Site n)(s:Step)(A P Q:List Step):
    chord (signedTransport U x (A++((s::P)++Q)))
      (signedTransport U x (A++((P++[s])++Q)))≤
      signedSquarePrice U (endSigned x A) s P:=by
  rw [signedTransport_append U x A ((s::P)++Q),
    signedTransport_append U x A ((P++[s])++Q),chord_left]
  exact move_head_suffix U _ s P Q

theorem square_sum_cap (U:Config n)(x:Site n)(s:Step)(P:List Step)(d:ℝ)
    (h:∀x j i,‖plaquette U x j i-1‖≤d):
    signedSquarePrice U x s P≤(P.length:ℝ)*d:=by
  induction P generalizing x with
  | nil=>simp [signedSquarePrice]
  | cons t P ih=>
    simp only [signedSquarePrice,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm ((P.length:ℝ)*d) d]
    exact add_le_add (squarePrice_le U d h _ _ _) (ih _)

/-- Exact crossing comparison µ P µ Q → P µ µ Q → P µ Q µ → P Q µ µ. -/
theorem crossing_price (U:Config n)(x:Site n)(s:Step)(P Q:List Step):
    chord (signedTransport U x ([s]++P++[s]++Q))
      (signedTransport U x (P++Q++[s,s]))≤
      signedSquarePrice U x s P+
        signedSquarePrice U (endSigned x (P++[s])) s Q+
        signedSquarePrice U (endSigned x P) s Q := by
  have h1:=move_head_suffix U x s P ([s]++Q)
  have h2:=move_head_prefix_suffix U x s (P++[s]) Q []
  have h3:=move_head_prefix_suffix U x s P Q [s]
  simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,List.append_nil] at h1 h2 h3 ⊢
  have h12: _ := (chord_triangle _ _ _).trans (add_le_add h1 h2)
  exact (chord_triangle _ _ _).trans (add_le_add h12 h3)

end B7ActualOldRelativeParityPath
