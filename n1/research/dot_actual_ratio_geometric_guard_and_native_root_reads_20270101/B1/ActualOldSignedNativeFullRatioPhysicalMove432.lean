import ActualOldNativeFullRatioWindowCovariance432
import ActualOldSignedPhysicalMidpointWindowCovariance432
import ActualOldReverseHeldWeightedAffineOwnerValues432

/-! Actual all-column native midpoint windows and same signed
stored-coordinate physical block O. All inactive columns also
have the true midpoint window (same physical link all colors).
Thus the full Rtilde, Csym, E and linear ratio residual
covariances use actual full selected Gram/j, not only the
active covariance marginal. Actual affine row/mask transport
and genuine positivity remain named. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
open scoped Matrix BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
variable (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(Ubar:Config N.val)
variable (L:ℕ)(r:ℝ)
local notation "P"=>actualOldPhysicalSignedCoordinateO432 cut h Ubar
local notation "p"=>actualOldSignedNativeStoredEquiv432 cut h
local notation "O"=>actualOldReversePhysicalAllWindows432 (N:=N) L r

theorem actualOldSignedNativeFullRatioPatch432(i j:Col)(hij:P i j≠0):
    actualOldNativeFullWindowDiag432 O i*P=
      P*actualOldNativeFullWindowDiag432 O j:=by
  classical
  have hi:p i.1=j.1:=by
    by_contra hn
    simp [actualOldPhysicalSignedCoordinateO432,hn] at hij
  ext a b
  simp only [Matrix.mul_apply,actualOldNativeFullWindowDiag432]
  rw [Finset.sum_eq_single a,Finset.sum_eq_single b]
  · by_cases hp:p a.1=b.1
    · have he:a∈O.patch i↔b∈O.patch j:=by
        unfold actualOldReversePhysicalAllWindows432
        simpa [hp,hi] using actualOldSignedMidpointPatchMem432 cut h
          (actualOldOrdinaryWindowRadius432 L r) i.1 a b.2
      by_cases ha:a∈O.patch i <;> simp [ha,←he]
    · simp [actualOldPhysicalSignedCoordinateO432,hp]
  · intro x _ hx;simp [hx,Ne.symm hx]
  · simp
  · intro x _ hx;simp [hx,Ne.symm hx]
  · simp

variable {I RR:Type}[Fintype RR][DecidableEq RR]
variable (w w':Windows I Col)(A A':Rows Col RR)
local notation "G"=>fullSelectedGram w A
local notation "G'"=>fullSelectedGram w' A'
local notation "j"=>fullSelectedSource w A
local notation "j'"=>fullSelectedSource w' A'
variable (hG:G.PosDef)(hG':G'.PosDef)
variable (R:Matrix RR RR ℝ)(hR:R.transpose*R=1)
variable (hL:actualOldSelectedCoeffMatrix432 w' A'=
  R*actualOldSelectedCoeffMatrix432 w A*P.transpose)
variable (hD:actualOldSelectedInactiveDiag432 w'=P*actualOldSelectedInactiveDiag432 w*P.transpose)
variable (hf:A'.f=R*ᵥ A.f)

/-- Whole actual full physical G/Csym and original E.
This covers the exact original ratio internal full-col
chain, including identity padded inactive links. -/
theorem actualOldSignedNativeFullRatioDefect432:
    G'*actualSymCovariance G' O-1=
      P*(G*actualSymCovariance G O-1)*P.transpose:=
  actualOldNativeFullRatioDefectMove432 G G' O O P hG hG'
    (actualOldPhysicalSignedCoordinateLeft432 cut h Ubar)
    (actualOldPhysicalSignedCoordinateRight432 cut h Ubar)
    (actualOldFullSelectedGramOrthogonal432 w w' A A' P R hR hL hD)
    (actualOldSignedNativeFullRatioPatch432 cut h Ubar L r)

/-- Same actual moving full source through its actual
original mean residual on full own-window roster. -/
theorem actualOldSignedNativeFullLinearRatioResidual432:
    G'*ᵥactualFullMean G' O j'+j'=
      P*ᵥ(G*ᵥactualFullMean G O j+j):=by
  rw [actualOldFullSelectedSourceOrthogonal432 w w' A A' P R hR hL hf]
  exact actualOldNativeFullLinearRatioResidualMove432 G G' O O P hG hG'
    (actualOldPhysicalSignedCoordinateLeft432 cut h Ubar)
    (actualOldPhysicalSignedCoordinateRight432 cut h Ubar)
    (actualOldFullSelectedGramOrthogonal432 w w' A A' P R hR hL hD)
    (actualOldSignedNativeFullRatioPatch432 cut h Ubar L r) j

end
end Step17Source.Occupied.Marked
