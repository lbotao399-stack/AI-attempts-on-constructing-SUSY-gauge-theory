import OriginalActualNativeCanonicalLiftPath851

/-! Actual additive signed curvature cost on literal finite native
path edits. This is the exact local cochain gradient-approximation
algebra for the full hard-fine stationary tree gap. Each swap is
rooted at its true stored prefix anchor; no global curvature cap or
periodic shortest-path replacement is assumed. -/
noncomputable section
namespace XuGap.ActualNativePathEdit948
open ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
  ActualNativeAdditiveAxialCurl851 ActualFiniteSU2OverlapU01
variable {n:ℕ}[NeZero n]

/-- True signed elementary circulation (difference of the two
physical ordered signed two-link reads). -/
def actualLinearSignedSquare432 (A:Cochain n)(x:Site n)(s t:Step):ℝ:=
  (stepVal A x s+stepVal A (stepEnd x s) t)-
    (stepVal A x t+stepVal A (stepEnd x t) s)

/-- Exact positive stored base of the signed square. This is the
same native four-case base as original squarePrice, NOT a new
nearest modular face anchor. -/
def actualLinearSquareBase432 (x:Site n):Step→Step→Site n
  | .inl _,.inl _=>x
  | .inr j,.inl _=>retreat x j
  | .inl _,.inr i=>retreat x i
  | .inr j,.inr i=>retreat (retreat x j) i

def actualLinearSquareAxis432 : Step→Fin 4
  | .inl j=>j
  | .inr j=>j

/-- Every signed elementary exchange is a literal stored positive
curl, with orientation sign. In particular the local max may be
over actual physical fine faces, not a synthetic path cost. -/
theorem actualLinearSignedSquare_absCurl432 (A:Cochain n)(x:Site n)(s t:Step):
    |actualLinearSignedSquare432 A x s t|=
      |curl A (actualLinearSquareBase432 x s t)
        (actualLinearSquareAxis432 s) (actualLinearSquareAxis432 t)|:=by
  rcases s with j|j <;> rcases t with i|i
  · congr 1
    simp [actualLinearSignedSquare432,actualLinearSquareBase432,
      actualLinearSquareAxis432,stepVal,stepEnd,curl] <;> ring
  · have h:actualLinearSignedSquare432 A x (.inl j) (.inr i)=
      -curl A (retreat x i) j i:=by
      simp [actualLinearSignedSquare432,stepVal,stepEnd,curl,
        advance_retreat,advance_retreat_comm] <;> ring
    rw [h,abs_neg]
    rfl
  · have h:actualLinearSignedSquare432 A x (.inr j) (.inl i)=
      -curl A (retreat x j) j i:=by
      simp [actualLinearSignedSquare432,stepVal,stepEnd,curl,
        advance_retreat,advance_retreat_comm] <;> ring
    rw [h,abs_neg]
    rfl
  · congr 1
    have h1:advance (retreat (retreat x j) i) i=retreat x j:=advance_retreat _ _
    have h2:advance (retreat (retreat x j) i) j=retreat x i:=by
      rw [retreat_comm x j i,advance_retreat]
    have h1':advance (retreat (retreat x i) j) i=retreat x j:=by
      rw [retreat_comm x i j]
      exact h1
    have h2':advance (retreat (retreat x i) j) j=retreat x i:=advance_retreat _ _
    simp [actualLinearSignedSquare432,actualLinearSquareBase432,
      actualLinearSquareAxis432,stepVal,stepEnd,curl,h1,h2,h1',h2',
      retreat_comm x j i] <;> ring

theorem actualLinearReverseSteps432 (A:Cochain n)(x:Site n)(s:Step):
    stepVal A x s+stepVal A (stepEnd x s) (reverseStep s)=0:=by
  rcases s with j|j <;>
    simp [stepVal,stepEnd,reverseStep,retreat_advance,advance_retreat]

/-- Exact cancellation on the physical prefix route. -/
theorem actualLinearCancelPath432 (A:Cochain n)(x:Site n)(p q:List Step)(s:Step):
    sumSigned A x (p++s::reverseStep s::q)=sumSigned A x (p++q):=by
  rw [sumSigned_append,sumSigned_append]
  simp only [sumSigned]
  rw [cancel_end]
  linarith [actualLinearReverseSteps432 A (endSigned x p) s]

/-- One actual swap costs exactly the true signed elementary
circulation at the endpoint of its exact ordered prefix. -/
theorem actualLinearSwapPath432 (A:Cochain n)(x:Site n)(p q:List Step)(s t:Step):
    sumSigned A x (p++s::t::q)-sumSigned A x (p++t::s::q)=
      actualLinearSignedSquare432 A (endSigned x p) s t:=by
  rw [sumSigned_append,sumSigned_append]
  simp only [sumSigned,actualLinearSignedSquare432]
  rw [signed_step_comm (endSigned x p) s t]
  ring

/-- Local source magnitude per actual recorded edit, cancellation
and insertion are exactly zero. -/
def actualLinearEditCost432 (A:Cochain n)(x:Site n){p q:List Step}:Edit p q→ℝ
  | .swap a _ s t=>|actualLinearSignedSquare432 A (endSigned x a) s t|
  | .cancel _ _ _=>0
  | .insert _ _ _=>0

theorem actualLinearEditExact432 (A:Cochain n)(x:Site n){p q:List Step}(e:Edit p q):
    |sumSigned A x p-sumSigned A x q|=actualLinearEditCost432 A x e:=by
  cases e with
  | swap a b s t=>rw [actualLinearSwapPath432];rfl
  | cancel a b s=>rw [actualLinearCancelPath432,sub_self,abs_zero];rfl
  | insert a b s=>rw [actualLinearCancelPath432,sub_self,abs_zero];rfl

def actualLinearChainCost432 (A:Cochain n)(x:Site n){p q:List Step}:Chain p q→ℝ
  | .nil _=>0
  | .cons e t=>actualLinearEditCost432 A x e+actualLinearChainCost432 A x t

/-- Every intermediate signed path remains the literal native one.
Total discrepancy is controlled by the actual local swap roots. -/
theorem actualLinearChainBound432 (A:Cochain n)(x:Site n){p q:List Step}(t:Chain p q):
    |sumSigned A x p-sumSigned A x q|≤actualLinearChainCost432 A x t:=by
  induction t with
  | nil p=>simp [actualLinearChainCost432]
  | @cons p q r e t ih=>
    calc
      _=|(sumSigned A x p-sumSigned A x q)+(sumSigned A x q-sumSigned A x r)|:=by
        congr 1;ring
      _≤|sumSigned A x p-sumSigned A x q|+|sumSigned A x q-sumSigned A x r|:=abs_add_le _ _
      _≤_:=by rw [actualLinearEditExact432 A x e];exact add_le_add (le_refl _) ih

/-- A local cap is on precisely the recorded finite edits. This is
weaker than a global all-link curvature hypothesis. On a true local
rectangle the physical swap anchors lie inside its actual path hull. -/
def actualLinearChainLocalCap432 (A:Cochain n)(x:Site n)(D:ℝ){p q:List Step}:
    Chain p q→Prop
  | .nil _=>True
  | .cons e t=>actualLinearEditCost432 A x e≤(editSwaps e:ℝ)*D ∧
      actualLinearChainLocalCap432 A x D t

theorem actualLinearChainLocalCost432 (A:Cochain n)(x:Site n)(D:ℝ)
    {p q:List Step}(t:Chain p q)(h:actualLinearChainLocalCap432 A x D t):
    actualLinearChainCost432 A x t≤(chainSwaps t:ℝ)*D:=by
  induction t with
  | nil p=>simp [actualLinearChainCost432,chainSwaps]
  | @cons p q r e t ih=>
    simp only [actualLinearChainCost432,chainSwaps,Nat.cast_add,add_mul]
    exact add_le_add h.1 (ih h.2)

theorem actualLinearChainLocalBound432 (A:Cochain n)(x:Site n)(D:ℝ)
    {p q:List Step}(t:Chain p q)(h:actualLinearChainLocalCap432 A x D t):
    |sumSigned A x p-sumSigned A x q|≤(chainSwaps t:ℝ)*D:=
  (actualLinearChainBound432 A x t).trans (actualLinearChainLocalCost432 A x D t h)

end XuGap.ActualNativePathEdit948
#print axioms XuGap.ActualNativePathEdit948.actualLinearCancelPath432
#print axioms XuGap.ActualNativePathEdit948.actualLinearSwapPath432
#print axioms XuGap.ActualNativePathEdit948.actualLinearChainLocalBound432

#print axioms XuGap.ActualNativePathEdit948.actualLinearSignedSquare_absCurl432
