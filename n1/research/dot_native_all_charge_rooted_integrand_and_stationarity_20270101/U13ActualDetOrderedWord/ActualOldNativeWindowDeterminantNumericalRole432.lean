import ActualOldNativePhysicalWindowResidualUnified432
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! Actual (10.24),(11.4) first determinant scalar label numerics.
All entries use actual selected A/window roster, empty-sector same
tag Aflat and same physical scalar coordinate roots. Negative-log
sign convention for exp(-F)-1. This file gives exact label values
and finite ordered powers, not a spectral/log-integrability proof. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set
open XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
variable {G:Type} [Fintype G] [DecidableEq G]

/-- True ordered matrix path with n intermediate scalar coordinates
and n+1 factors. Color multiplicities are in G already. -/
def actualWindowOrderedWord432 (T:Matrix G G ℝ)(i j:G):
    (n:ℕ)→(Fin n→G)→ℝ
  | 0,_=>T i j
  | n+1,w=>T i (w 0)*actualWindowOrderedWord432 T (w 0) j n (fun a=>w a.succ)

/-- Exact finite ordered-word sum, no cancellation or deletion of
repeated intermediate coordinates. -/
theorem actualWindowOrderedWord_sum432
    (T:Matrix G G ℝ)(n:ℕ)(i j:G):
    (∑ w:Fin n→G,actualWindowOrderedWord432 T i j n w)=(T^(n+1)) i j:=by
  induction n generalizing i j with
  | zero =>
    simp [actualWindowOrderedWord432,pow_one]
  | succ n ih =>
    let e : G×(Fin n→G) ≃ (Fin (n+1)→G) := Fin.consEquiv (fun _=>G)
    calc
      _=∑ p:G×(Fin n→G),actualWindowOrderedWord432 T i j (n+1) (e p):=by
        exact (Fintype.sum_equiv e _ _ (fun _=>rfl)).symm
      _=∑ x:G,∑ w:Fin n→G,T i x*actualWindowOrderedWord432 T x j n w:=by
        simp [e,Fintype.sum_prod_type,actualWindowOrderedWord432,Fin.consEquiv]
      _=∑ x:G,T i x*(T^(n+1)) x j:=by
        simp_rw [←Finset.mul_sum,ih]
      _=(T * T^(n+1)) i j:=by rw [Matrix.mul_apply]
      _=_:=by rw [←pow_succ']

/-- One actual diagonal Rtilde E^n path. n=k+1, with its first R
edge and k+1 residual edges, keeping original trace starting site.
Do NOT move R around a local diagonal root by a cyclic trace. -/
def actualFirstWindowResolventWord432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(u:ℝ)(i x:G)
    (k:ℕ)(w:Fin k→G):ℝ:=
  actualRtilde A O u i x *
    actualWindowOrderedWord432 (actualDefect A O u) x i k w

theorem actualFirstWindowResolventWord_sum432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(u:ℝ)(i:G)(k:ℕ):
    (∑ x:G,∑ w:Fin k→G,actualFirstWindowResolventWord432 A O u i x k w)=
      (actualRtilde A O u*(actualDefect A O u)^(k+1)) i i:=by
  unfold actualFirstWindowResolventWord432
  simp_rw [←Finset.mul_sum,actualWindowOrderedWord_sum432]
  rw [Matrix.mul_apply]

/-- Local log row difference, exactly canonical spectral-log
resolvent representation under positive selected and flat Gram.
Half factor is original negative log in (11.4). -/
def actualFirstWindowPairedLocalLog432
    (A Aflat:Matrix G G ℝ)(O Oflat:NativeWindowRoster G)(i:G):ℝ:=
  (1/2:ℝ)*∫ u in Ioi (0:ℝ),
    actualRtilde Aflat Oflat u i i-actualRtilde A O u i i

/-- Distinct physical signed log tail labels. 'reference' carries
flat same-tag window, not an independent fitted determinant.
Symmetric covariance chain occurs only for actual selected A. -/
inductive ActualFirstDeterminantLabel432 (G:Type) where
  | localPair (i:G)
  | windowTail (reference:Bool) (i x:G) (k:ℕ) (w:Fin k→G)
  | covarianceTail (i:G) (k:ℕ) (w:Fin k→G)

/-- Literal complete ordered scalar coordinates read, with start,
repeated labels, and the terminal start implicit in the cyclic
path. Actual complete support enlarges every coordinate by its own
window/negative/tag/read closure, at both ends where specified. -/
def actualFirstDeterminantRead432 : ActualFirstDeterminantLabel432 G→List G
  | .localPair i=>[i]
  | .windowTail _ i x _ w=>i::x::List.ofFn w++[i]
  | .covarianceTail i _ w=>i::List.ofFn w++[i]

/-- Full negative-log coefficient F for its one optional Mayer.
Window logdet A tails carry −(−1)^n/2; flat counterparts opposite.
Symmetric logdet correction carries −(−1)^(n−1)/(2n).
All n≥1. LocalPair evaluated once, with both actual window reads. -/
def actualFirstDeterminantNegativeLog432
    (A Aflat:Matrix G G ℝ)(O Oflat:NativeWindowRoster G):
    ActualFirstDeterminantLabel432 G→ℝ
  | .localPair i=>actualFirstWindowPairedLocalLog432 A Aflat O Oflat i
  | .windowTail ref i x k w=>
    let B:=if ref then Aflat else A
    let W:=if ref then Oflat else O
    (if ref then (1:ℝ) else -1)*(-1:ℝ)^(k+1)/2 *
      (∫ u in Ioi (0:ℝ),actualFirstWindowResolventWord432 B W u i x k w)
  | .covarianceTail i k w=>
    -(-1:ℝ)^k/(2*(k+1:ℕ)) *
      actualWindowOrderedWord432 (A*actualSymCovariance A O-1) i i k w

/-- Physical link-block key. G=E×Fin3 is the actual fine-link/color
coordinate roster. Keep local trace grouped across ALL three colors
before forming one Mayer factor; this is essential for flat linear
color cancellation. Long paths keep each resolved color label. -/
inductive ActualFirstPhysicalDeterminantLabel432 (E:Type) where
  | localPair (e:E)
  | windowTail (reference:Bool) (i x:E×Fin 3) (k:ℕ) (w:Fin k→E×Fin 3)
  | covarianceTail (i:E×Fin 3) (k:ℕ) (w:Fin k→E×Fin 3)

variable {E:Type} [Fintype E] [DecidableEq E]

def actualFirstPhysicalDeterminantNegativeLog432
    (A Aflat:Matrix (E×Fin 3) (E×Fin 3) ℝ)
    (O Oflat:NativeWindowRoster (E×Fin 3)):
    ActualFirstPhysicalDeterminantLabel432 E→ℝ
  | .localPair e=>∑ c:Fin 3,actualFirstWindowPairedLocalLog432 A Aflat O Oflat (e,c)
  | .windowTail ref i x k w=>
      actualFirstDeterminantNegativeLog432 A Aflat O Oflat (.windowTail ref i x k w)
  | .covarianceTail i k w=>
      actualFirstDeterminantNegativeLog432 A Aflat O Oflat (.covarianceTail i k w)

def actualFirstPhysicalDeterminantReads432 :
    ActualFirstPhysicalDeterminantLabel432 E→List (E×Fin 3)
  | .localPair e=>List.ofFn (fun c:Fin 3=>(e,c))
  | .windowTail ref i x k w=>actualFirstDeterminantRead432 (.windowTail ref i x k w)
  | .covarianceTail i k w=>actualFirstDeterminantRead432 (.covarianceTail i k w)

/-- Complete local trace before absolute norm, not three unrelated
Mayer factors. The raw/flat same-tag read is included for each c. -/
theorem actualFirstPhysicalLocalPair_sum432
    (A Aflat:Matrix (E×Fin 3) (E×Fin 3) ℝ)
    (O Oflat:NativeWindowRoster (E×Fin 3)) :
    (∑ e:E,actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.localPair e)) =
      ∑ i:E×Fin 3,actualFirstWindowPairedLocalLog432 A Aflat O Oflat i:=by
  simp [actualFirstPhysicalDeterminantNegativeLog432,Fintype.sum_prod_type]


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualWindowOrderedWord_sum432
#print axioms Step17Source.Occupied.Marked.actualFirstWindowResolventWord_sum432

#print axioms Step17Source.Occupied.Marked.actualFirstPhysicalLocalPair_sum432
