import ActualOldHistorySameXCompression432

/-! Explicit structural path/lift isomorphism for original actual
countable path grammar. Do NOT rely on definitional equality of
Path projections through pow A n at variable n with differing
numeric A. These maps preserve the original numbered exponents,
intermediate vertices and true lifts. Values/read/weight
covariance are distinct receipts. Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section
variable {I J K Read:Type}
structure ActualOldColorPathLiftIso432
    (A B:ActualCountableColorPath I J Read) where
  shape:∀i j,A.Path i j≃B.Path i j
  lift:∀i j p,A.lift i j p=B.lift i j (shape i j p)

namespace ActualOldColorPathLiftIso432
def refl(A:ActualCountableColorPath I J Read):ActualOldColorPathLiftIso432 A A:=
  ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩

def add {A A' B B':ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A A')(v:ActualOldColorPathLiftIso432 B B'):
    ActualOldColorPathLiftIso432 (A.add B) (A'.add B') where
  shape i j:=Equiv.sumCongr (u.shape i j) (v.shape i j)
  lift i j p:=by cases p with
    | inl q=>exact u.lift i j q
    | inr q=>exact v.lift i j q

def scale {A B:ActualCountableColorPath I J Read}(u:ActualOldColorPathLiftIso432 A B)(c d:ℂ):
    ActualOldColorPathLiftIso432 (A.scale c) (B.scale d):=⟨u.shape,u.lift⟩

def adj {A B:ActualCountableColorPath I J Read}(u:ActualOldColorPathLiftIso432 A B):
    ActualOldColorPathLiftIso432 A.adj B.adj where
  shape i j:=u.shape j i
  lift i j p:=congrArg Neg.neg (u.lift j i p)

def mul {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    (u:ActualOldColorPathLiftIso432 A A')(v:ActualOldColorPathLiftIso432 B B'):
    ActualOldColorPathLiftIso432 (A.mul B) (A'.mul B') where
  shape i k:=Equiv.sigmaCongrRight (fun j=>Equiv.prodCongr (u.shape i j) (v.shape j k))
  lift i k p:=by
    rcases p with ⟨j,p,q⟩
    simp only [ActualCountableColorPath.mul,Equiv.sigmaCongrRight_apply,
      Equiv.prodCongr_apply]
    rw [u.lift i j p,v.lift j k q]

def pow [DecidableEq I] {A B:ActualCountableColorPath I I Read}
    (u:ActualOldColorPathLiftIso432 A B):
    (n:ℕ)→ActualOldColorPathLiftIso432 (ActualCountableColorPath.pow A n) (ActualCountableColorPath.pow B n)
  | 0=>refl _
  | n+1=>u.mul (pow u n)

def series {A B:ℕ→ActualCountableColorPath I J Read}
    (u:∀n,ActualOldColorPathLiftIso432 (A n) (B n))(c d:ℕ→ℂ):
    ActualOldColorPathLiftIso432 (ActualCountableColorPath.series c A) (ActualCountableColorPath.series d B) where
  shape i j:=Equiv.sigmaCongrRight (fun n=>(u n).shape i j)
  lift i j p:=(u p.1).lift i j p.2

def row {A A':ActualCountableColorPath I K Read}{B B':ActualCountableColorPath J K Read}
    (u:ActualOldColorPathLiftIso432 A A')(v:ActualOldColorPathLiftIso432 B B'):
    ActualOldColorPathLiftIso432 (A.row B) (A'.row B') where
  shape i k:=match i with | .inl j=>u.shape j k | .inr j=>v.shape j k
  lift i k p:=by cases i with
    | inl j=>exact u.lift j k p
    | inr j=>exact v.lift j k p

def left {A B:ActualCountableColorPath (I⊕J) K Read}(u:ActualOldColorPathLiftIso432 A B):
    ActualOldColorPathLiftIso432 A.left B.left where
  shape i k:=u.shape (.inl i) k
  lift i k p:=u.lift (.inl i) k p
def right {A B:ActualCountableColorPath (I⊕J) K Read}(u:ActualOldColorPathLiftIso432 A B):
    ActualOldColorPathLiftIso432 A.right B.right where
  shape i k:=u.shape (.inr i) k
  lift i k p:=u.lift (.inr i) k p

end ActualOldColorPathLiftIso432
end
end Step17Source.Occupied.Marked
