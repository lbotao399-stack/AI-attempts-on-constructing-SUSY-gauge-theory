import ActualOccupiedFirstPhysicalNeumann432

/-! Actual primitive chronological open and pair banks from the SAME
countable corrected compression. Graph is the post-Wick output
difference; scalar trace separately rooted. No additional inverse,
determinant, or output-target-dependent Wick law. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}

namespace ActualCountableColorPath
variable {I J K:Type}
def left (A:ActualCountableColorPath (I⊕J) K Read):ActualCountableColorPath I K Read where
  Path i k:=A.Path (.inl i) k
  coeff i k:=A.coeff (.inl i) k
  lift i k:=A.lift (.inl i) k
  reads i k:=A.reads (.inl i) k
  weight i k:=A.weight (.inl i) k
  weight_nonneg i k:=A.weight_nonneg (.inl i) k

def right (A:ActualCountableColorPath (I⊕J) K Read):ActualCountableColorPath J K Read where
  Path j k:=A.Path (.inr j) k
  coeff j k:=A.coeff (.inr j) k
  lift j k:=A.lift (.inr j) k
  reads j k:=A.reads (.inr j) k
  weight j k:=A.weight (.inr j) k
  weight_nonneg j k:=A.weight_nonneg (.inr j) k
end ActualCountableColorPath

variable (S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read)
variable (B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (H Cout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (KT:ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read)

def actualColorInternal (z:ℂ):ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  (B.mul KT.left).mul (actualColorAF S z)

def actualColorParticleEnd (z:ℂ):ActualCountableColorPath (SpinSite M) (SpinSite N) Read:=
  KT.right.mul (actualColorAF S z)

def actualColorHoleEnd (z:ℂ):ActualCountableColorPath (SpinSite N) (SpinSite M) Read:=
  ((B.mul KT.left).mul (actualColorAG S z)).mul H

def actualColorOutputGraph (z:ℂ):ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  (((KT.right.mul (actualColorAG S z)).mul H).scale (-1)).add (Cout.scale (-1))

/-- The actual finite-color-entry resolver. Intermediate color was
whole through every raw−flat grouping above; only now expose the
fixed endpoint color coordinates to actual third-list W. -/
def actualResolvedColorCoefficient {I J:Type}
    (A:ActualCountableColorPath I J Read)
    (i:I×Fin 3)(j:J×Fin 3)(p:A.Path i.1 j.1):ℂ:=
  A.coeff i.1 j.1 p i.2 j.2

/-- Actual required countable coefficient family on one common
chart. The finite canonical path truncation is a subtype of the
complete actual path bank, never an approximate newly fitted field. -/
def actualResolvedColorFinite {I J:Type}
    (A:ActualCountableColorPath I J Read)(keep:∀i j,Finset (A.Path i j)):
    OriginalActualCompletePathMatrix948.PathMatrix (I×Fin 3) (J×Fin 3) where
  Path i j:=keep i.1 j.1
  finite _ _:=inferInstance
  coef i j p:=actualResolvedColorCoefficient A i j p.val
  weight i j p:=A.weight i.1 j.1 p.val
  weight_nonneg i j p:=A.weight_nonneg i.1 j.1 p.val

end Step17Source.Occupied.Marked
