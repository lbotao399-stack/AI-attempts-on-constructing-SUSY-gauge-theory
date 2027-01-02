import ActualFirstWholePreUsed432
import B7ActualFirstVariableCorrectedHeldGraphLog432

/-! Protect the actual grouped first graph and raw-flat compression
log coefficients BEFORE multiplying intact D and expanding defaults.
The literal path shape, finite keep and original exponent keys remain.
Source candidate: the actual physical probe and selector admission is
proved mathematically in the companion source; no native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
variable {Z S T:Type}
variable (A:ActualHeldPathFamily Z S T)
variable (shortNoOwner:∀i j,A.shape.Path i j→Bool)
variable (probe:∀i j,A.shape.Path i j→List (Z→ℝ))
variable (χ:ℝ→ℝ)

def firstActualPostProtector432(z:Z)(i:S)(j:T)(p:A.shape.Path i j):ℝ:=
  if shortNoOwner i j p then ((probe i j p).map (fun q=>χ (q z))).prod else 1

def firstActualProtectedPostFamily432:ActualHeldPathFamily Z S T where
  shape:=A.shape
  coeff z i j p:=(firstActualPostProtector432 A shortNoOwner probe χ z i j p:ℂ)*A.coeff z i j p

theorem firstActualPostProtectorOnIntact432(z:Z)
    (h:∀i j p,shortNoOwner i j p=true→∀q∈probe i j p,χ(q z)=1)
    (i:S)(j:T)(p:A.shape.Path i j):
    firstActualPostProtector432 A shortNoOwner probe χ z i j p=1:=by
  classical
  unfold firstActualPostProtector432
  split
  · rename_i hp
    apply List.prod_eq_one
    intro x hx
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hx
    exact h i j p hp q hq
  · rfl

theorem firstActualProtectedPostAtIntact432(z:Z)
    (h:∀i j p,shortNoOwner i j p=true→∀q∈probe i j p,χ(q z)=1):
    (firstActualProtectedPostFamily432 A shortNoOwner probe χ).at z=A.at z:=by
  unfold ActualHeldPathFamily.at firstActualProtectedPostFamily432
  congr 1
  funext i j p
  rw [firstActualPostProtectorOnIntact432 A shortNoOwner probe χ z h i j p]
  simp

/-- Undivided intact source identity. The caller uses the actual
Graph/Log whole exponent or finite numbered post-vector as F.
No quotient by D, and no requirement χ=1 after defaults omitted. -/
theorem firstActualProtectedPostUndivided432(D:Z→ℂ)
    (F:Z→PathMatrix S T→ℂ)
    (h:∀z,D z≠0→∀i j p,shortNoOwner i j p=true→∀q∈probe i j p,χ(q z)=1)
    (z:Z):
    D z*F z ((firstActualProtectedPostFamily432 A shortNoOwner probe χ).at z)=D z*F z (A.at z):=by
  by_cases hz:D z=0
  · simp [hz]
  · rw [firstActualProtectedPostAtIntact432 A shortNoOwner probe χ z (h z hz)]

end Step17Source.Occupied.Marked.OlderReferenceFirst
