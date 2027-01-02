import ActualFirstSignedPhysicalStoredRead432
import ActualCompoundSelectedCurvatureJet432
import ActualFirstProtectedReferenceDQ432

/-! Source candidate for literal signed physical column missing alias.
Each channel derivative is pulled back from its own positive stored
coordinates to one common physical raw link/color, retaining the
actual negative unitary adjoint. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators Matrix
variable (N M:ℕ+)
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M

/-- Positive left color unchanged; negative left color is minus
Ad(U_q^{-1}) of the physical insertion. Use actual unitary matrix
star, not abstract totalized matrix inverse. -/
def actualFirstSignedPhysicalColumn432
    (h:H)(center:Paper.Lattice N)(Ucopy:Paper.GaugeField(N*2))
    (φ:FineCol N→ℝ)(q:FineLink N)(c:Fin 3):ℝ:=by
  classical
  exact ∑ e:FineLink N,
    if actualFirstSignedFineStoredAt432 N h center e=q then
      ∑ a:Fin 3,φ (e,a) *
        (if h.2 e.2 then if a=c then 1 else 0
          else colorCoeff (-(star ((Ucopy q).val) * colorBasis c * (Ucopy q).val)) a)
    else 0

def actualFirstSignedDF432
    (cutF:Paper.Lattice(N*2))(center:Paper.Lattice N)(Ucopy:Paper.GaugeField(N*2))
    (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
    (h:H)(p:F)(c:Fin 3)(q:FineCol N):ℝ:=
  actualFirstSignedPhysicalColumn432 N h center Ucopy
    (compoundActualCurvatureDerivative N M cutF X h p c) q.1 q.2

def actualFirstSignedDQ432
    (center:Paper.Lattice N)(Ucopy:Paper.GaugeField(N*2))
    (D:H→B→Fin 3→FineCol N→ℝ)
    (h:H)(b:B)(c:Fin 3)(q:FineCol N):ℝ:=
  actualFirstSignedPhysicalColumn432 N h center Ucopy (D h b c) q.1 q.2

end Step17Source.Occupied.HardTwo
