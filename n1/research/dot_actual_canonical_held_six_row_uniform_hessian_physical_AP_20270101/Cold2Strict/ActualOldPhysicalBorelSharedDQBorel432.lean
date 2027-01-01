import ActualOldPhysicalSelectedDQBorel432
import ActualOldPhysicalBorelSharedBank432

/-! Actual same original shared table Z(U) from the Borel
compact selector, literal physical bond D from that T. The
numeric selected DQ is Borel without arbitrary DQ callback.
Actual selected mask and true nonzero mean remain explicit. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualFrameCompletedProjector851
noncomputable section
attribute [local instance] Classical.propDecidable
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T0:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)
variable (Z:Config N.val→Site M.val→FrameVec I)

def actualOldBorelSharedPhysicalBond432(b:Link M.val)(U:Config N.val):
    ActualFirstProtectedBondRecord432 N (I:=I) L J:=
  actualFirstSharedSiteBondRecord432 N M L J {T0 with z:=Z U} hL hNM b

theorem actualOldBorelSharedPhysicalBondRead432(b:Link M.val)(U:Config N.val):
    actualOldBorelSharedPhysicalBond432 N M L J T0 hL hNM Z b U=
      {actualFirstSharedSiteBondRecord432 N M L J T0 hL hNM b with
        zL:=Z U b.1,zR:=Z U (advance b.1 b.2)}:=rfl

theorem actualOldPhysicalBorelSharedDQBorel432(hZ:Measurable Z)
    (b:Link M.val)(q:ActualOldDirectCol432 N)(a:Fin 3)
    (S:Set (Config N.val))(hS:MeasurableSet S)
    (hn:∀U∈S,actualOldDirectReferencePredictorMatrix432 N U
      (actualOldBorelSharedPhysicalBond432 N M L J T0 hL hNM Z b U)≠0):
    Measurable (fun U=>if U∈S then
      actualOldDirectReferenceDQValue432 N U
        (actualOldBorelSharedPhysicalBond432 N M L J T0 hL hNM Z b U) a q else 0):=by
  simp_rw [actualOldBorelSharedPhysicalBondRead432 N M L J T0 hL hNM Z] at hn ⊢
  exact actualOldPhysicalSelectedDQBorel432 N
    (actualFirstSharedSiteBondRecord432 N M L J T0 hL hNM b) id
    (fun U=>Z U b.1) (fun U=>Z U (advance b.1 b.2)) measurable_id
    ((measurable_pi_apply b.1).comp hZ) ((measurable_pi_apply (advance b.1 b.2)).comp hZ)
    q a S hS hn
/-- Consume the actual certified Borel shared compact minimizer, not
an arbitrarily supplied measurable frame table. -/
theorem actualOldPhysicalChosenSharedDQBorel432
    (b:Link M.val)(q:ActualOldDirectCol432 N)(a:Fin 3)
    (S:Set (Config N.val))(hS:MeasurableSet S)
    (hn:∀U∈S,actualOldDirectReferencePredictorMatrix432 N U
      (actualFirstSharedSiteBondRecord432 N M L J
        (actualOldPhysicalBorelSharedTable432 N M L J T0 hL hNM U) hL hNM b)≠0):
    Measurable (fun U=>if U∈S then actualOldDirectReferenceDQValue432 N U
      (actualFirstSharedSiteBondRecord432 N M L J
        (actualOldPhysicalBorelSharedTable432 N M L J T0 hL hNM U) hL hNM b) a q else 0):=
  actualOldPhysicalBorelSharedDQBorel432 N M L J T0 hL hNM
    (actualOldPhysicalBorelSharedRead432 N M L J T0 hL hNM)
    (actualOldPhysicalBorelSharedReadMeasurable432 N M L J T0 hL hNM) b q a S hS hn
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalBorelSharedDQBorel432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalChosenSharedDQBorel432
