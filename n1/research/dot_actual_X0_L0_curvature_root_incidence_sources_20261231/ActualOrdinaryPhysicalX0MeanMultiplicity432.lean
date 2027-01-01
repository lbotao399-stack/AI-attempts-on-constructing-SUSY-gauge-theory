import ActualOrdinaryPhysicalX0FirstColumnCount432
import ActualOrdinaryPhysicalFineCellOrthogonality432

/-! Actual mean X0 pair multiplicity: fixed lifted sample point
has mass at most L^-4 (the exact residue law), and the actual
central physical fibre has exactly L^4 fine sites. These two
facts pay the replication once without assuming independent
or deduplicated sample choices. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N M:ℕ+}

def ActualStationarySampleLiftFiber432 (L J:ℕ)(z:LiftVector):Type:=
  {d:ActualFirstVariableOffsetChoice L J//actualFirstVariableOffset L J d=z}

instance (L J:ℕ)(z:LiftVector):Fintype (ActualStationarySampleLiftFiber432 L J z):=
  Fintype.ofFinite _

def actualStationarySampleLiftResidueEmbed432 (L m:ℕ)[NeZero L](z:LiftVector):
    ActualStationarySampleLiftFiber432 L (m+1) z↪actualFirstVariableResidueFiber L m
      (fun i=>(z i:ZMod L)) where
  toFun d:=⟨d.val,by intro i; unfold actualFirstVariableResidue;rw [d.property]⟩
  inj' :=by intro a b h; exact Subtype.ext (congrArg Subtype.val h)

theorem actualStationarySampleLiftFiberCount432 (L J:ℕ)(hL:0<L)(hJ:0<J)(z:LiftVector):
    Fintype.card (ActualStationarySampleLiftFiber432 L J z)≤L^(4*(J-1)):=by
  letI:NeZero L:=⟨hL.ne'⟩
  cases J with
  | zero=>omega
  | succ m=>
    have h:=Fintype.card_le_of_injective (actualStationarySampleLiftResidueEmbed432 L m z)
      (actualStationarySampleLiftResidueEmbed432 L m z).injective
    rw [actualFirstVariableResidueCard] at h
    simpa using h

theorem actualStationarySampleLiftWeight432 (L J:ℕ)(hL:0<L)(hJ:0<J)(z:LiftVector):
    (1/(L:ℝ)^(4*J))*(Fintype.card (ActualStationarySampleLiftFiber432 L J z):ℝ)
      ≤1/(L:ℝ)^4:=by
  have h:=actualStationarySampleLiftFiberCount432 L J hL hJ z
  have hLc:0<(L:ℝ):=by exact_mod_cast hL
  have hc:(Fintype.card (ActualStationarySampleLiftFiber432 L J z):ℝ)≤(L:ℝ)^(4*(J-1)):=by exact_mod_cast h
  have hpow:(L:ℝ)^(4*J)=(L:ℝ)^(4*(J-1))*(L:ℝ)^4:=by
    rw [←pow_add]
    congr 1
    omega
  rw [hpow]
  have h1:0<(L:ℝ)^(4*(J-1)):=by positivity
  field_simp [h1.ne',hLc.ne']
  nlinarith

abbrev ActualCentralPhysicalFiber432 (step:ActualOrdinaryHistoryStep)(y:Paper.Lattice M):Type:=
  {x:Paper.Lattice N//actualOrdinaryJointParent432 (M:=M) step x=y}

instance (step:ActualOrdinaryHistoryStep)(y:Paper.Lattice M):
    Fintype (ActualCentralPhysicalFiber432 (N:=N) step y):=Fintype.ofFinite _

def actualCentralPhysicalFiberEquiv432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(y:Paper.Lattice M):
    ActualCentralPhysicalFiber432 (N:=N) step y≃HistAlias step.L where
  toFun x:=actualA0FineResidue432 step x.val
  invFun r:=
    ⟨(actualPhysicalFineCellEquiv432 (N:=N) (M:=M) step hNM).symm (y,r),by
      have h:=congrArg Prod.fst
        ((actualPhysicalFineCellEquiv432 (N:=N) (M:=M) step hNM).apply_symm_apply (y,r))
      exact h⟩
  left_inv x:=by
    apply Subtype.ext
    change (actualPhysicalFineCellEquiv432 (N:=N) (M:=M) step hNM).symm (y,actualA0FineResidue432 step x.val)=x.val
    rw [←x.property]
    exact (actualPhysicalFineCellEquiv432 (N:=N) (M:=M) step hNM).symm_apply_apply x.val
  right_inv r:=by
    have h:=(actualPhysicalFineCellEquiv432 (N:=N) (M:=M) step hNM).apply_symm_apply (y,r)
    exact congrArg Prod.snd h

theorem actualCentralPhysicalFiberCount432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(y:Paper.Lattice M):
    Fintype.card (ActualCentralPhysicalFiber432 (N:=N) step y)=step.L^4:=by
  rw [Fintype.card_congr (actualCentralPhysicalFiberEquiv432 step hNM y)]
  simp [HistAlias,Fintype.card_fun]

theorem actualX0MeanLiftReplicationPrice432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hJ:0<step.J)(y:Paper.Lattice M)(z:LiftVector):
    (1/(step.L:ℝ)^(4*step.J))*
      (Fintype.card (ActualStationarySampleLiftFiber432 step.L step.J z):ℝ)*
      (Fintype.card (ActualCentralPhysicalFiber432 (N:=N) step y):ℝ)≤1:=by
  have h:=actualStationarySampleLiftWeight432 step.L step.J step.hL hJ z
  rw [actualCentralPhysicalFiberCount432 step hNM y]
  push_cast
  have hL:0<(step.L:ℝ)^4:=by positivity
  exact (mul_le_mul_of_nonneg_right h hL.le).trans_eq (by field_simp [hL.ne'])

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0MeanLiftReplicationPrice432
