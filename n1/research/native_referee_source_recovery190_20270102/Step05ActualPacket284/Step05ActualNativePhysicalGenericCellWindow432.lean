import Step05ActualNativeLiftWindowEmbedding432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
variable {M:ℕ+}
local instance genericWinM:NeZero M.val:=⟨M.ne_zero⟩
local instance genericWinMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {A C:Type}
def rawTopNativePhysicalGenericCellWindow432(E:A≃NativeSite M.val×C)(P:ℕ)(hP:2*P<M.val):
    RawTopNativeLiftWindow432 P×C↪A where
  toFun p:=E.symm (rawTopNativeLiftWindowEmbed432 P hP p.1,p.2)
  inj' p q h:=by
    have hh:(rawTopNativeLiftWindowEmbed432 P hP p.1,p.2)=(rawTopNativeLiftWindowEmbed432 P hP q.1,q.2):=E.symm.injective h
    exact Prod.ext ((rawTopNativeLiftWindowEmbed432 P hP).injective (congrArg Prod.fst hh)) (congrArg (fun u:NativeSite M.val×C=>u.2) hh)
theorem rawTopNativePhysicalGenericCellWindowAnchor432(E:A≃NativeSite M.val×C)(P:ℕ)(hP:2*P<M.val)(p:RawTopNativeLiftWindow432 P×C):
    (E (rawTopNativePhysicalGenericCellWindow432 E P hP p)).1=rawTopNativeLiftWindowEmbed432 P hP p.1:=by
  change (E (E.symm (rawTopNativeLiftWindowEmbed432 P hP p.1,p.2))).1=_
  rw [Equiv.apply_symm_apply]
theorem rawTopNativePhysicalGenericCellWindowOutsideFar432(E:A≃NativeSite M.val×C)(P:ℕ)(hP:2*P<M.val)(p:A)
    (hp:∀q:RawTopNativeLiftWindow432 P×C,rawTopNativePhysicalGenericCellWindow432 E P hP q≠p):
    (P:ℝ)<dist (0:NativeSite M.val) (E p).1:=by
  by_contra! h
  obtain ⟨z,hz⟩:=rawTopNativeLiftWindowCoversBall432 P hP _ h
  apply hp (z,(E p).2)
  change E.symm (rawTopNativeLiftWindowEmbed432 P hP z,(E p).2)=p
  rw [hz,Prod.eta,Equiv.symm_apply_apply]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalGenericCellWindow432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalGenericCellWindowAnchor432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalGenericCellWindowOutsideFar432
