from pathlib import Path
import sys
p=Path(sys.argv[1]);s=p.read_text()
old='''  let B:=MasterPriorSupport l I cs j a b d bs k∪MasterPriorMaskSupport l I cs j a b d bs k
  match actualOldComponentInheritedRole432 DMn.shape SLMn.shape mult Bset Kset O k with'''
new='''  let ords:=actualExplicitMasterRegionOrdinalsAtJan02 j k
  let labels:=actualExplicitMasterOwnedAbsoluteLabelsJan02 j a b d bs k
  let Q:=actualExplicitMasterAssignmentOperandSeedsJan02 k ords labels∪
    actualExplicitMasterRegionOperandSeedsJan02 k ords∪
    actualExplicitMasterRegionOwnerBoundaryAtJan02 seedIso regionNameIso ords
  let B:=MasterPriorSupport l I cs j a b d bs k∪MasterPriorMaskSupport l I cs j a b d bs k∪
    actualRegionQuerySupportJan02 Xseed C.gaugeStep.L Q
  match actualOldComponentInheritedRole432 DMn.shape SLMn.shape mult Bset Kset O k with'''
assert s.count(old)==1, s.count(old)
p.write_text(s.replace(old,new))
