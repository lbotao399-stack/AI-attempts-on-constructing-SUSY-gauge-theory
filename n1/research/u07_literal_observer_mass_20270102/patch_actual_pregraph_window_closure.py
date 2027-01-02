"""Source-only insertion for the actual direct master, no in-place edit.
Use on the current construction branch before graph selection/fitting.
"""
import sys
from pathlib import Path
src=Path(sys.argv[1]).read_text()
start=src.index("def actualExplicitTrueGlobalMasterRecordJan02 ")
end=src.index("\nlocal notation \"BaseGB\"", start)
old=src[start:end]
assert old.count("actualExplicitCompleteGlobalBranchJan02")==1
exact="(MasterPriorWithOrbit l I cs j a b d bs choices)"
assert old.count(exact)==1
skeleton=old.replace("def actualExplicitTrueGlobalMasterRecordJan02","def actualExplicitMasterWindowSkeletonJan02",1)
head=old[:old.index(":=\n")]
assert head.endswith(")")
window=head.replace("def actualExplicitTrueGlobalMasterRecordJan02","def actualExplicitMasterKeyWindowClosureJan02",1)
# The original last parameter is choices, close parenthesis retained.
window=window+"(k:Key):Packet:=\n"
window+="""
  let S0:=actualExplicitMasterWindowSkeletonJan02 l I cs j a b d bs choices
  actualOldCurrentReadPacketUnion432
    (actualEmittedKeyWindowClosureJan02 T C.cutC cut sites r Tree v.tc v.rsel wMaster
      (S0.keyRaw k) (S0.keyZ k))
    (actualEmittedWindowMaskPacketJan02 T cut wMaster r (S0.keyRaw k) (S0.keyZ k))

"""
mask=head.replace("def actualExplicitTrueGlobalMasterRecordJan02","def actualExplicitMasterKeyWindowMaskSupportJan02",1)
mask=mask+"(k:Key):Finset (NativeSite M.val):=\n"
mask+="""
  let S0:=actualExplicitMasterWindowSkeletonJan02 l I cs j a b d bs choices
  actualEmittedWindowMaskSupportJan02 T cut wMaster Xseed r
    (S0.keyRaw k) (S0.keyZ k)

"""
augment="""(fun k=>actualOldCurrentReadPacketUnion432
      ((MasterPriorWithOrbit l I cs j a b d bs choices) k)
      (actualExplicitMasterKeyWindowClosureJan02 l I cs j a b d bs choices k))"""
final=old.replace(exact,augment,1)
support="(MasterPriorWithOrbitSupport l I cs j a b d bs)"
assert final.count(support)==1
final=final.replace(support,"""(fun k=>((MasterPriorWithOrbitSupport l I cs j a b d bs) k)∪
      actualExplicitMasterKeyWindowMaskSupportJan02 l I cs j a b d bs choices k)""",1)
role="MasterWholeSiteReads l I cs j a b d bs k)"
assert final.count(role)==1
final=final.replace(role,"""MasterWholeSiteReads l I cs j a b d bs k++
      (actualExplicitMasterKeyWindowMaskSupportJan02 l I cs j a b d bs choices k).toList.map
        (fun y=>ActualOldPhysicalRead432.coarseSite (fromNativeSite y)))""",1)
s=src[:start]+"""/-- Fresh structural skeleton only: no selected class or
numerical component integral is taken from this table.
Its exact key raw/Z rosters determine the original per-key
own-window numerical dependency before the FINAL graph. -/
"""+skeleton+"""
/-- True same-key full numerical own-window and direct copied
replica closure. The source is literal from the actual master
T, native wMaster, current stage and selected physical tree. -/
"""+window+"""
/-- The exact local positive and negative physical mask-query
support, with actual possible seed incidence and tree-tag sources. -/
"""+mask+"""
/-- The FINAL original complete global graph includes these
actual dependency inputs as direct raw/held registry entries.
Only this augmented table is used by the subsequent graph
selection and normalized component evaluation. -/
"""+final+src[end:]
if "import ActualEmittedWindowMaskQueriesJan02\n" not in s:
    s="import ActualEmittedWindowMaskQueriesJan02\n"+s
needle="def actualExplicitMasterTraceUsedJan02(anchor:Key)(σ:Signature)"
assert s.count(needle)==1
i=s.index(needle)
new="""/-- Exact retained previous output-held numerical links for
this actual resolved trace, from the FINAL pregraph window
closure above. These—not eliminated fine source reads—become
the next raw arguments. -/
def actualExplicitMasterTraceHeldRegistryJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ):Finset (Link M.val):=
  σ.members.biUnion (GlobalTable (actualExplicitMasterLocalRepresentativeJan02 anchor σ ls)).keyCoarse

"""
s=s[:i]+new+s[i:]
Path(sys.argv[2]).write_text(s)
print("PASS: one original master definition replaced by structural skeleton + literal numerical/mask own-window closure + final original graph; one trace-held registry inserted")
