#!/usr/bin/env python3
"""Use old exact R0 theorem with live owner receipt, no weight changes."""
import pathlib
import sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
def replace_once(a,b):
    global s
    assert s.count(a) == 1, (a, s.count(a))
    s = s.replace(a,b,1)
replace_once("import ActualExplicitGaugeOwnerOptionalJan02\n",
             "import ActualExplicitGaugeOwnerOptionalJan02\nimport ActualOldReverseLocalOwnerLiveScalarPrice432\n")
replace_once("""    (hNum:∀owner∈actualExplicitMasterLocalOwnersJan02 anchor σ ls,∀z,
      let OV:=actualExplicitMasterLocalOwnerValuesJan02 anchor σ
      GeneratedOwnerNumerics""",
"""    (hNumLive:∀owner∈actualExplicitMasterLocalOwnersJan02 anchor σ ls,∀z,
      let OV:=actualExplicitMasterLocalOwnerValuesJan02 anchor σ
      actualOldReverseSelectedOwnerFactor432 OG OV β owner z≠0→
      GeneratedOwnerNumerics""")
replace_once("XuGap.ActualGeneratedComponentIntegrated851.actualOldReverseLocalOwnerScalarPrice432\n",
             "XuGap.ActualGeneratedComponentIntegrated851.actualOldReverseLocalOwnerLiveScalarPrice432\n")
replace_once("hw hsum hNoInner hNum\n","hw hsum hNoInner hNumLive\n")
pathlib.Path(sys.argv[2]).write_text(s)
