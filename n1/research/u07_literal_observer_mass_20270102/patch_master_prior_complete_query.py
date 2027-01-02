from pathlib import Path
import sys
p=Path(sys.argv[1])
s=p.read_text()
imp='import ActualEmittedWindowMaskQueriesJan02\n'
assert s.count(imp)==1
s=s.replace(imp,imp+'import ActualIntrinsicLocalPriorCompleteQueryJan02\n')
needle='variable (globalBaseZSource:Key→Finset Act)\nlocal notation "MasterPriorWithOrbit"'
assert s.count(needle)==1
insert='''variable (globalBaseZSource:Key→Finset Act)
-- Complete actual prior remote and active-mask queries: the
-- original full physical E argument list and separate orbit
-- registration (or K's full argument list) determine the
-- exact outer/nested freeze query and original parent tags.
-- No extra numerical factor or active z; Bad(V) held face
-- links and all possible typed seed labels enter before graph.
local notation "MasterPriorMaskQuery" l I cs j a b d bs k=>
  (match actualOldComponentInheritedRole432 DMn.shape SLMn.shape mult Bset Kset O k with
  | some (.inl e)=>
    let R0:=explicitWholeSiteFullRemoteRosterJan02 (fun e:E=>mult (.inl e)) Tree
      (globalRemote l I cs j a b d bs) (globalFullRaw l I cs j a b d bs)
    (actualIntrinsicPriorECompleteQueryJan02 C.gaugeStep r (fun e:E=>mult (.inl e)) R0 e
      (globalFullRaw l I cs j a b d bs e) (OrbitFullRaw l I cs j a b d bs e),
     actualIntrinsicPriorERemoteTestLinksJan02 C.gaugeStep r (fun e:E=>mult (.inl e)) R0 e
      (globalFullRaw l I cs j a b d bs e) (OrbitFullRaw l I cs j a b d bs e))
  | some (.inr (.inr q))=>
    let Kraw:=actualExplicitMasterKFullRawJan02 l I cs j a b d bs q
    (actualIntrinsicPriorArgumentQueryJan02 C.gaugeStep r Kraw,Kraw)
  | _=>(∅,∅))
local notation "MasterPriorMaskPacket" l I cs j a b d bs k=>
  (let Q:=MasterPriorMaskQuery l I cs j a b d bs k
   actualIntrinsicPriorQueryPacketJan02 (I:=Act) C.gaugeStep Q.1 Q.2)
local notation "MasterPriorMaskSupport" l I cs j a b d bs k=>
  (let Q:=MasterPriorMaskQuery l I cs j a b d bs k
   actualIntrinsicPriorQuerySupportJan02 C.gaugeStep Xseed Q.1 Q.2)
local notation "MasterPriorWithOrbit"'''
s=s.replace(needle,insert)
needle='''  let P:=actualOldCurrentReadPacketUnion432 (MasterPrior l I cs j a b d bs choices k)
    {z:=globalBaseZSource k}
  match actualOldComponentInheritedRole432 DMn.shape SLMn.shape mult Bset Kset O k with'''
assert s.count(needle)==1
s=s.replace(needle,'''  let P0:=actualOldCurrentReadPacketUnion432 (MasterPrior l I cs j a b d bs choices k)
    {z:=globalBaseZSource k}
  let P:=actualOldCurrentReadPacketUnion432 P0 (MasterPriorMaskPacket l I cs j a b d bs k)
  match actualOldComponentInheritedRole432 DMn.shape SLMn.shape mult Bset Kset O k with''')
needle='''  let B:=MasterPriorSupport l I cs j a b d bs k
  match actualOldComponentInheritedRole432 DMn.shape SLMn.shape mult Bset Kset O k with'''
assert s.count(needle)==1
s=s.replace(needle,'''  let B:=MasterPriorSupport l I cs j a b d bs k∪MasterPriorMaskSupport l I cs j a b d bs k
  match actualOldComponentInheritedRole432 DMn.shape SLMn.shape mult Bset Kset O k with''')
p.write_text(s)
