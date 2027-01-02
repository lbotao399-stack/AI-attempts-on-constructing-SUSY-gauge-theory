from pathlib import Path
import sys
p=Path(sys.argv[1]);s=p.read_text()
def repl(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:120])
    s=s.replace(a,b)
start=s.index('theorem actualExplicitMasterStructuralRemoteDecisionEqJan02')
end=s.index('\ntheorem actualExplicitMasterTraceGuardLocalEqJan02',start)
old=s[start:end]
# The existing proof already establishes the exact H600 geometry
# equality; expose it without weakening to Boolean remote equality.
sig=old[:old.index('    remoteComplete p.1.1')]
sig=sig.replace('actualExplicitMasterStructuralRemoteDecisionEqJan02','actualExplicitMasterStructuralRemote600EqJan02')
ret='''    actualOldWholeSiteRemote600Read432 C.gaugeStep.L r
      (explicitWholeSiteFullRemoteRosterJan02 (fun e:E=>mult (.inl e)) Tree
        (globalRemote p.1.1 (Marks p) (gcs p) (gj p) (ga p) (gc p) (gd p) (gbs p))
        (globalFullRaw p.1.1 (Marks p) (gcs p) (gj p) (ga p) (gc p) (gd p) (gbs p))) e=
    actualOldWholeSiteRemote600Read432 C.gaugeStep.L r
      (explicitWholeSiteFullRemoteRosterJan02 (fun e:E=>mult (.inl e)) Tree
        (globalRemote p'.1.1 (Marks p') (gcs p') (gj p') (ga p') (gc p') (gd p') (gbs p'))
        (globalFullRaw p'.1.1 (Marks p') (gcs p') (gj p') (ga p') (gc p') (gd p') (gbs p'))) e:=by
'''
body=old[old.index('  classical'):old.index('  constructor\n  · change actualOldWholeSiteCompleteRemote432')]
helper='''/-- Actual original remote geometry equality on the reconstructed
local owner. Retain the complete outer H600 site query,
not just the final Boolean result. -/
'''+sig+ret+body+'  exact h600\n'
s=s[:start]+helper+'\n'+s[start:]
# Make deterministic final assembled mask query equality from
# the same actual structural witness argument as existing guardExact.
start=s.index('theorem actualExplicitMasterFinalGuardExactJan02')
end=s.index('/-- Concrete checks of the actual deterministic assembled branch.',start)
old=s[start:end]
prefix=old[:old.index('  change GuardOf pF.1.1')].replace('actualExplicitMasterFinalGuardExactJan02','actualExplicitMasterFinalMaskQueryExactJan02').replace(').guard=(t k).guard',').maskQuery=(t k).maskQuery')
ebody=old[old.index('      have ⟨hS,hRaw,hOrbit⟩:='):old.index('      have ⟨hremote,hargs⟩:=')]
kbody=old[old.index('        have hl:=actualExplicitMasterTraceStructuralSourceEqJan02'):old.index('        simp only [explicitWholeSiteRecipeJan02')]
whole='''/-- Exact per-key derived prior mask query after reconstructing
the whole actual branch (not an independent witness premise).
It uses the same original local structural first/region/slot
correspondence, full raw/orbit and actual H600 geometry. -/
'''+prefix+'''  change MasterPriorMaskQuery pF.1.1 (Marks pF) (gcs pF) (gj pF) (ga pF) (gc pF) (gd pF) (gbs pF) k=
    MasterPriorMaskQuery p.1.1 (Marks p) (gcs p) (gj p) (ga p) (gc p) (gd p) (gbs p) k
  cases h:actualOldComponentInheritedRole432 DMn.shape SLMn.shape mult Bset Kset O k with
  | none=>simp [h]
  | some role=>
    cases role with
    | inl e=>
'''+ebody+'''      have h600:=actualExplicitMasterStructuralRemote600EqJan02 pF p e k h hv hv' hm hm' hbase hS hRaw
      simp only [h,actualIntrinsicPriorECompleteQueryJan02,actualIntrinsicPriorERemoteTestLinksJan02,
        actualOldWholeSiteCompleteRemoteQuery432,actualOldWholeSiteFreezeTestLinks432]
      rw [h600,hRaw,hOrbit]
    | inr other=>
      cases other with
      | inl a=>simp [h]
      | inr q=>
'''+kbody+'''        simp only [h]
        rw [hKraw]

'''
s=s[:end]+whole+s[end:]
repl('  guardExact:∀k,(traceA k).guard=(t k).guard\n','  guardExact:∀k,(traceA k).guard=(t k).guard\n  maskQueryExact:∀k,(traceA k).maskQuery=(t k).maskQuery\n')
repl('  guardExact:=actualExplicitMasterFinalGuardExactJan02 t X F Y\n','  guardExact:=actualExplicitMasterFinalGuardExactJan02 t X F Y\n  maskQueryExact:=actualExplicitMasterFinalMaskQueryExactJan02 t X F Y\n')
repl('  have h7:=H.guardExact k\n  cases traceA k','  have h7:=H.guardExact k\n  have h8:=H.maskQueryExact k\n  cases traceA k')
p.write_text(s)
