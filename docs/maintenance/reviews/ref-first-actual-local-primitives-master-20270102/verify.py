from pathlib import Path
import re
here=Path(__file__).parent
master=(here/'ActualFirstCanonicalLocalPrimitiveMaster432.lean').read_text()
leaf=(here/'ActualFirstLocalNumericalLeaves432.lean').read_text()
# Exact original 75 fields (snapshot from 140c native original split candidate).
expected="""Aff δf W δc Lcap Bfine Bnoise Cpath T Cf Cn Ca V E Bdef Kinc med fine noise
hcd hκ hcdc hbf ht hs hTc hfit hL hBf hBn hC hδc hbc hδf hW hc hell hMf hMn
hpreQuad hpreLinear hpreOmit hpreNoise hrow hcol hface hd hOwner hClosure
hT htT hWT hCover hMed hFineFlag hNoiseFlag hCountW hCountF hCountB hCountC
hAff hV hCarry hSmall hDef hNoLarge hCf hCn hCa hFine hNoise hLargeFine
hLargeNoise hNumericalAffected hDelayedUnaffected""".split()
actual=re.findall(r'^    (\w+):=',master.split('let p0:BeforeActualBoxPrimitives',1)[1],re.M)
assert len(expected)==75 and actual==expected,(len(actual),set(expected)-set(actual),set(actual)-set(expected))
for f,v in {'hOwner':'closure.1','hClosure':'closure.2','hCover':'flags.1','hNumericalAffected':'hAffected','hDelayedUnaffected':'hdelay','hNoLarge':'hNoLarge','hCarry':'hcarry'}.items():
 assert f+':='+v in master
for f in ['hOwner','hClosure','hCover','hNumericalAffected','hDelayedUnaffected','hNoLarge','hCarry']:
 assert not re.search(r'^  '+f+r' :',leaf,re.M)
for theorem in ['firstCanonicalActualSelectorClosure432','firstCanonicalFlagWitnessFromIndependentBox432','firstCanonicalActualCarry432','firstCanonicalActualUnaffectedNoLarge432','firstCanonicalAffectedNumericalFromActualRows432','firstCanonicalActualUnaffectedDelay432']:
 assert theorem in master
assert 'box0:=p0' not in master
assert master.index('have hAffected')<master.index('let p0:BeforeActualBoxPrimitives')
assert master.index('let p0:BeforeActualBoxPrimitives')<master.index('IndependentActualBoxFields.asPrevious')
print('PASS: 75 original field assignments, 7 aggregate fields derived, independent Box then complete record')
