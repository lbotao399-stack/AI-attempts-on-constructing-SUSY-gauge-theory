from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
p=Path(__file__).resolve().parent
d=run_path(str(p/"verify_c15_n6_exact_terminal_plaquette_total.py"))
# Executes actual four-edge independent arithmetic and fail-closed basis tests, not chains.
run_path(str(p/"verify_c15_n6_cache_manifest.py"))
m0,m1,v0,v1=(d[x] for x in ("m0","m1","v0","v1"))
gref=(4*m0**3*v0,4*m1**3*v1)
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def checked(a,e):
    assert a[0]<=a[1] and e>0
    if -e<=a[0] and a[1]<=e:return "PASS"
    if a[1]<-e or a[0]>e:return "FAIL"
    return "INCONCLUSIVE"
eps=F(1,100000); g=F(12295,1000000)
assert checked(sub(gref,(g,g)),eps)=="PASS"
g_stale=tuple(F(3,4)*x for x in gref)
assert gref[0]>0 and g_stale[0]>0
assert checked(sub(gref,g_stale),eps)=="FAIL"
assert checked(sub(gref,(g-10*eps,g+10*eps)),eps)=="INCONCLUSIVE"
assert gref[0]/4>F(307,100000)
print("TAGGED_PILOT=PASS STALE_CONTROLS=REJECTED E05_ORIGINAL_18=BLOCKED_MISSING_AGGREGATE")
