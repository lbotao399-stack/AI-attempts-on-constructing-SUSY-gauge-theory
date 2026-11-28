import json,sys,contextlib,io
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
sys.set_int_max_str_digits(100000)
p=Path('ifa34-b130-whole-heat/check.py'); G={'__file__':str(p)}
with contextlib.redirect_stdout(io.StringIO()):exec(p.read_text(),G)
g=G['g']; old=G['G']['p']; P=old['P']; p1=P['p']; co=g['co'];nb=g['nb']
W=[(f,set(V),m)for f,V,m in g['groups']['W'] if m]
assert W==[(('even',(4,3,4,3)),{p1},3)]
star=W[0][0][1]
np={tuple(sorted((x,star)))for x in nb(star)}
assert len(np)==8 and np.isdisjoint(old['allprim']|G['G']['prim'])
assert sum(p1 in e for e in old['allprim']|G['G']['prim'])==4
assert not any(co(*e)[1] for e in old['allprim']|G['G']['prim'] if p1 in e)
assert not any(set(e)<={p1}|G['free'] for e in old['allprim']|G['G']['prim']|np)
signphase=[co(star,x)for x in nb(star)if x!=p1]
assert co(star,p1)==(1,-1)
assert sorted(t for t in signphase if t[1])==[(-1,-1),(1,-1)]
assert sum(c for c,s in signphase if not s)==3
# The two frozen authentic marks cancel at every s, but the live p1 mark rotates.
A=P['A'][p1]; assert A==(Q(9,41),0,0,Q(40,41))
a=g['a'];d=g['d'];m=g['m'];sub=g['sub'];sc=g['scalar']; F=g['F']; sqrtup=G['sqrtup']
I=lambda t:(Q(t),Q(t))
H=10+6*A[0]; Hs=0; Hss=-6*A[0]
wZ=F(H); wK=sc(F(H,1),2*H)
wU=sc(F(H,1),Hss); wT=sc(a(F(H,1),sc(F(H,2),H)),2*Hss)
wJ=g['log']([wZ,wK,I(0),I(0),wU,wT])[2]
assert wJ[1]<0
# Add exact physical frozen-p1 W law as independent reference. p1 cap
# conditional tilt depends on physical three-jet in the W term, not just heat.
r=Q(1,850);v=r*r/(3*(1-10*r)); grad=r*r/(2*(1-5*r))+5*r*r/(3*(1-5*r)**2)
logL=G['ell']+grad
rho=2*logL/(1-2*logL)
tk=G['tau']+grad+5*v
da=grad;dl=grad+v; dak=grad+5*v; dlk=grad+7*v+10*r*v
B=sqrtup(G['sdB']**2+64)
# Effective original primitive |A|,|L| ≤13 (old 12 plus one net active W marked link).
M=13
rows=[]
for it in G['case']['results']:
 if it['prior_case'] not in [10,11] or it['xB_radius']!='1/1600':continue
 oldraw=[tuple(map(Q,z))for z in it['raw_exact']]
 K,S,MS,U,_=[d(x,oldraw[0])for x in oldraw[1:]]
 # Independent anchored W has S=M=0, but contributes U/Z and its thermal.
 UW=a(U,d(wU,wZ)); aw=max(map(abs,S)); sa=sqrtup(UW[1]+M);sl=sqrtup(M*M-UW[1]**2)
 sq=(M+aw)*sa;sh=sl+sq;sf=sl+2*sq+2*aw*sa
 D0=max(map(abs,sub(MS,m(S,K)))) # adding W with zero first source contributes zero D
 dD=(rho+rho*rho)*sa*B+rho*sa+(1+rho)*sa*tk
 basecost=rho*sf+(rho+rho*rho)*sh*B+(1+rho)*sh*tk+2*rho*sa*(D0+dD)
 # Correct all s,ss,ks,kss jets induced by the live marked cap.
 sR=(1+rho)*sa; BR=(1+rho)*B+tk
 change=dlk+4*da*(M+dak)+2*sR*dak+ (dl+4*da*(sR+da))*BR
 lift=basecost+change
 hi=Q(it['bound_exact'])+wJ[1]+lift
 rows.append(dict(prior_case=it['prior_case'],prior_radii=it['previous_radii']+[it['xB_radius']],anchored_W_J_upper=float(wJ[1]),variance_transport_cost=float(basecost),direct_marked_cap_cost=float(change),new_J_upper_exact=str(hi),new_J_upper_approx=float(hi),passes=hi<0))
assert rows[-1]['passes']
print(json.dumps(dict(physical_W_marked_factor=star,actual_original_marks_added=3,marks_now=15,remaining_W_unmarked_factor_count=len(g['groups']['W'])-1,live_marked_p1=p1,phase_cancellation='two static equal-phase opposite couplings cancel exactly; true p1 rotation included including all mixed jets',total_factors=995,total_native_primitives=4691,exterior_scope='all B130 factors, seven original frontier identities anchored; not unowned A34 or W',rho=float(rho),thermal_rho=float(tk),new_cap_source_correction=dict(S=float(da),U_log=float(dl),M=float(dak),T_log=float(dlk)),rows=rows,source_sha=sha256(p.read_bytes()).hexdigest()),indent=2))
