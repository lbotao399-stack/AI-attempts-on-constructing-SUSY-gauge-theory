"""Exact rational finite probability diagnostics for the literal-source gate theorem.
No numerical rare conditional divide or fractional-power approximation.
"""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as Q
from collections import defaultdict
from itertools import product
from random import Random

here=Path(__file__).resolve().parent
pins={
'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
'actual_scalar_source_entropy.md':('d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
'soft_center126.md':('r126_research','9c1f42ff94315a723d67aa61c525a71352a70ed0'),
'soft_center_review126.md':('r126_research','ef770ac75cd30436987ce7f7ab1c2b38d7b49751'),
'soft127.md':('r127_research','8befc7180a636b7208879086355386cc75bf18de')}
for f,(directory,pin) in pins.items():
    candidates=[here/f,here.parent/directory/f]
    assert any(p.is_file() and (lambda b:sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==pin)(p.read_bytes()) for p in candidates),f
assert 4*Q(109845,64000)-4==Q(45845,16000)
assert Q(3,4)*Q(45845,16000)==Q(27507,12800)>2
assert 3-Q(45845,16000)==Q(2155,16000)
# states include two quadratures, arbitrary signed amplitudes, odd source
# symmetry, different mass-dependent rare gates including exact zero fibers.
rng=Random(13087)
def zero(): return Q(0),Q(0)
def sc(s,z):return tuple(s*v for v in z)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def sq(a):return sum(v*v for v in a)
def absnormdiff(a,b):return abs(sq(a)-sq(b))
def groups(xs,w,ff,gates,obs):
    den=defaultdict(Q);good=defaultdict(Q);bad=defaultdict(Q)
    num=defaultdict(zero);ng=defaultdict(zero);nb=defaultdict(zero)
    for x in xs:
        t=obs(x);s=Q(w[x]);den[t]+=s;num[t]=add(num[t],sc(s,ff[x]))
        d,n=(good,ng) if gates[x] else (bad,nb)
        d[t]+=s;n[t]=add(n[t],sc(s,ff[x]))
    f={t:sc(1/den[t],num[t]) for t in den}
    fp={t:sc(1/good[t],ng[t]) if good[t] else zero() for t in den}
    fm={t:sc(1/bad[t],nb[t]) if bad[t] else zero() for t in den}
    g={t:good[t]/den[t] for t in den}
    return den,good,bad,f,fp,fm,g
def test(xs,w,ff,gates,obs,p_upper=None):
    Z=sum(w.values());G=sum(w[x] for x in xs if gates[x]);p=Q(Z-G,Z)
    assert 0<=p<=Q(1,2)
    den,good,bad,f,fp,fm,g=groups(xs,w,ff,gates,obs)
    avg=lambda fn:sum(Q(w[x],Z)*fn(x) for x in xs)
    avgG=lambda fn:sum(Q(w[x],G)*fn(x) for x in xs if gates[x])
    e=avg(lambda x:sq(f[obs(x)]));ep=avgG(lambda x:sq(fp[obs(x)]))
    v=d=pred=gpv=gmv=0;zeros=0
    for t,dt in den.items():
        gg=g[t];pt=Q(dt,Z);a=fp[t];b=fm[t]
        assert f[t]==add(sc(gg,a),sc(1-gg,b))
        vc=(1-gg)*sq(b);delta=gg*(1-gg)*sq(sub(a,b))
        pv=gg*sq(sub(f[t],a))
        assert gg*sq(a)+(1-gg)*sq(b)-sq(f[t])==delta
        assert pv==gg*(1-gg)**2*sq(sub(a,b))<=delta
        v+=pt*vc;d+=pt*delta;pred+=pt*pv
        gpv+=pt*gg*(1-gg)*sq(a);gmv+=pt*vc
        zeros+=int(gg in (0,1))
    assert e==(1-p)*ep+v-d
    badscore=avg(lambda x:sq(f[obs(x)])*(not gates[x]))
    checkcount=0
    # For q even, raise a positive inequality to q/2 to eliminate all
    # fractional powers: (C M_q^2 p^(1−2/q))^(q/2)
    # = C^(q/2) E |F|^q p^(q/2−1).
    for q in (4,8,16,32):
        k=q//2
        M=avg(lambda x:sq(ff[x])**k)
        bound=M*p**(k-1)
        def check(val,C):
            assert val>=0 and val**k<=C**k*bound
        check(v,1);check(gpv,1);check(d,4);check(pred,4)
        check(abs(e-(1-p)*ep),5);check(abs(e-ep),7);check(badscore,1)
        assert sum(Q(dt,Z)*g[t]*sq(fp[t])**k for t,dt in den.items())<=M
        checkcount+=8
    # Direct score-tilted TV check without square roots.
    if e and ep:
        ug={x:Q(w[x],Z)*sq(f[obs(x)]) for x in xs}
        gg={x:Q(w[x],Z)*sq(fp[obs(x)])*(gates[x]) for x in xs}
        cauchy=sum(abs(ug[x]-gg[x]) for x in xs if gates[x])
        # |x²−y²|<=|x−y|(|x|+|y|), then global weighted Cauchy.
        assert cauchy*cauchy<=2*pred*(sum(ug[x] for x in xs if gates[x])+sum(gg.values()))
        t0=sum(abs(ug[x]-gg[x]) for x in xs)
        assert t0==cauchy+badscore
        massgg=(1-p)*ep
        tv=sum(abs(ug[x]/e-gg[x]/massgg) for x in xs)
        assert tv<=(t0+abs(e-massgg))/e
        assert tv<=2*t0/e
    return e,ep,checkcount,zeros,(pred,v,d,p,badscore)

# Deterministic binary sign symmetry for both quadratures. The gate does not
# see sign. All weight and amplitude operations are exact rationals.
xs=list(product((-1,1),range(3),range(3),range(3)))
observations=[lambda x:x[:3],lambda x:x[:2],lambda x:x[:1],
              lambda x:(x[0],x[2]),lambda x:(x[1],x[3]),lambda x:()]
checks=zeros=fixtures=chains=joint_cases=0
mass_records=[]
for t in range(30):
    w={};ff={};gate={}
    for s,a,b,c in xs:
        # Highly rare bad states, exact zero conditioning fibers, and p=0
        # fixtures. Large signed source values on bad states exercise tails.
        g=(t%6==0 or (t%6==1 and (a!=0)) or (t%6==2 and c!=0)
             or (t%6==3 and a+b+c!=0) or (t%6==4 and a!=0 and b!=0)
             or (t%6==5 and (a+b+c)%3!=0))
        weight=(1+((3*t+7*a+11*b+13*c)%53))*(10**(3+t%7) if g else 1)
        amp=(1+((t+2*a+3*b+c)%17))*(1 if g else 10**(t%4))
        w[s,a,b,c]=weight
        ff[s,a,b,c]=(Q(s*amp*(a+1),2+b),Q(s*(amp+c)*(b+1),1+a))
        gate[s,a,b,c]=g
    assert any(gate.values())
    assert all(sum(w[x]*ff[x][i] for x in xs)==0 and sum(w[x]*ff[x][i] for x in xs if gate[x])==0 for i in (0,1))
    result=[]
    for ob in observations:
        res=test(xs,w,ff,gate,ob)
        checks+=res[2];zeros+=res[3];result.append(res)
    e=[x[0] for x in result[:3]];ep=[x[1] for x in result[:3]]
    assert all(e[i]>=e[i+1]>0 and ep[i]>=ep[i+1]>0 for i in range(2))
    assert (e[0]/e[1])*(e[1]/e[2])==e[0]/e[2]
    assert (ep[0]/ep[1])*(ep[1]/ep[2])==ep[0]/ep[2]
    for i in range(2):
        E=max(abs(e[i]-ep[i]),abs(e[i+1]-ep[i+1]))
        v=min(e[i],ep[i])
        assert abs((e[i]-e[i+1])/e[i]-(ep[i]-ep[i+1])/ep[i])<=2*E/v
    chains+=1;fixtures+=len(observations)
    mass_records.append((w,ff,gate,result))
# Joint mass experiments keep the prescribed prior (not μ(.|G) of mixture).
for k in range(0,len(mass_records),3):
    fam=mass_records[k:k+3]
    pi=[Q(1,7),Q(2,7),Q(4,7)]
    for j in range(4):
        e=sum(p*rec[3][j][0] for p,rec in zip(pi,fam))
        ep=sum(p*rec[3][j][1] for p,rec in zip(pi,fam))
        E=sum(p*abs(rec[3][j][0]-rec[3][j][1]) for p,rec in zip(pi,fam))
        assert abs(e-ep)<=E
        if e and ep:
            # Direct joint score-tilt comparison and prior-normalizer check.
            u={};g={}
            for m,(prior,rec) in enumerate(zip(pi,fam)):
                w,ff,gate,_=rec;Z=sum(w.values());ZG=sum(w[x] for x in xs if gate[x])
                den,good,bad,f,fp,fm,gg=groups(xs,w,ff,gate,observations[j])
                assert sum(prior*Q(w[x],ZG) for x in xs if gate[x])==prior
                for x in xs:
                    u[m,x]=prior*Q(w[x],Z)*sq(f[observations[j](x)])
                    g[m,x]=prior*Q(w[x],ZG)*sq(fp[observations[j](x)])*int(gate[x])
            assert sum(u.values())==e and sum(g.values())==ep
            D=sum(abs(u[x]-g[x]) for x in u)
            TV=sum(abs(u[x]/e-g[x]/ep) for x in u)
            assert TV<=2*D/e
        joint_cases+=1
print(f'PASS {len(pins)} immutable actual pins; {fixtures} complex conditional gate/score fixtures including {zeros} exact zero/one gate fibers, {checks} powered rational q-moment/variance inequalities (q=4,8,16,32), {chains} positive nested chain endpoint/relative-loss checks, {joint_cases} joint observed-mass prior/score-tilt checks, exact rare exponent and robust-rate threshold.')
