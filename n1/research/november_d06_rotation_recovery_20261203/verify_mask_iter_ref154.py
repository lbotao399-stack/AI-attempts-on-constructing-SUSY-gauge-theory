"""Exact generic finite projection algebra only, not SU(2) decay or a physical model."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from hashlib import sha1
from pathlib import Path
import sys
for name,expected in {
    'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
    'marked_angular_flux150.md':'8c78149b5bbf8e5ce6f5f93d73200871c4cb854d'
}.items():
    b=(Path(sys.argv[1])/name).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==expected
states=list(product((0,1),repeat=5))
weights={x:prodval for x in states for prodval in [2**sum(x[i]*x[(i+1)%5] for i in range(5))*3**(x[2]*x[3])+1+x[0]*x[4]]}
Z=sum(weights.values())
def mean(f):return sum((F(weights[x],Z)*f[x] for x in states),F())
def pr(f,I):
    cells=defaultdict(list)
    for x in states:cells[tuple(x[i] for i in I)].append(x)
    out={}
    for ys in cells.values():
        v=sum(weights[x]*f[x] for x in ys)/F(sum(weights[x] for x in ys))
        out.update(dict.fromkeys(ys,v))
    return out
def cov(f,g):return mean({x:f[x]*g[x] for x in states})-mean(f)*mean(g)
def l1(f,g):return mean({x:abs(f[x]-g[x]) for x in states})
def sup(f):return max(abs(t) for t in f.values())
masks=[{0,2},{1,4},{0,3},{2,4}]
schedules=[masks[:n] for n in (2,3,4)]+[list(reversed(masks[:3]))]
sources=[{x:F((k+1)*x[k]+x[(k+2)%5]*x[(k+4)%5]-2*x[(k+1)%5]) for x in states} for k in range(5)]
tests=nonzero=0
for seq in schedules:
 for f,g in product(sources,repeat=2):
    fp,fl,gp,gl=f,f,g,g
    ef=eg=innov=F()
    for j,mask in enumerate(seq):
        yp=tuple(i for i in range(5) if i not in mask)
        # Strictly coarser retained sigma field, not an unrelated model.
        yc=tuple(i for m,i in enumerate(yp) if m!=(j%len(yp)))
        Fm,Gm=pr(fl,yp),pr(gl,yp)
        Fq,Gq=pr(fl,yc),pr(gl,yc)
        assert pr(Fm,yc)==Fq and pr(Gm,yc)==Gq
        diff={x:fl[x]*gl[x] for x in states}
        cp=pr(diff,yp)
        innovation=mean({x:cp[x]-Fm[x]*Gm[x] for x in states})
        assert cov(fl,gl)==innovation+cov(Fm,Gm)
        innov+=abs(innovation)
        ef+=l1(Fm,Fq);eg+=l1(Gm,Gq)
        fp,fl,gp,gl=pr(fp,yp),Fq,pr(gp,yp),Gq
        assert l1(fp,fl)<=ef and l1(gp,gl)<=eg
        assert mean(fl)==mean(f)==mean(fp) and mean(gl)==mean(g)==mean(gp)
        assert abs(cov(f,g)-cov(fl,gl))<=innov+sup(g)*ef+sup(f)*eg
        assert abs(cov(f,g)-cov(fp,gp))<=innov+2*(sup(g)*ef+sup(f)*eg)
        tests+=1
    fr=f
    for mask in reversed(seq):fr=pr(fr,tuple(i for i in range(5) if i not in mask))
    nonzero+=int(fp!=fr)
assert nonzero>0
print('PASS 2 source blob pins;',tests,'exact two-reader conditional tower/L1 iteration checks;',nonzero,'noncommuting schedule-order witnesses. Generic finite algebra only.')
def run(f,seq):
    for mask in seq:f=pr(f,tuple(i for i in range(5) if i not in mask))
    return f
Gram=0
for seq in schedules:
    for f,g in product(sources,repeat=2):
        Kf=run(run(f,seq),reversed(seq)); Kg=run(run(g,seq),reversed(seq))
        Af=run(f,seq); Ag=run(g,seq)
        assert cov(f,Kg)==cov(Kf,g)==cov(Af,Ag)
        assert cov(f,Kf)==cov(Af,Af)>=0
        S=tuple(i for i in range(5) if i not in seq[0]); Plg=pr(g,S)
        assert cov(f,Plg)==cov(pr(f,S),Plg)
        Gram+=1
print(f'PASS {Gram} additional one-sided projection/palindromic positive Gram identities.')
