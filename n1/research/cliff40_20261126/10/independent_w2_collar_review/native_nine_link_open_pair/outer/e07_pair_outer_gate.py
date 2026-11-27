from fractions import Fraction as F
from pathlib import Path
def get(s,l):
 return next(x for x in s.splitlines() if x.startswith(l))
def scal(case):
 s=Path(f'e07_nine_shared_{case}.txt').read_text()
 zs=get(s,'new true W,J, pair moment and composition').split(']')[-1].split()
 C,R=map(F,zs[5:7]); return C-R,C+R
def nraw(fn):
 s=Path(fn).read_text()
 return tuple(map(F,get(s,'raw with uncut D').split()[4:6]))
def logp(i):
 s=Path(f'e07_seam_nonaxial_pair_{i}.txt').read_text()
 return F(get(s,'native physical q=I rank24 point Pf log').split()[-1])
def prod(a,b):
 return min(x*y for x in a for y in b),max(x*y for x in a for y in b)
assert 'same exact inactive Wilson plaquette histogram' in Path('e07_paired_inactive_geometry.txt').read_text()
a=prod(scal(1),nraw('e07_t1_global_gate.txt')); b=prod(scal(2),nraw('e07_t2_projected_gate.txt'))
assert a[0]>0 and b[1]<0
print('original anchor raw t1/t2 absolute-bare N',list(map(float,a)),list(map(float,b)))
lp_hi=logp(1)-logp(2)+F('2e-7'); lp_lo=logp(1)-logp(2)-F('2e-7')
assert F('1.65e-6')<lp_lo<lp_hi<F('2.052e-6')
r=F('1e-30')
delta=4*10**14*r
wlog=2*8*7722*4*r; c_hi=1/(1-lp_hi-wlog)
mx0=a[1]/(1-lp_hi)+b[1]
mx=c_hi*(a[1]+delta)+(b[1]+delta)
assert mx<0 and mx0<0
assert a[0]>delta and b[1]<-delta
assert F('.0022')>F('1.04e14')*r
dmax=F('.0023')+F('1.04e14')*r
co=mx/dmax
print('exact paired upper center/raw patch/normalized by CURRENT original t2 uncut marginal',float(mx0),float(mx),float(co),'strict negative')
print('ratio restores original fixed Pf AND nearby inactive Wilson positive change, delta exponent',float(wlog),'upper physical multiplier',float(c_hi))
if co < F('-1e-12'):
 print('matched uncut AP density relative signed bound is <-1e-12 on full paired literal open boxes; negative union mass magnitude >1e-623856 via literal mass')
else:
 print('matched signed union negative; no given decimal lower')
abc=(F('.94801'),F('.96969')) # encloses both independently recomputed broad exact carrier intervals
g1=prod(abc,nraw('e07_t1_global_gate.txt'))[1]; g2=prod(abc,nraw('e07_t2_projected_gate.txt'))[1]
mxb=c_hi*(g1+delta)+g2+delta
assert mxb<0
print('even with independent broad bare bridge: paired raw maximum',float(mxb),'normalized',float(mxb/dmax))
assert co<F('-1e-12')
assert 3880*92+124416+7776*3==504704
print('equivalent matched rooted-gauge boxes under coordinatewise residual Haar translations: negative AP signed mass magnitude >1e-504716')
