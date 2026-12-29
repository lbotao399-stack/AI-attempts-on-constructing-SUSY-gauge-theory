# Run beside the earlier five immutable comparator checkers, or supply SOURCE_TEXTS
# as a dictionary of their exact bytes decoded to UTF-8 for portable replay.
import re, hashlib, contextlib, io
from pathlib import Path
import sympy as S
from sympy import Rational as Q
from math import factorial
SPEC={
'square':('check_twist_comparison_BS_qP_ordinary_square_mixed_loop_dec29.py','c60d6a82e8a4e566ee5816afcd20a5768320308a772d1decef35b509c9030ddc'),
'factor':('check_twist_comparison_BS_qP_ordinary_factorized_local_P_mixed_response_dec29.py','35d32b6f3d46de2daa54bd1544dc4286bbe5da139af795cdf172596fd5b7e8bb'),
'heat':('check_twist_comparison_BS_qP_ordinary_independent_scalar_heat_primitives_dec29.py','3e11c59d07eff54f5749f39386d16dfca34a8919d60acb4715dd556e43fafdcf'),
'gauge':('check_twist_comparison_BS_qP_ordinary_covariant_gauge_heat_domain_dec29.py','36114a81388849a0e1f1ceace4281945ff8b1a2edced2e4c29d550f0cf6ea1c6'),
'spin':('check_twist_comparison_BS_qP_ordinary_covariant_hard_spin_heat_domain_dec29.py','a9e00b48e57271f80d562dbf734df651a73b412c62e64fbd2fd81c12fd52fdff')}
sources=globals().get('SOURCE_TEXTS',{})
for key,(name,sha) in SPEC.items():
 if key not in sources:sources[key]=(Path(__file__).parent/name).read_text(encoding='utf-8')
 assert hashlib.sha256(sources[key].encode()).hexdigest()==sha,(key,'source mismatch')
BASE=r'PT=\[\(-Q\(1,12\),xx,xx,\(M,M\)\)[\s\S]*?\(-Q\(1,6\),yy,uu,\(M,\)\)\]'
target='targets=[(3,()),(3,(M,)),(2,(N,N))]'
cases={
 'M1':('PT=[(Q(1),xx,xx,(M,)),(-Q(1),xx,yy,(N,))]','targets=[(3,()),(3,()),(2,(N,N))]'),
 'M2':('PT=[(Q(1),xx,yy,(M,)),(-Q(1),yy,yy,(N,))]','targets=[(3,()),(3,(M,)),(2,(N,))]'),
 'N1':('PT=[(Q(1),xx,zz,()),(-Q(1),yy,uu,())]','targets=[(3,()),(3,()),(2,(N,N))]'),
 'N2':('PT=[(Q(1),xx,vv,()),(-Q(1),yy,zz,())]','targets=[(3,()),(3,(M,)),(2,(N,))]'),
 'PC':('PT=[(Q(1),uu,vv,()),(-Q(1),zz,zz,())]',target),
 'P':(None,target)}
def sub(s,name):
 pt,tg=cases[name]
 if pt:s=re.sub(BASE,pt,s)
 return s.replace(target,tg)
def clean(s):
 s=re.sub(r';assert[^\n]*','',s)
 return '\n'.join(z for z in s.split('\n') if not z.lstrip().startswith('assert'))
def run(s,env=None):
 env={} if env is None else env
 with contextlib.redirect_stdout(io.StringIO()):exec(s,env)
 return env
def common(k):return sum(Q(1,i) for i in range(1,k+1))
def Hab(a,b):return sum(Q(factorial(i+j-1),factorial(i)*factorial(j)*2**(i+j)) for i in range(a+1) for j in range(b+1) if i+j)
th,t=S.symbols('th t',positive=True)
def canon(d):
 return {k:S.expand(v.subs({x:th for x in v.free_symbols})) if hasattr(v,'free_symbols') else S.sympify(v) for k,v in d.items() if v!=0}
def degreezero_collector(name):
 # Original factorized checker retains exact allocation-wise assertions.
 run(sub(sources['factor'],name))
 h=clean(sub(sources['heat'],name))
 h=h.replace('cc+(Q(1,24) if k==2 and h in [0,2] else -Q(1,12) if k==2 else 0)','cc+(Q(1,24) if k==2 and h in [0,2] else -Q(1,12) if k==2 else 0)+(Q(1,2) if k==1 else Q(5,8) if k==2 and h in [0,2] else Q(5,4) if k==2 else 0)')
 h=h[:h.index('# common-heat primitive coefficient finite total')]
 h=h.replace("print('heat moments',a,b)","outerA=a.copy();outerB=b.copy()")
 h=h.replace("print('heat radial differences A',da,'Bconst',db,'Blog',dlog,'finite total',expand(da+dlog))","outerFinite=expand(da+dlog);outerLog=db")
 h=h.replace("print('totals gauge cubic local-current f/r,fprime',list(map(expand,tot)))","typeRow=list(map(expand,tot))")
 h=h.replace("print('total stripped',expand(total))","nonlinRow=expand(total)")
 h=h.replace("print('outer', {k:expand(v) for k,v in a.items() if expand(v)!=0})","seqOuter={k:expand(v) for k,v in a.items() if expand(v)!=0}")
 h=h.replace("print('tot', {k:expand(v) for k,v in tot.items() if expand(v)!=0})","seq2={k:expand(v) for k,v in tot.items() if expand(v)!=0}")
 h=h.replace("print('heat endpoint', {k:expand(v) for k,v in tot.items() if expand(v)!=0})","endpoint={k:expand(v) for k,v in tot.items() if expand(v)!=0}")
 H=run(h)
 assert not H['seq2']
 # square with the same finite IR polynomial, not the old individual no-log assumption
 sq=clean(sub(sources['square'],name)).replace("log=symbols('logR')","log,cc=symbols('logR C_IR')")
 mixed=h[h.index('@lru_cache(None)\ndef mixedA'):h.index('@lru_cache(None)\ndef invR')]
 sq=sq.replace('sig=[',mixed+'\nsig=[').replace('fac*mixpoly(k,pdir,','fac*mixedA(k,pdir,')
 U=run(sq);square=S.expand(U['total'])
 assert not square.has(H['cc'],H['log'])
 E=H['endpoint'];alpha,beta=H['typeRow'];both=S.expand(beta+H['nonlinRow'])
 c,log=H['cc'],H['log'];bc=both.coeff(c);bl=both.coeff(log);rest=S.expand(both.subs({c:0,log:0}))
 assert bc==bl==alpha/2
 A=S.expand(sum(factorial(p)*factorial(q)*v for (p,q),v in E.items()))
 ol=H['outerLog'];of=H['outerFinite'].subs(H['gammaE'],S.EulerGamma)
 assert S.expand(-alpha+2*ol-8*A)==0
 assert S.expand(-2*(-bc+ol)+8*A)==0
 outer_seq=S.expand(sum(-Q(1,2)*factorial(p)*v*(common(p)-S.EulerGamma) for p,v in H['seqOuter'].items()))
 assert sum(factorial(p)*v for p,v in H['seqOuter'].items())==0
 epfinite=S.expand(8*sum(factorial(p)*factorial(q)*v*((S.EulerGamma-S.log(2)-common(p)-common(q)+Hab(p,q))/2) for (p,q),v in E.items()))
 indep=S.expand_log(S.expand(-rest-square/4+(-bc+ol)*(-1)+of+H['JII']+H['JS']+outer_seq+epfinite),force=True)

 print(name,'vertex IR independent',indep,flush=True)
 return indep
expected={'P':Q(20,81)+2*S.log(Q(3,2))/9,'PC':-Q(31,27)+8*S.log(Q(3,2))/3,'M1':-Q(62,27)-8*S.log(Q(3,2))/3,'M2':Q(8,9)+12*S.log(Q(3,2)),'N1':Q(62,27)-16*S.log(Q(3,2))/3,'N2':-Q(8,27)+4*S.log(Q(3,2))}
if __name__=='__main__':
 import sys
 for n in sys.argv[1:] or list(expected):
  a=degreezero_collector(n);d=S.simplify(S.expand_log(a-expected[n],force=True));print('IR shift',n,d,flush=True);assert d==0
