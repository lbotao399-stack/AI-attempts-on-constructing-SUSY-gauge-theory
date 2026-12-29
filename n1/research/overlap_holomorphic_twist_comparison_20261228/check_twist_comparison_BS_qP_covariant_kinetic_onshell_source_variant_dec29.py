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
 epfinite=S.expand(8*sum(factorial(p)*factorial(q)*v*(-S.log(2)-(common(p)+common(q))/2+Hab(p,q)) for (p,q),v in E.items()))
 indep=S.expand_log(S.expand(-rest-square/4+(-bc+ol)*(S.EulerGamma+S.log(2)-1)+of+H['JII']+H['JS']+outer_seq+epfinite),force=True)
 # retrieve genuine extra background-gauge-fixing angular rows
 g=clean(sub(sources['gauge'],name));g=g[:g.index('import sympy as S\nfrom sympy import Rational as Q\nfrom math import factorial\nz,t=')]
 g=g.replace("print('group',dict(group))","GFgroup=dict(group)")
 g=g.replace("print('totals gauge cubic local-current f/r,fprime',list(map(expand,tot)))","GFpunct=list(map(expand,tot))")
 g=g.replace("print('heat moments',a,b)","GFouter=(a,b)")
 V=run(g)
 assert V['GFpunct']==[0,0] and V['GFouter']==({}, {})
 GF=canon(V['GFgroup']);G=canon(H['groupII']);Sg=canon(H['groupSeq'])
 # same exact finite strip integral function from the peer-accepted heat source:
 theta=H['theta']
 gfstrip=H['missing']({k:v.subs(th,theta) for k,v in GF.items()})
 # reuse exact domain primitive from the immutable source with only W table changed
 dom=sources['gauge'][sources['gauge'].index('W=S.factor(sum(v*factorial(p+j)'):];dom=clean(dom)
 def domain(a,b,spin=False):
  w=dom
  if spin:w=w.replace('print(W)','W=S.factor(W.subs(th,1-th));print(W)')
  env=run(w,{'G':a,'GF':b,'S':S,'Q':Q,'factorial':factorial,'t':t,'th':th})
  return env['ans']
 gd=domain(G,GF);sd=domain(Sg,{},True)
 # genuine opposite chirality numerator angular rows
 spin=clean(sub(sources['spin'],name));spin=spin[:spin.index('import sympy as S\nfrom sympy import Rational as Q\nfrom math import factorial\nt,th=')]
 Benv=run(spin);Bd=canon(Benv['group'])
 btail=sources['spin'][sources['spin'].rindex('W=S.factor(sum(v*factorial(p+j+1)'):];btail=clean(btail)
 bval=run(btail,{'G':Bd,'S':S,'Q':Q,'factorial':factorial,'t':t,'th':th})['ans']
 val=S.simplify(S.expand_log(indep+gfstrip+gd+sd+bval,force=True))

 # Recompute the change from the separately smoothed mixed vertex to
 # the on-shell covariant kinetic vertex: spin heat cancels on exterior segment.
 pref=dom[:dom.index('a= termone')]
 grouper=dom[dom.index('# expand logs'):dom.index('ans=0')]
 gbody="""
a=interval(0,tc,[(1,1,-q),(-1,0,q)])
b=interval(0,1,[(1,1,-q),(-1,0,q)])
"""+grouper+"""
ans=S.Integer(0)
for f,L,R in [(a,0,Q(1,2)),(b,Q(1,2),1)]:
 z=groupLog(f);expr=sum(S.integrate(v*k,th) for k,v in z.items())
 ans+=S.limit(expr,th,R,dir='-')-S.limit(expr,th,L,dir='+')
ans=S.expand_log(-ans/2,force=True).expand()
"""
 extraG=run(pref+gbody,{'G':G,'GF':GF,'S':S,'Q':Q,'factorial':factorial,'t':t,'th':th})['ans']
 sbody="""
a=interval(ts,1,[(1,0,th),(-1,1,-1)])
b=(-(S.integrate(W,t).subs(t,tr)-S.integrate(W,t).subs(t,0))*S.log(q/th))+interval(tr,1,[(1,0,th),(-1,1,-1)])
"""+grouper+"""
ans=S.Integer(0)
for f,L,R in [(a,0,Q(1,2)),(b,Q(1,2),1)]:
 z=groupLog(f);ans+=sum(S.integrate(v*k,(th,L,R)) for k,v in z.items())
ans=S.expand_log(-ans/2,force=True).expand()
"""
 seqNew=run(pref+sbody,{'G':Sg,'GF':{},'S':S,'Q':Q,'factorial':factorial,'t':t,'th':th})['ans']
 endpointNew=S.expand(4*sum(factorial(p)*factorial(q)*v*(S.log(2)+common(q)-Hab(p,q)) for (p,q),v in E.items()))
 assert S.simplify(S.expand_log(extraG+endpointNew,force=True))==0
 valNew=S.simplify(S.expand_log(val+extraG+endpointNew+seqNew-sd-bval,force=True))
 print(name,'old',val,'extra gauge',extraG,'extra endpoint',endpointNew,'new seq domain',seqNew,'kinetic variant',valNew,flush=True)
 return val,extraG,endpointNew,seqNew,valNew

expected={'P':-Q(1,18),'PC':-Q(7,3),'M1':Q(2,3),'M2':-Q(8),'N1':Q(14,3),'N2':-Q(8,3)}
def main():
 import sys
 rows={}
 for n in sys.argv[1:] or list(expected):
  rows[n]=degreezero_collector(n)
  assert rows[n][-1]==expected[n]
 if len(rows)==6:
  co={'M1':-Q(1,12),'M2':Q(1,12),'N1':Q(1,4),'N2':-Q(1,4),'PC':Q(1,2),'P':-1}
  assert S.simplify(sum(co[k]*r[-1] for k,r in rows.items()))==0
  print('PASS covariant kinetic on-shell variant exact derivative consistency')
if __name__=='__main__':main()
