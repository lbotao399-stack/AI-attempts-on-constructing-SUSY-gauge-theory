import importlib.util, json, math, sys
from fractions import Fraction as F
from pathlib import Path
import numpy as np
P=Path(__file__).resolve().parent
A=json.loads((P/'envelope_contract.json').read_text())
def load_path(name,path):
    s=importlib.util.spec_from_file_location(name,path); m=importlib.util.module_from_spec(s)
    s.loader.exec_module(m); return m
def pf(a):
    if not a: return 1
    return sum((-1)**(j+1)*a[0][j]*pf([[a[k][l] for l in range(len(a)) if l not in (0,j)] for k in range(len(a)) if k not in (0,j)]) for j in range(1,len(a)))
def mat(x):
    return [[0,x,0,0],[-x,0,0,0],[0,0,0,2],[0,0,-2,0]]
def contract(a,i,j):
    return (-1)**(i+j+1)*pf([[a[k][l] for l in range(len(a)) if l not in (i,j)] for k in range(len(a)) if k not in (i,j)])
def accept_delta(lv,lu,sv,su,beta,k):
    if k=='wilson': return lv-lu
    if k=='haar': return lv-lu-beta*(sv-su)
    raise ValueError(k)
def new_on_old_record(row):
    # For verification only: W0>0 (singular path requires direct cofactors).
    c=row[4]; legacy=row[1]
    J=np.asarray(c['signed_weighted_links'])
    if J.shape!=(3,2,3,2) or legacy.shape!=(3,19) or not np.isfinite(J).all():
        raise ValueError('marked deck mismatch')
    # Formula for rho=W1/W0 uses EACH mass independently, not a global max.
    rho=float(np.maximum(np.max(abs(legacy),axis=1),np.max(abs(J),axis=(1,2,3))).sum())
    if not (rho>=1-1e-12): raise ValueError('invalid rho')
    return row[0]+math.log(rho), 1/rho,legacy/rho,J/rho
def check_exact():
    for x in (-3,F(-1,10**30),0,F(1,10**30),4):
        a=mat(x); p=pf(a); c=contract(a,0,1)
        assert c==2 and pf(mat(x+1))-p==c
        if x:
            assert p*(1/x if type(x)==F else F(1,x))==c
        W0=abs(p); W1=max(W0,abs(c))
        assert W1>0 and abs(F(c,W1))<=1
        if x==0: assert W0==0 and c and F(p,W1)==0
        if abs(x)==F(1,10**30): assert F(c,W0)==10**30
    # Same bias measure on two atomic fields; normalization cancels only with shared W.
    gauge=(F(3),F(7)); p=(F(1),F(-2)); c=(F(5),F(-8))
    w0=tuple(map(abs,p)); w1=tuple(max(abs(x),abs(y)) for x,y in zip(p,c))
    def expect(weight,values):
        z=sum(a*b for a,b in zip(gauge,weight))
        return sum(a*b*v for a,b,v in zip(gauge,weight,values))/z
    weighted=lambda f,w: tuple(x/y for x,y in zip(f,w))
    assert expect(w0,weighted(c,w0))/expect(w0,weighted(p,w0))==expect(w1,weighted(c,w1))/expect(w1,weighted(p,w1))==F(41,11)
    r=weighted(w0,w1); f=(F(3),F(17))
    assert expect(w1,tuple(x*y for x,y in zip(f,r)))/expect(w1,r)==expect(w0,f)
    # At this exact zero, old sampling misses nonzero G on a positive-measure atom.
    assert max(abs(pf(mat(0))),abs(contract(mat(0),0,1)))==2
def main():
    assert A['legacy']['kind']=='bounded_ward' and A['extended']['kind']=='bounded_ward_d4_cofactor_v2'
    check_exact()
    capture=P.parent
    sys.path.insert(0,str(capture/'patched'))
    import d4_capture as d, bounded_ward as bw
    from wilson_gauge import geometry,initial
    O=(0,2,5); M=tuple(F(j,5184) for j in (-2,-1,0)); G=geometry(4)
    a=dict(format=d.FORMAT,upstream=d.PIN,side=4,origins=list(O),masses=list(map(str,M)),cuts=[0,1],spin='AP time',
           runtime={f:d.sha((capture/'patched'/f).read_bytes()) for f in d.RUNTIME})
    rows=[]; output=[]
    for seed in (173,174):
        u=initial(4,np.random.default_rng(seed),True)
        r=bw.observation(u,G,M,O,d4_anchor=a)
        n,fac,old,j=new_on_old_record(r); hlog=r[0]
        np.testing.assert_allclose(j/fac,r[4]['signed_weighted_links'],rtol=2e-15,atol=2e-16)
        np.testing.assert_allclose(old/fac,r[1],rtol=2e-15,atol=2e-16)
        assert np.max(abs(j))<=1+1e-14 and 0<fac<=1+1e-14
        dif=(j[:,0]-j[:,1])/2; assert np.max(abs(dif))<=1+1e-14
        rows.append((hlog,n,r[2]))
        output.append(dict(seed=seed,field_sha256=r[4]['field_sha256'],W0_over_W1=fac,
             max_abs_J_over_W1=float(np.max(abs(j))),max_abs_D4_over_W1=float(np.max(abs(dif)))))
    assert output[0]['field_sha256']!=output[1]['field_sha256']
    u,v=rows; ds=v[2]-u[2]
    for kind,log_q_ratio in [('wilson',8*ds),('haar',0)]:
        ld=accept_delta(v[1],u[1],v[2],u[2],8,kind)
        assert math.isclose(ld,(-8*ds+v[1]-u[1])+log_q_ratio,abs_tol=1e-12)
    print(json.dumps(dict(scope='two finite native deterministic fields; exact cofactor algebra fixture separate; no chain',fields=output,
         native_log_delta=dict(wilson=v[1]-u[1],haar=v[1]-u[1]-8*ds),exact_tests='PASS',
         upstream=d.PIN),indent=2,sort_keys=True))
if __name__=='__main__':main()

