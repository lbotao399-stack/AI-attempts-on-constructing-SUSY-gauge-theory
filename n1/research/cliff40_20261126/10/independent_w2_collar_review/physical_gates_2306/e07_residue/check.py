from pathlib import Path
from contextlib import redirect_stdout
from fractions import Fraction as F
import sys,runpy,io,hashlib,json,numpy as np
sys.dont_write_bytecode=True
cert=Path(sys.argv[2]); n2=Path(sys.argv[3]); native=Path(sys.argv[1])
assert hashlib.sha256(cert.read_bytes()).hexdigest()=='90083e5aa330d246c1563d54b11db363adb518b961195ce92b39e32e63c76639'
save=sys.argv;sys.argv=[str(cert),str(native),str(n2)]
with redirect_stdout(io.StringIO()):r=runpy.run_path(str(cert))
sys.argv=save
z=r['z'];dec=r['dec']
def ln(x):
    # Directed dyadic rounding before atanh avoids unwieldy exact denominator powers.
    e=x.numerator.bit_length()-x.denominator.bit_length()
    y=x/F(2)**e
    if y<1:e-=1;y*=2
    if y>=2:e+=1;y/=2
    a=y*(1<<120);k=a.numerator//a.denominator
    lo,hi=F(k,1<<120),F(k+1,1<<120)
    assert 1<=lo<=y<=hi<=2
    p=r['ln_unit'](lo)[0];q=r['ln_unit'](hi)[1]
    l,h=r['ln_unit'](F(2))
    return p+min(e*l,e*h),q+max(e*l,e*h)

def m(a,b):
    x,y=a;w,v=b
    return x@w-y@v,x@v+y@w
def ri(A,s):
    x=np.rint(A.real*s);y=np.rint(A.imag*s)
    assert np.max(abs(A-(x+1j*y)/s))<2e-15
    return x.astype(np.int64),y.astype(np.int64)
def exactS(D,e,o):
    B=ri(D,50)
    ee=tuple(x[np.ix_(e,e)] for x in B)
    eo=tuple(x[np.ix_(e,o)] for x in B)
    oe=tuple(x[np.ix_(o,e)] for x in B)
    No=list(x[np.ix_(o,o)].copy() for x in B);No[0]-=200*np.eye(len(o),dtype=np.int64)
    assert not any(np.any(x) for x in m(No,No))
    a=m(eo,oe);b=m(m(eo,No),oe)
    return (tuple(40000*x-200*y+q for x,y,q in zip(ee,a,b)),2_000_000)
def blocklu(A):
    n=len(A); B=A.copy(); L=np.eye(n,dtype=complex);U=np.zeros_like(B)
    for i in range(0,n,12):
        j=i+12;U[i:j,i:]=B[i:j,i:]
        if j==n:continue
        lo=np.linalg.solve(B[i:j,i:j].T,B[j:,i:j].T).T
        L[j:,i:j]=lo
        B[j:,j:]-=lo@B[i:j,j:]
    return L,U
def dy(A):
    x=A.real;y=A.imag
    vals=[float(z).as_integer_ratio() for B in (x,y) for z in B.flat]
    s=max(d for _,d in vals)
    nr=np.array([p*(s//d) for p,d in vals],dtype=object).reshape((2,)+A.shape)
    return (nr[0],nr[1]),s
def rows(A):
    return max(int(z) for z in np.sum(abs(A[0])+abs(A[1]),axis=1))
def ab(A):
    p,s=dy(A);return F(rows(p),s)
def residual_num(T,td,L,U):
    # Sparse across coordinate blocks, including possible fill outside the original operator.
    n=len(L); Rmax=F(0);nslots=0
    l=[{} for i in range(n//12)];u=[{} for i in range(n//12)]
    for i in range(n//12):
        for j in range(n//12):
            a,b=L[12*i:12*i+12,12*j:12*j+12],U[12*i:12*i+12,12*j:12*j+12]
            if np.any(a):l[i][j]=dy(a)
            if np.any(b):u[i][j]=dy(b)
    for i in range(n//12):
        r=[F(0)]*12
        for j in range(n//12):
            ix=(slice(12*i,12*i+12),slice(12*j,12*j+12))
            A=tuple(np.asarray(x[ix],dtype=object) for x in T)
            terms=[]
            for k,(La,ld) in l[i].items():
                if j not in u[k]:continue
                Ua,ud=u[k][j]; terms.append((m(La,Ua),ld*ud))
            if not terms and not any(np.any(x) for x in A):continue
            nslots+=1
            d=max([d for _,d in terms] or [1])
            v=[x*d for x in A]
            for q,s in terms:
                for k in range(2):v[k]-=q[k]*(d//s)*td
            r=[x+F(int(y),td*d) for x,y in zip(r,np.sum(abs(v[0])+abs(v[1]),axis=1))]
        Rmax=max(Rmax,max(r))
    return Rmax,nslots
def pivot_inverse(P):
    Y=np.linalg.inv(P)
    assert np.isfinite(Y).all()
    a,s=dy(Y);b,t=dy(P)
    c,d=m(a,b); e=rows((np.eye(len(P),dtype=object)*s*t-c,-d))
    eta=F(e,s*t)
    if eta>=1:raise ArithmeticError('PIVOT_INVERSE')
    return F(rows(a),s)/(1-eta)
def det(A):
    (R,I),s=dy(A);B=[[(int(x),int(y)) for x,y in zip(a,b)] for a,b in zip(R,I)]
    sg=1;prev=(1,0);n=len(A)
    def mm(x,y):return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
    for k in range(n-1):
        j=next(i for i in range(k,n) if B[i][k]!=(0,0))
        if j!=k:B[k],B[j]=B[j],B[k];sg=-sg
        q=B[k][k];d=prev[0]**2+prev[1]**2
        for i in range(k+1,n):
            for j in range(k+1,n):
                x=mm(B[i][j],q);y=mm(B[i][k],B[k][j])
                e=mm((x[0]-y[0],x[1]-y[1]),(prev[0],-prev[1]))
                assert e[0]%d==e[1]%d==0
                B[i][j]=(e[0]//d,e[1]//d)
            B[i][k]=(0,0)
        prev=q
    return tuple(F(sg*x,s**n) for x in B[-1][-1])
def certify(T,td,L,U,no,goal=F(1,10**9)):
    n=len(L); nb=n//12
    if not np.isfinite(L).all() or not np.isfinite(U).all():raise ArithmeticError('NONFINITE')
    s=lambda i:slice(12*i,12*i+12)
    for i in range(nb):
        if not np.array_equal(L[s(i),s(i)],np.eye(12)):raise ArithmeticError('LOWER_DIAGONAL')
        if any(np.any(L[s(i),s(j)]) for j in range(i+1,nb)) or any(np.any(U[s(i),s(j)]) for j in range(i)):
            raise ArithmeticError('TRIANGLE')
    R,slots=residual_num(T,td,L,U)
    c=[F(0)]*nb;d=[F(0)]*nb
    for i in range(nb):
        c[i]=1+sum(ab(L[s(i),s(j)])*c[j] for j in range(i))
    for i in reversed(range(nb)):
        d[i]=pivot_inverse(U[s(i),s(i)])*(1+sum(ab(U[s(i),s(j)])*d[j] for j in range(i+1,nb)))
    rho=R*max(c)*max(d)
    if rho>=1:raise ArithmeticError('RHO_GE_ONE')
    if n*rho>=F(1,2):raise ArithmeticError('PHASE_RADIUS')
    E=n*rho/(1-n*rho)
    real=F(1);imag=F(0)
    for i in range(nb):
        x,y=det(U[s(i),s(i)])
        real,imag=real*x-imag*y,real*y+imag*x
    if real<=0 or abs(imag)> E*(abs(real)+abs(imag)):raise ArithmeticError('PHASE_INCONSISTENT')
    d0,d1=ln(real*real+imag*imag)
    b0,b1=ln(F(4))
    lo=d0/4+no*b0/2-F(n,2)*rho/(1-rho)
    hi=d1/4+no*b1/2+F(n,2)*rho
    if hi-lo>goal:raise ArithmeticError('WIDTH_EXCEEDED')
    return lo,hi,dict(residual_linf_upper=float(R),rho_upper=float(rho),triangular_inv_norm_upper=[float(max(c)),float(max(d))],
        phase_disk_radius_upper=float(E),width=float(hi-lo),residual_block_pairs_checked=slots)
out=[]
with np.errstate(over='ignore',invalid='ignore',divide='ignore'):
    for j,ap in enumerate((True,False)):
        D,A=z['make'](z['geo'](1),ap);e,o=z['ep'],z['op']
        T,td=exactS(D,e,o)
        M=(T[0]+1j*T[1])/td
        L,U=blocklu(M)
        lo,hi,ev=certify(T,td,L,U,len(o))
        gold=list(map(F,r['out'][j]['log_abs_native_Pf']))
        assert lo<=gold[0]<=gold[1]<=hi
        # Keep the exact same physical matrix while perturbing stored approximants.
        fails={}
        for v,expected in [(1e-5,'WIDTH_EXCEEDED'),(1.,'RHO_GE_ONE')]:
            Ub=U.copy();Ub[0,0]+=v
            try:certify(T,td,L,Ub,len(o))
            except ArithmeticError as q:
                fails[str(v)]=str(q); assert str(q)==expected
            else:raise AssertionError('corrupted factors accepted')
        out.append(dict(AP=ap,log_pf_enclosure=[dec(lo,0,20),dec(hi,1,20)],contains_exact_CRT=True,**ev,perturbation_rejections=fails))
print(json.dumps(dict(status='PASS',N2=out,N6_factor_run=False,N6_storage_plan_upper_value_bytes=602085888,
    orientation_independent_W=True,negative_mass_orientation_certified=False,thermal_trace_uncertainty_certified=False),indent=2))
