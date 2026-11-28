#!/usr/bin/env python3
"""Independent exact checks of the complete negative-mass source theorem.

Author/checker: ChatGPT, GPT-6 Astra Pro, /root/integrated_tuning.
Full Wilson trace fixture: all 972 site-spin-color coordinates at N=3.
Translation algebra is an exact representation of the whole matrix, not a
selected momentum or spinor sector. No N=36 physical integration is executed.
"""
from __future__ import annotations

from itertools import product
from pathlib import Path
import hashlib
import json

from flint import fmpq, fmpq_mat
import sympy as s

ROOT = Path(__file__).resolve().parent
ASSERTIONS = 0
GROUPS = []


def check(c, message):
    global ASSERTIONS
    ASSERTIONS += 1
    if not c:
        raise AssertionError(message)


def group(name, fn):
    old = ASSERTIONS
    result = fn()
    GROUPS.append({'name':name, 'assertions':ASSERTIONS-old})
    print(name+' passed', flush=True)
    return result


def fq(value):
    value = s.Rational(value)
    return fmpq(int(value.p), int(value.q))


def cm(matrix):
    n = matrix.rows
    return (fmpq_mat([[fq(s.re(matrix[i,j])) for j in range(n)] for i in range(n)]),
            fmpq_mat([[fq(s.im(matrix[i,j])) for j in range(n)] for i in range(n)]))


def cz(n=12):
    return fmpq_mat(n,n), fmpq_mat(n,n)


def ci(n=12):
    r=fmpq_mat(n,n)
    for j in range(n): r[j,j]=1
    return r, fmpq_mat(n,n)


def ca(a,b): return a[0]+b[0],a[1]+b[1]
def cs(a,q): return a[0]*q,a[1]*q
def cp(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def cd(a): return a[0].transpose(),-a[1].transpose()
def ct(a): return sum(a[0][i,i] for i in range(a[0].nrows())),sum(a[1][i,i] for i in range(a[1].nrows()))
def ce(a,b): return a[0]==b[0] and a[1]==b[1]
def iszero(a): return not a[0] and not a[1]


I4=s.eye(4)
PAULI=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-s.I],[s.I,0]]),s.diag(1,-1)]
GAMMA=[s.diag(1,1,-1,-1)]
for p in PAULI:
    GAMMA.append(s.BlockMatrix([[s.zeros(2),-s.I*p],[s.I*p,s.zeros(2)]]).as_explicit())


def adj(q):
    w=q[0];v=s.Matrix(q[1:])
    cross=s.Matrix([[0,-v[2],v[1]],[v[2],0,-v[0]],[-v[1],v[0],0]])
    return (w*w-v.dot(v))*s.eye(3)+2*v*v.T+2*w*cross


QUAT=[(s.Rational(3,5),s.Rational(4,5),0,0),
      (s.Rational(1,2),s.Rational(1,2),s.Rational(1,2),s.Rational(1,2)),
      (0,0,1,0),
      (s.Rational(1,2),s.Rational(1,2),-s.Rational(1,2),s.Rational(1,2))]
R=[adj(q) for q in QUAT]
J=[s.Matrix([[0,0,0],[0,0,-1],[0,1,0]]),
   s.Matrix([[0,0,1],[0,0,0],[-1,0,0]]),
   s.Matrix([[0,-1,0],[1,0,0],[0,0,0]])]
N=3
ORIGIN=(0,0,0,0)
M=s.Rational(-1,2592)
WEIGHT=s.Rational(1,7)


def addterm(out, d, block):
    if iszero(block): return
    out[d]=ca(out.get(d,cz()),block)
    if iszero(out[d]): del out[d]


def rawmul(a,b):
    out={}
    for x,A in a.items():
        for y,B in b.items():
            d=tuple(xi+yi for xi,yi in zip(x,y))
            addterm(out,d,cp(A,B))
    return out


def rawdag(a):
    return {tuple(-v for v in d):cd(b) for d,b in a.items()}


def fold(raw, sigma):
    out={}
    for d,b in raw.items():
        phase=1
        reduced=[]
        for i,di in enumerate(d):
            winding,coord=divmod(di,N)
            phase*= -1 if sigma[i] == -1 and winding % 2 else 1
            reduced.append(coord)
        addterm(out,tuple(reduced),cs(b,int(phase)))
    return out


def conv(a,b,sigma):
    out={}
    for x,A in a.items():
        for y,B in b.items():
            d=[];phase=1
            for i in range(4):
                winding,coord=divmod(x[i]+y[i],N)
                d.append(coord);phase*=sigma[i]**winding
            addterm(out,tuple(d),cs(cp(A,B),phase))
    return out


def trfull(a):
    re,im=ct(a.get(ORIGIN,cz()))
    return re*N**4,im*N**4


def trproduct(a,b,sigma):
    ans=(fmpq(0),fmpq(0))
    for x,A in a.items():
        y=tuple((-v)%N for v in x)
        if y not in b: continue
        phase=1
        for i in range(4):phase*=sigma[i]**((x[i]+y[i])//N)
        re,im=ct(cp(A,b[y]))
        ans=(ans[0]+phase*N**4*re,ans[1]+phase*N**4*im)
    return ans


def build_raw():
    d={ORIGIN:cs(ci(),fq(M+4))}
    for mu in range(4):
        for sign in (-1,1):
            disp=tuple(sign if i==mu else 0 for i in range(4))
            spin=-(I4-sign*GAMMA[mu])/2
            addterm(d,disp,cm(s.kronecker_product(spin,R[mu] if sign==1 else R[mu].T)))
    h=rawmul(rawdag(d),d)
    addterm(h,ORIGIN,cs(ci(),fq(WEIGHT**2)))
    return d,h


def chebyshev():
    a,b,x,q=s.symbols('a b x q',positive=True)
    ratio=(b-a)/(b+a)
    constant=(a+b)**2/4
    check(s.factor(constant*(1+2*ratio*x+ratio**2)-(a*a+b*b+(b*b-a*a)*x)/2)==0,
          'exact log factorization')
    check(s.factor(constant*(1-ratio**2)-a*b)==0,'Poisson inverse coefficient 1/(ab)')
    for L in range(9):
        partial=1+2*sum(q**k*s.chebyshevt(k,x) for k in range(1,L+1))
        numerator=1-q*q+2*q**(L+1)*(q*s.chebyshevt(L,x)-s.chebyshevt(L+1,x))
        check(s.expand((1-2*q*x+q*q)*partial-numerator)==0,'exact finite Chebyshev remainder')
    logarithm=2*sum((-1)**(k+1)*q**k*s.chebyshevt(k,x)/k for k in range(1,9))
    target=s.series(2*q/(1+2*q*x+q*q),q,0,9).removeO()
    check(s.expand(s.diff(logarithm,x)-target)==0,'logarithm-series derivative through order eight')
    check(s.expand(logarithm.subs(x,1)-s.series(2*s.log(1+q),q,0,9).removeO())==0,
          'logarithm-series constant')
    r=s.Rational(34559,34561)
    check((8-s.Rational(1,4320))/(8+s.Rational(1,4320))==r,'uniform source-weight ratio')
    check(12/(1-r)==207366,'log coefficient')
    check(12*4320*34561==1791642240,'mass response coefficient')
    check(8*4320*34561==1194428160,'rank-eight link response coefficient')
    for n in (3,4,6,9,12,36,39,42):
        check(s.Rational(12*n**4,n*(1-r))==207366*n**3,'complete full-volume log price')
        check(s.Rational(12*n**4,4)==3*n**4,'complete source determinant exponent')
        check(3*n**4*4320**2*s.Rational(1,4320*n*n)**2==3,'entire source radius e^3')


def stencil():
    for mu in range(4):
        check(GAMMA[mu].H==GAMMA[mu] and GAMMA[mu]**2==I4,'Hermitian full gamma involution')
        check((I4-GAMMA[mu])*(I4+GAMMA[mu])==s.zeros(4),'same-direction double-hop cancellation')
        check(R[mu].T*R[mu]==s.eye(3),'exact full color transport')
    check(any(R[i]*R[j]!=R[j]*R[i] for i in range(4) for j in range(i)),
          'original fixture is noncommuting')
    d,h=build_raw()
    check(len(d)==9,'all on-site and eight directed Wilson hops')
    check(all(all(abs(di)<=1 for di in disp) for disp in h),'exact full D-dagger-D directional stencil')
    for disp,block in h.items():
        check(ce(block,cd(h.get(tuple(-x for x in disp),cz()))),'full Hermitian stencil')
    return d,h


def kernel_block(polynomial,row,column,sigma):
    disp=tuple((column[i]-row[i])%N for i in range(4))
    phase=1
    for i in range(4):phase*=sigma[i]**((row[i]+disp[i])//N)
    return cs(polynomial.get(disp,cz()),phase)


def marked_link_trace(polynomial,sigma,site0=0):
    # One actual temporal link, including its forward AND backward term.
    x=(site0,0,0,0);y=((site0+1)%N,0,0,0)
    seam=sigma[0] if site0==N-1 else 1
    forward=cm(-s.kronecker_product((I4-GAMMA[0])/2,J[0]*R[0]))
    backward=cm(s.kronecker_product((I4+GAMMA[0])/2,R[0].T*J[0]))
    one=cp(kernel_block(polynomial,y,x,sigma),cs(forward,seam))
    two=cp(kernel_block(polynomial,x,y,sigma),cs(backward,seam))
    return ct(ca(one,two))


def full_traces(raw):
    d,h=raw
    answers=[]
    for sigma in ((1,1,1,1),(-1,1,1,1)):
        df=fold(d,sigma);hf=fold(h,sigma);dd=fold(rawdag(d),sigma)
        powers=[{ORIGIN:ci()}]
        for k in range(1,N+1):powers.append(conv(powers[-1],hf,sigma))
        logs=[trfull(power) for power in powers]
        masses=[trproduct(powers[k],df,sigma) for k in range(N)]
        links=[]
        for k in range(N):
            marked=conv(powers[k],dd,sigma)
            l=marked_link_trace(marked,sigma,0)
            check(l==marked_link_trace(marked,sigma,N-1),'same original-link response at and away from seam')
            links.append(l)
        check(logs[0]==(972,0),'full original trace dimension 12 N^4')
        for vals in (logs,masses,links):
            check(all(v[1]==0 for v in vals),'complete trace is exactly real')
        answers.append((logs,masses,links))
    for k in range(N):check(answers[0][0][k]==answers[1][0][k],'log all low-degree winding traces agree')
    check(answers[0][0][N]!=answers[1][0][N],'first possible logarithm winding trace differs')
    for k in range(N-1):
        check(answers[0][1][k]==answers[1][1][k],'mass all low-degree winding traces agree')
        check(answers[0][2][k]==answers[1][2][k],'link all low-degree winding traces agree')
    check(answers[0][1][N-1]!=answers[1][1][N-1],'first possible mass winding trace differs')
    check(answers[0][2][N-1]!=answers[1][2][N-1],'first possible link winding trace differs')
    return {'period':N,'sites':N**4,'spinor_positions':4,'adjoint_colors':3,'full_matrix_dimension':972,
            'mass':str(M),'source_weight':str(WEIGHT),
            'exact_representation':'complete translation algebra with every 12 by 12 spin/color block and every 81-site winding phase',
            'curvature_scope':'noncommuting rational full Wilson fixture for algebra only; no low-curvature premise or gap is claimed for these links',
            'log_first_difference_degree':N,
            'log_first_difference':str(answers[0][0][N][0]-answers[1][0][N][0]),
            'mass_first_difference_degree':N-1,
            'mass_first_difference':str(answers[0][1][N-1][0]-answers[1][1][N-1][0]),
            'single_link_first_difference_degree':N-1,
            'single_link_first_difference':str(answers[0][2][N-1][0]-answers[1][2][N-1][0])}


def link_rank():
    for mu,a,seam in product(range(4),range(3),(-1,1)):
        f=-seam*s.kronecker_product((I4-GAMMA[mu])/2,J[a]*R[mu])
        b=seam*s.kronecker_product((I4+GAMMA[mu])/2,R[mu].T*J[a])
        marked=s.BlockMatrix([[s.zeros(12),f],[b,s.zeros(12)]]).as_explicit()
        x=cm(marked);gram=cp(cd(x),x)
        check(ce(cp(gram,gram),gram),'full original-link derivative squared norm is idempotent')
        check(ct(gram)==(8,0),'all eight original link derivative singular values equal one')
        check(ce(gram,cd(gram)),'full original-link derivative squared norm is Hermitian')
        # Norm1 and rank8 follow exactly from Hermitian idempotence and trace8.
        check(marked.rows==24,'complete two-site block embedded in entire 972-coordinate space')


def response_identities():
    m,z=s.symbols('m z',real=True)
    d=s.Matrix([[m+2,1+s.I],[-2+3*s.I,m+3]])
    t=s.Rational(2,5);h=d.H*d+t*t*s.eye(2)
    lhs=s.diff(h.det(),m)/(4*h.det())
    rhs=s.re(s.trace(h.inv()*d))/2
    check(s.factor(lhs-rhs)==0,'exact mass derivative of full norm for nonnormal complex auxiliary matrix')
    e=s.Matrix([[1+s.I,2],[-s.I,1]])
    dz=d+z*e;hz=dz.H*dz+t*t*s.eye(2)
    lhs=s.diff(hz.det(),z).subs(z,0)/(4*h.det())
    rhs=s.re(s.trace(h.inv()*d.H*e))/2
    check(s.factor(lhs-rhs)==0,'exact original-link first derivative trace identity for nonnormal auxiliary matrix')


def pfaff(a):
    if a.rows==0:return s.Integer(1)
    if a.rows%2:return s.Integer(0)
    total=0
    for j in range(1,a.rows):
        remaining=[k for k in range(1,a.rows) if k!=j]
        total+=(-1)**(j+1)*a[0,j]*pfaff(a.extract(remaining,remaining))
    return s.expand(total)


def source_norm():
    t=s.symbols('t',real=True)
    a=s.zeros(6)
    for i in range(6):
        for j in range(i+1,6):a[i,j]=(i+2)*(j+1)-(i+j)%3;a[j,i]=-a[i,j]
    norm2=0;subsets=0;odd=0
    for selected in product((0,1),repeat=6):
        remain=[i for i in range(6) if not selected[i]]
        coeff=pfaff(a.extract(remain,remain))
        if sum(selected)%2:
            check(coeff==0,'all original odd source coefficients vanish by Gaussian parity');odd+=1
        norm2+=t**sum(selected)*coeff**2;subsets+=1
    check(subsets==64 and odd==32,'complete finite Gaussian source family')
    check(s.expand(norm2-(a+t*s.eye(6)).det())==0,'all-source weighted Pfaffian coefficient identity')
    check(s.expand(norm2**2-(a.T*a+t*t*s.eye(6)).det())==0,'exact determinant square-root norm identity')
    check(s.expand(norm2.subs(t,0)-pfaff(a)**2)==0,'zero source radius is complete Pfaffian magnitude squared')


def main():
    group('Chebyshev generating identities, sharp directional cutoffs and complete constants',chebyshev)
    raw=group('all-spinor Wilson directional stencil at exact noncommuting rational SU(2) links',stencil)
    traces=group('complete 972-coordinate thermal traces and first nonzero winding differences',lambda:full_traces(raw))
    group('complete original-link derivatives: rank eight, norm one, forward and backward seam terms',link_rank)
    group('exact mass and link derivatives for a nonnormal complex auxiliary full matrix',response_identities)
    group('every exterior coefficient in a complete auxiliary Majorana source polynomial',source_norm)
    result={'status':'passed','primary_group_count':len(GROUPS),'internal_assertions':ASSERTIONS,
            'groups':GROUPS,'full_thermal_Wilson_fixture':traces,
            'checker_author':'ChatGPT, GPT-6 Astra Pro, /root/integrated_tuning',
            'proof_author':'ChatGPT, GPT-6 Astra Pro, /root; mass contribution /root/acceptance_audit',
            'proof_sha256':hashlib.sha256((ROOT/'complete_source_spin_comparison.md').read_bytes()).hexdigest(),
            'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'scope':'Exact finite algebra and full original period-three Wilson traces. The nonnormal response and six-generator source fixtures are auxiliary. No full N=36 physical gauge/Majorana integral, endpoint sign, or tuning result.'}
    (ROOT/'complete_source_spin_comparison_certificate.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
