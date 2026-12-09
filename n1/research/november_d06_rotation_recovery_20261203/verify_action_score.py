"""R93 finite rational audits. Does not simulate the Wilson law or check analytic inputs."""
from fractions import Fraction as Q
from itertools import product

def mat(a): return tuple(tuple(map(Q,r)) for r in a)
def trans(a): return tuple(zip(*a))
def mul(a,b): return mat([[sum(x*y for x,y in zip(r,c,strict=True)) for c in trans(b)] for r in a])
def add(a,b): return mat([[x+y for x,y in zip(r,s,strict=True)] for r,s in zip(a,b,strict=True)])
def scale(a,k): return mat([[k*x for x in r] for r in a])
def sub(a,b): return add(a,scale(b,-1))
def eye(n): return mat([[int(i==j) for j in range(n)] for i in range(n)])
def chain(*xs):
    a,*rest=xs
    for b in rest:a=mul(a,b)
    return a
def power(a,j):
    ans=eye(len(a))
    for _ in range(j):ans=mul(ans,a)
    return ans
def tr(a): return sum(r[i] for i,r in enumerate(a))
def inv(a):
    n=len(a); b=[list(r+s) for r,s in zip(a,eye(n),strict=True)]
    for i in range(n):
        j=next(j for j in range(i,n) if b[j][i]); b[j],b[i]=b[i],b[j]
        g=b[i][i];b[i]=[x/g for x in b[i]]
        for j in range(n):
            if j!=i:
                g=b[j][i];b[j]=[x-g*y for x,y in zip(b[j],b[i],strict=True)]
    return mat([r[n:] for r in b])

def qm(x,y):
    a,b,c,d=x;e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def qsum(xs): return tuple(map(sum,zip(*xs,strict=True)))
def qscale(x,k): return tuple(t*k for t in x)
def dot(x,y): return sum(a*b for a,b in zip(x,y,strict=True))
def plaquettes():
    units=[tuple(Q(i==j,2) for i in range(4)) for j in (1,2,3)]
    us=[tuple(Q(x,5) for x in r) for r in [(3,4,0,0),(-3,0,4,0),(0,3,0,4),(5,0,0,0)]]
    for u in us:
        assert dot(u,u)==1
        for a in units:
            # mixed t,s derivative of 1-Re(exp(tA)U exp(-sA))
            assert qm(qm(a,u),a)[0]==-u[0]/4
        for et in [
            units+[qscale(units[0],-2)],
            [(0,Q(2),Q(3,2),Q(2,3)),*units]]:
            ts=qsum(et); ss=qsum([qm(t,t) for t in et]); cross=[(et[i],et[j]) for i in range(4) for j in range(i+1,4)]
            # product of four Taylor jets; second derivative is twice t^2
            raw=qsum([ss]+[qscale(qm(a,b),2) for a,b in cross])
            com=qsum([qsum([qm(a,b),qscale(qm(b,a),-1)]) for a,b in cross])
            assert raw==qsum([qm(ts,ts),com])
            assert -qm(raw,u)[0]==dot(ts,ts)*u[0]-qm(com,u)[0]
    # Ordered outgoing link pair is unique to one positive plaquette (N>2).
    n=3; N=range(n)
    def bump(x,i):return tuple((v+(j==i))%n for j,v in enumerate(x))
    edges={}
    for x in product(N,repeat=4):
        for i in range(4):
            for j in range(i+1,4):
                p={(x,i),(bump(x,i),j),(bump(x,j),i),(x,j)}
                for e in p:
                    for f in p:
                        if e[0]==f[0] and e[1]<f[1]:edges[(e,f)]=edges.get((e,f),0)+1
    assert len(edges)==6*n**4 and set(edges.values())=={1}

def poly(g,J,C):
    eyeN=eye(len(g)); D=sub(eyeN,scale(g,1/Q(C))); p=scale(eyeN,0); w=eyeN
    for _ in range(J):p=add(p,scale(w,1/Q(C)));w=mul(w,D)
    return p,w

def score():
    # Gram G=F F*, Coo=O O*, B=O F*: noncommuting, rectangular underlying Gram.
    F=mat([[1,1,0,0],[0,1,1,1]]);O=mat([[2,0,1,2],[1,2,-1,3]])
    g=mul(F,trans(F));b=mul(O,trans(F));co=mul(O,trans(O))
    for j in (0,1,3,5):
        p,w=poly(g,j,5);p2,_=poly(g,2*j,5)
        assert sub(scale(p,2),chain(p,g,p))==p2
        R=sub(O,chain(b,p,F))
        assert mul(R,trans(R))==sub(co,chain(b,p2,trans(b)))
        assert mul(R,trans(F))==mul(b,w)
        for H in (p2,mul(R,trans(R)),sub(inv(g),p2)):
            assert H==trans(H) and min(H[0][0],H[1][1],H[0][0]*H[1][1]-H[1][0]**2)>=0
    # Singular scalar score does not permit inversion, yet the cross term vanishes.
    assert poly(mat([[0]]),2,5)==(mat([[Q(2,5)]]),mat([[1]]))
    # Circulant torus; contact B of range 1; finite inverse polynomial has
    # distance-limited support while the true inverse has nonzero tails.
    n=11
    def conv(k):return mat([[k[(i-j)%n] for j in range(n)] for i in range(n)])
    def cir(ns):return [Q(ns.get(j,ns.get(j-n,0))) for j in range(n)]
    k=cir({0:3,1:-1,-1:-1});h=cir({0:1,1:1})
    G=conv(k);B=conv(h);Gi=inv(G);bgi=mul(B,Gi)
    assert Gi==conv([r[0] for r in Gi]) and mul(Gi,G)==eye(n)
    proj=chain(B,Gi,trans(B));assert all(x>0 for x in proj[0])
    assert proj==mul(bgi,trans(B))
    for j in (1,2,3):
        p,w=poly(G,j,5)
        assert mul(G,p)==sub(eye(n),w)
        K=mul(B,p)
        assert all(not K[i][0] for i in range(n) if min(i,n-i)>j)
        assert sub(bgi,K)==mul(bgi,w)

def transfer():
    # T diagonal, physical P not identity; X orthogonal selfadjoint swap,
    # so X crosses sectors. Multiplicity 3 chosen for sum X^2 =3I.
    P=mat([[1,0,0],[0,0,0],[0,0,1]])
    X=mat([[0,1,0],[1,0,0],[0,0,1]])
    for eig in [(0,2,1),(2,0,1),(1,3,2)]:
        t=mat([[eig[i] if i==j else 0 for j in range(3)] for i in range(3)])
        for n in (2,3,6):
            Z=tr(chain(P,power(t,n))); assert Z>0
            W=[tr(chain(P,power(t,n-j),X,power(t,j),X))/Z for j in range(n+1)]
            assert W[0]==1
            for j in range(1,n):
                dd=sum(P[a][a]*X[a][b]**2*Q(eig[a])**(n-j-1)*Q(eig[b])**(j-1)*(eig[a]-eig[b])**2 for a,b in product(range(3),repeat=2))/Z
                assert W[j-1]-2*W[j]+W[j+1]==dd>=0
            assert all(w>=1-j*(1-W[1]) for j,w in enumerate(W))
    assert P!=eye(3) and mul(P,X)!=mul(X,P)

def born():
    h0=mat([[3,1,0],[1,-2,1],[0,1,2]])
    h=mat([[2,1,0],[1,-1,0],[0,0,4]]) # P commutes with h but not h0
    E=mat([[1,0],[0,0],[0,1]]);P=mat([[1,0,0],[0,1,0],[0,0,0]])
    g=inv(h0);q=inv(h);d=sub(h,h0);Y=chain(d,g,E)
    assert chain(trans(E),sub(q,g),E)==sub(chain(trans(Y),q,Y),chain(trans(E),g,d,g,E))
    assert mul(P,Y)==sub(chain(h,P,g,E),mul(P,E))
    u=mat([[Q(3,5),-Q(4,5),0],[Q(4,5),Q(3,5),0],[0,0,1]])
    assert mul(u,trans(u))==eye(3)
    a=sub(u,eye(3));assert tr(a)==-tr(mul(a,trans(a)))/2
    # F and P noncommuting projections, chi diagonal; exact identity and bound
    F=mat([[Q(1,2),Q(1,2),0],[Q(1,2),Q(1,2),0],[0,0,1]])
    p=mat([[1,0,0],[0,Q(1,2),Q(1,2)],[0,Q(1,2),Q(1,2)]])
    for j in (Q(3,5),Q(4,5)):
        chi=mat([[1,0,0],[0,j,0],[0,0,0]])
        z=chain(F,chi,p); gap=chain(F,chi,sub(eye(3),p))
        assert tr(chain(trans(z),z))==tr(chain(F,chi,p,chi))
        assert tr(chain(F,chi,chi))-tr(chain(F,chi,p,chi))==tr(chain(trans(gap),gap))>=0

def conditional_score():
    # On two interior Ising bits, one exterior bit, strictly positive nonproduct
    # weight. Site heat baths satisfy exact conditional centering at fixed exterior.
    states=list(product((-1,1),repeat=3))
    w={(x,y,z):Q(11+2*x*y+3*y*z+x*z+x) for x,y,z in states}
    def f(s):x,y,z=s;return x*y # independent of exterior
    def test(s):x,y,z=s;return x+2*y*z
    def hb(s,i,h):
        ss=[s[:i]+(b,)+s[i+1:] for b in (-1,1)]
        return sum(w[u]*h(u) for u in ss)/sum(w[u] for u in ss)
    def L(s,h):return sum(hb(s,i,h)-h(s) for i in range(3))
    for z in (-1,1):
        block=[s for s in states if s[2]==z]
        assert all(hb(s,2,f)==f(s) for s in block)
        assert sum(w[s]*L(s,f) for s in block)==0
    assert sum(w[s]*L(s,f)*test(s) for s in states)==sum(w[s]*f(s)*L(s,test) for s in states)

def bands():
    t=Q(1,8);S=Q(1,4);k=Q(1,16);ss=[S/2**i for i in range(16)]
    low=sum(min(s*s,t**4+k*s*s)/s for s in ss)
    assert low<=4*(t*t+k*S)
    assert sum(s*s for s in ss)<=2*S*S
    # Geometric terms at optimized scales, exponents only, no real power rounding.
    assert Q(2,7)/2+Q(5,7)/30==Q(1,6) and Q(2,7)/2+Q(5,7)==Q(6,7)
    for a,b,m,w in [(Q(7,27),Q(13,27),1,Q(14,27)),(Q(14,53),Q(25,53),3,Q(28,53)),(Q(21,80),Q(19,40),2,Q(21,40))]:
        d=1-Q(26,7)*a
        assert d>0 and b>a and b<2*a and 2*a==1-b==m*d+b==w
    assert Q(21,40)+Q(1,2)==Q(41,40) and Q(41,40)-Q(25,53)==Q(1173,2120)
    assert Q(28,53)>Q(21,40)>Q(14,27)>Q(1,2)
    assert Q(1,3)==Q(2,3)*Q(1,2) and Q(8,3)-Q(2,3)==2

if __name__=='__main__':
    for test in (plaquettes,score,transfer,born,conditional_score,bands):
        test();print(test.__name__+': ok')
