# Wilson kernel H = chir (D_W - 1), rho = 1, periodic torus L^d, general rep; plaquette roughness.
# D_W - 1 = (d-1) - sum_mu [P^-_mu T_mu + P^+_mu T_mu^*]   (sharp_locality.md@6850532:37)
import numpy as np
s1=np.array([[0,1],[1,0]],complex); s2=np.array([[0,-1j],[1j,0]],complex); s3=np.diag([1.,-1.]).astype(complex); I2=np.eye(2)
def gammas(d):
    if d==2: return [s1,s2], s3
    if d==4:
        g=[np.kron(s1,s) for s in (s1,s2,s3)]+[np.kron(s2,I2)]
        return g, np.kron(s3,I2)
    raise ValueError
def sites(L,d): return int(L**d)
def idx(x,L):
    r=0
    for c in x: r=r*L+(c%L)
    return r
def coords(L,d):
    return np.array(np.unravel_index(np.arange(L**d),(L,)*d)).T
def su2(v):  # exp(i v.sigma)
    a=np.linalg.norm(v);
    if a<1e-15: return np.eye(2,dtype=complex)
    n=v/a; return np.cos(a)*np.eye(2)+1j*np.sin(a)*(n[0]*s1+n[1]*s2+n[2]*s3)
def adj(U):  # SO(3) adjoint, real basis sigma_a/sqrt2
    S=[s1,s2,s3]; return np.array([[0.5*np.trace(S[a]@U@S[b]@U.conj().T).real for b in range(3)] for a in range(3)])
def Tmat(links,L,d,mu,nc):
    # links[x][mu]: nc x nc rep matrix; (T_mu psi)(x) = R(U_mu(x)) psi(x+mu)
    V=L**d; T=np.zeros((V*nc,V*nc),complex); X=coords(L,d)
    for i,x in enumerate(X):
        y=x.copy(); y[mu]+=1; j=idx(y,L)
        T[i*nc:(i+1)*nc, j*nc:(j+1)*nc]=links[i][mu]
    return T
def kernel(links,L,d,nc):
    g,ch=gammas(d); ns=g[0].shape[0]; V=L**d; n=V*nc
    X=(d-1)*np.eye(n*ns,dtype=complex)
    for mu in range(d):
        T=Tmat(links,L,d,mu,nc)
        Pm=(np.eye(ns)-g[mu])/2; Pp=(np.eye(ns)+g[mu])/2
        # ordering: site, colour, spin  -> kron(T, P) with T acting on (site,colour)
        X-=np.kron(T,Pm)+np.kron(T.conj().T,Pp)
    C=np.kron(np.eye(n),ch)
    return C@X, C, ns
def plaq(links,L,d,x,mu,nu):
    i=idx(x,L); y=x.copy(); y[mu]+=1; z=x.copy(); z[nu]+=1
    return links[i][mu]@links[idx(y,L)][nu]@np.linalg.inv(links[idx(z,L)][mu])@np.linalg.inv(links[i][nu])
def omega_site(links,L,d,nc):
    # w1(x) = sum over plaquettes p containing x of ||1 - R(U_p)||  (operator norm in the rep)
    V=L**d; X=coords(L,d); w=np.zeros(V); om=[]
    for i,x in enumerate(X):
        for mu in range(d):
            for nu in range(mu+1,d):
                P=plaq(links,L,d,x.copy(),mu,nu); o=np.linalg.norm(np.eye(nc)-P,2); om.append(o)
                for c in [(0,0),(1,0),(0,1),(1,1)]:
                    y=x.copy(); y[mu]+=c[0]; y[nu]+=c[1]; w[idx(y,L)]+=o
    return w, np.array(om)
def sgn(H):
    e,v=np.linalg.eigh(H); s=np.where(e>=0,1.0,-1.0); return (v*s)@v.conj().T, e, v
