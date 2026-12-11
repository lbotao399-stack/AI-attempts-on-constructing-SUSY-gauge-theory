"""Independent rational quaternion frame, paired leakage and source-coefficient audit.
No claim of discretizing the SU(2) Wilson measure or proving its thermal bounds.
"""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as Q
from itertools import product
from math import prod
here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
pins={'electric_clover_candidate114.md':'b225da5a1794616ac3e306167d042ed2cbebcaf9',
      'electric_candidate115.md':'7fdc2384262321fa4505acdc919eee24a08baf0c',
      'physical_tangent135.md':'5ce06f93e14920da28523e5bf823a72d3ac6d4fa',
      'haar_adjoint137.md':'ea0670ef6363301d62c3a91a702c910cb1134296',
      'original_electric_spin_exponential_moments.md':'e51c0833e60f793290b59e3047ee3a8de7168916'}
for n,h in pins.items():
    paths=[here/n,here.parent/'r138_leads'/'replay_repo'/scope/n,here.parent/'r137_leads'/'replay_repo'/scope/n]
    assert any((b:=p.read_bytes()) and sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()==h for p in paths if p.is_file())
def qm(u,v):
    a,b,c,d=u;e,f,g,h=v
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def qc(q):return (q[0],-q[1],-q[2],-q[3])
def dot(a,b):return sum((x*y for x,y in zip(a,b)),Q())
def scl(c,x):return tuple(c*a for a in x)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return add(x,scl(-1,y))
def eye(n):return tuple(tuple(Q(i==j) for j in range(n)) for i in range(n))
def tr(A):return tuple(zip(*A))
def mm(A,B):return tuple(tuple(dot(row,col) for col in tr(B)) for row in A)
def mv(A,v):return tuple(dot(row,v) for row in A)
def diag(x):return tuple(tuple(u*int(i==j) for j in range(len(x))) for i,u in enumerate(x))
def matr(A,s):return tuple(tuple(u*v for u,v in zip(row,rr)) for row,rr in zip(A,s))
def mscale(c,A):return tuple(scl(c,row) for row in A)
def msum(t):return tuple(tuple(sum(x) for x in zip(*r)) for r in zip(*t))
def frame(u,side):return (u,)+tuple(qm(a,u) if side=='L' else qm(u,a) for a in units)
one=(Q(1),Q(0),Q(0),Q(0)); units=eye(4)[1:]
keys=[one,(Q(3,5),Q(4,5),0,0),(Q(5,13),0,Q(12,13),0),(Q(7,25),0,0,Q(24,25))]
keys+= [qm(keys[1],keys[2]),qm(keys[2],keys[1]),qm(keys[3],keys[1]),qc(keys[3])]
frame_count=derivative_count=gauge_count=0
for u in keys:
    for side in ('L','R'):
        R=frame(u,side)
        assert mm(R,tr(R))==eye(4)
        frame_count+=1
        for v in keys:
            for a,r in zip(units,R[1:]):
                # R114 normalized derivative: h=exp(s a/2)u or u exp(s a/2).
                # The two R114 based loops are hg^-1 and g^-1h.
                face=qm(u,qc(v)) if side=='L' else qm(qc(v),u)
                dt=qm(a,face)[0]/2 if side=='L' else qm(face,a)[0]/2
                assert dt==Q(1,2)*dot(r,v)
                # Test native electric-kernel derivative multiplier D log K=beta dt.
                for beta in (Q(7),Q(13,5),Q(25,3)):
                    assert Q(2)/beta*(beta*dt)==dot(r,v)
                    derivative_count+=1
                for l,rgt in product(keys[:4],repeat=2):
                    ug=qm(qm(l,u),qc(rgt));vg=qm(qm(l,v),qc(rgt))
                    g=l if side=='L' else rgt
                    ag=qm(qm(g,a),qc(g))
                    # Both derivatives co-rotate in common color frame at x.
                    arg=qm(ag,ug) if side=='L' else qm(ug,ag)
                    test=dot(arg,vg)
                    assert test==dot(r,v)
                    gauge_count+=1
# Finite positive transfer model only for exact square algebra; arbitrary
# noncommuting matrices and rational square eigenvalues let us retain ties.
leak_count=mixed_count=nonzero_cross=strict_count=ties_count=thermal_count=0
for idx in range(4):
    n=4
    w=tuple(Q(k+1+idx) for k in range(n)); den=dot(w,w)
    O=tuple(tuple(Q(i==j)-2*w[i]*w[j]/den for j in range(n)) for i in range(n))
    assert mm(O,tr(O))==eye(n)
    eta=tr(O)
    for roots in ((3,2,2,1),(4,3,2,1),(5,4,4,2)):
        lam=tuple(Q(v*v) for v in roots)
        T=mm(mm(O,diag(lam)),tr(O))
        for beta in (Q(1),Q(13,3),Q(12)):
            z=[]; tangent=[]; As=[]; bmat=[]
            for side,U in [('L',keys[:4]),('R',keys[4:])]:
                frames=tuple(frame(u,side) for u in U)
                # Native real pointwise four-vector rotation, AFTER T application.
                M=tuple(diag(tuple(u[a] for u in U)) for a in range(4))
                assert msum(tuple(mm(m,m) for m in M))==eye(n)
                W=msum(tuple(mm(m,mm(T,m)) for m in M))
                W_direct=tuple(tuple(T[x][y]*dot(U[x],U[y]) for y in range(n)) for x in range(n))
                assert W==W_direct
                b=tuple(tuple(dot(eta[j],mv(W,eta[i]))/(roots[i]*roots[j]) for i in range(n)) for j in range(n))
                assert b==tr(b)
                zi=[]; ai=[]; AA=[]
                for i in range(n):
                    A=tuple(scl(1/lam[i],mv(T,mv(m,eta[i]))) for m in M)
                    rot=tr(tuple(mv(fr,vec) for fr,vec in zip(frames,tr(A))))
                    assert rot[0]==scl(1/lam[i],mv(W,eta[i]))
                    for r in range(1,4):
                        deriv=tuple(tuple(Q(1,2)*beta*dot(frames[x][r],U[y])*T[x][y] for y in range(n)) for x in range(n))
                        assert rot[r]==scl(Q(2)/(beta*lam[i]),mv(deriv,eta[i]))
                    force=tuple(scl(-beta/2,v) for v in rot[1:])
                    lhs=sum(dot(sub(v,mv(m,eta[i])), sub(v,mv(m,eta[i]))) for v,m in zip(A,M))
                    rhs=dot(sub(rot[0],eta[i]),sub(rot[0],eta[i]))+Q(4)/beta**2*sum(dot(v,v) for v in force)
                    assert lhs==rhs
                    assert sum(dot(a,a) for a in A)==sum(dot(a,a) for a in rot)
                    zi.append(rot[0]); ai.append(force); AA.append(rot); leak_count+=1
                z.append(zi);tangent.append(ai);As.append(AA);bmat.append(b)
                # R135 uses oriented p_i on strict pairs; symmetric AM-GM for
                # this all-physical thermal moment is a separate step.
                for N in (2,4,8,10):
                    p=[x**N/sum(y**N for y in lam) for x in lam]
                    D=tuple(tuple(b[j][i]-Q(i==j) for i in range(n)) for j in range(n))
                    lhs=sum(p[i]*dot(sub(zi[i],eta[i]),sub(zi[i],eta[i])) for i in range(n))
                    rhs=sum(p[i]*lam[j]/lam[i]*D[j][i]**2 for j in range(n) for i in range(n))
                    assert lhs==rhs<=sum(p[i]*D[j][i]**2 for j in range(n) for i in range(n))
                    thermal_count+=1
            for i,j in product(range(n),repeat=2):
                zz=[add(z[0][r],z[1][r]) for r in (i,j)]
                ss=[tuple(add(a,b)for a,b in zip(As[0][r],As[1][r]))for r in (i,j)]
                aa=[tuple(add(a,b)for a,b in zip(tangent[0][r],tangent[1][r]))for r in (i,j)]
                b=bmat[0][j][i]+bmat[1][j][i]
                c=(Q(roots[i],roots[j])+Q(roots[j],roots[i]))/2
                d=Q(3)/(2*beta)
                assert dot(eta[j],zz[0])+dot(zz[1],eta[i])==2*c*b
                lhs=sum(dot(u,v)for u,v in zip(*aa))/(4*beta)+Q(3,16)*c*b
                rhs=beta/16*(sum(dot(u,v) for u,v in zip(*ss))-dot(sub(zz[0],scl(d,eta[i])),sub(zz[1],scl(d,eta[j])))+d*d*Q(i==j))
                assert lhs==rhs
                if sum(dot(a,b) for a,b in zip(tangent[0][i],tangent[1][j])):nonzero_cross+=1
                if lam[i]!=lam[j]:strict_count+=1
                if i!=j and lam[i]==lam[j]:ties_count+=1
                mixed_count+=1
assert nonzero_cross and strict_count and ties_count
print(f'PASS: {len(pins)} immutable native source pins, {frame_count} complete quaternion frames, {derivative_count} normalized left/right derivatives, {gauge_count} independent endpoint gauge rotations, {leak_count} finite full Pythagorean norm checks, {thermal_count} symmetric thermal radial prices, {mixed_count} exact L3 cross-source checks ({strict_count} strict orientations, {ties_count} tied offdiagonals, {nonzero_cross} nonzero cross terms).')
