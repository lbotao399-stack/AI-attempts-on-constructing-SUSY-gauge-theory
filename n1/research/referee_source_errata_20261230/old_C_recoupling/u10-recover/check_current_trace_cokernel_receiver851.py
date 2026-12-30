exec(open('u10-recover/check_trace_compatible_three_current_recoupling851.py').read().split('pe=dict')[0])
pe=dict(zip(p,[0,0,0,1])); Kp={(r,n):P[r,n].subs(pe)[:2,2:] for r,n in product(range(4),repeat=2)}
Kmat=s.BlockMatrix([[Kp[m,n] for n in range(3)] for m in range(3)]).as_explicit()
Iplus=s.Matrix.hstack(*Kmat.columnspace()).conjugate(); Iminus=s.Matrix.hstack(*Kmat.T.columnspace()).conjugate()
Tplus=s.Matrix(8,2,lambda i,o:sum(Ei[i%2,b]*t[i//2][b,o] for b in B))
Tminus=s.Matrix(8,2,lambda i,o:sum(Edi[i%2,db]*t[i//2][o,db] for db in B))
for I0,T0 in [(Iplus,Tplus),(Iminus,Tminus)]:
 assert T0[:6,:].rank()==2
 assert s.Matrix.hstack(I0,T0[:6,:]).rank()==2
 print('TRANSVERSE trace dual basis conversion:',I0.gauss_jordan_solve(T0[:6,:])[0])
 print('LONGITUDINAL trace coefficients:',T0[6:,:])
print('PASS exact transverse dual spin1/2 support equals restricted literal Algebra(17) epsilon-trace map for both chiralities.')
Jtrace4=s.Matrix(2,2,lambda a,db:sum(ti[3,2*b+db]*E[a,b] for b in B))
assert Jtrace4==s.eye(2)/2
print('PASS literal inverse t current trace subtraction in fourth vector component: JTL4=J4−(r/2)barLambda.')
delta=lambda i,j:int(i==j)
basis=[lambda r,n:G[r]*G[3]*G[n],lambda r,n:delta(r,3)*G[n],lambda r,n:delta(n,3)*G[r],lambda r,n:delta(r,n)*G[3],lambda r,n:delta(r,3)*delta(n,3)*G[3]]
for f,c in zip(basis,[4,4,1,1,1]):
 z=sum(((f(3,n)*Ci)[:2,2:]*Tminus[2*n:2*n+2,:] for n in range(4)),s.zeros(2))
 assert z==c*E
print('PASS full trace of plus divergence on lower mixed pair: [4,4,1,1,1] times epsilon, hence Lambda read from the same current-pair Ward defect.')
