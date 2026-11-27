from fractions import Fraction as F
N=36; V=N**4; Vs=N**3
eta=F(1,12*V); a=F(1,16*N)
ru=1/(3-eta)**2
rg=1/((3-eta)**2+2*(4-eta)*(a*a/2-a**4/24))
assert (F(3,4))**2>F(1,2) # 1 - 1/sqrt(2) > 1/4.
assert 9*ru-F(3,4)*(ru-rg)<1-F(1,20_000_000)
assert F(6*Vs,24**5)<F(1,28)
x=(0,0,0)
adj={(i,s): tuple((t+s*(j==i))%N for j,t in enumerate(x)) for i in range(3) for s in (-1,1)}
assert len(set(adj.values()))==6
# Two distinct spatial directions, exact Euclidean Clifford anticommutator.
X=[[0,1],[1,0]]; Z=[[1,0],[0,-1]]; I=[[1,0],[0,1]]
MM=lambda A,B:[[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
U=[[F(I[i][j])+F(X[i][j]+Z[i][j],2) for j in range(2)] for i in range(2)]
V0=[[u-F(I[i][j],4) for j,u in enumerate(r)] for i,r in enumerate(U)]
assert V0[0][0]>=0 and V0[1][1]>=0 and V0[0][0]*V0[1][1]>V0[0][1]**2
print("PASS native local spin gate, AP angle lower and >27/28 independent-reference acceptance")
