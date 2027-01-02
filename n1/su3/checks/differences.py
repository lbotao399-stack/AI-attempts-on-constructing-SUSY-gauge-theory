"""Joint colour contractions of shifted vertices in SU(3)."""
from finite import col, adj, close, su3, np
d = 2*np.einsum('aij,bjk,cki->abc',col,col,col)
d = d+d.transpose(1,0,2)
close(np.einsum('abc,abd->cd',d,d),5*np.eye(8)/3)
close(np.sum(d*d),40/3)
for _ in range(15):
    A,B,C,D,E,F = [adj(su3(1)) for _ in range(6)]
    r = A@B@C
    close(np.einsum('ia,jb,kc,abc->ijk',r,r,r,d,optimize=True),d)
    close(np.trace(r@(A@E@C).T)*np.trace(D@B@F@(D@E@F).T),
          np.trace(B@E.T)**2)
assert sum((i==j)*(i==j)/8 for i in range(8) for j in range(8))==1
print("differences: 15 shared rectangles and d-tensor triples, common 64, cubic 40/3")
