"""Exact target plaquette link support and selected strength coefficients."""
import sympy as S
I=S.I
sigma=[S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1)]
t=S.symbols('t',real=True)
def step(x,mu):return tuple((v+(j==mu))%4 for j,v in enumerate(x))
anchors=[(1,1,1,1),(1,1,1,1),(1,1,1,3)]
planes=[(0,1),(0,2),(0,1)]
chosen=[(step(x,r),s) for x,(r,s) in zip(anchors,planes)]
U={b:S.cos(t)*S.eye(2)+I*S.sin(t)*sigma[a] for a,b in enumerate(chosen)}
checks=0
for a,(x,(r,s)) in enumerate(zip(anchors,planes)):
    edges=[(x,r),(step(x,r),s),(step(x,s),r),(x,s)]
    assert [b for b in edges if b in U]==[chosen[a]];checks+=1
    V=U.get(edges[0],S.eye(2))*U.get(edges[1],S.eye(2))*(U.get(edges[2],S.eye(2))*U.get(edges[3],S.eye(2))).inv()
    for b in range(3):
        val=S.simplify(S.trace(sigma[b]*V)/(2*I))
        assert val==(S.sin(t) if a==b else 0);checks+=1
print(f'PASS {checks} exact selected literal plaquette support/no cross-affect and strength identities.')
