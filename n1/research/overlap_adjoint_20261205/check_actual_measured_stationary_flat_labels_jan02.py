from fractions import Fraction as F
from random import Random
r=Random(20270102)
# A path tree with explicit summand and multiplication tags. Graph leaf
# labels are bijected, not discarded merely because the coefficient is zero.
for _ in range(64):
    native=[('G',i) for i in range(3)]
    perm=list(range(3));r.shuffle(perm)
    newgraph=[('G',i) for i in perm]
    const=[('C',i) for i in range(2)]
    cg={p:F(r.randrange(-8,9),r.randrange(1,9)) for p in const}
    def rec(tree, graph):
        if tree=='G': return {p:F(0) for p in graph}
        if tree=='C': return cg.copy()
        o,x,y=tree
        a,b=rec(x,graph),rec(y,graph)
        if o=='+': return {(o,0,p):v for p,v in a.items()}|{(o,1,p):v for p,v in b.items()}
        return {(o,p,q):v*w for p,v in a.items() for q,w in b.items()}
    def trans(p):
        if p[0]=='G': return ('G',perm[p[1]])
        if p[0]=='C': return p
        if p[0]=='+': return ('+',p[1],trans(p[2]))
        return ('*',trans(p[1]),trans(p[2]))
    tree=('+','C',('*',('+','G','C'),('+','C','G')))
    for k in range(1,4):
        old,new=rec(tree,native),rec(tree,newgraph)
        assert len(old)==len(new)
        assert {trans(p) for p in old}==set(new)
        assert all(v==new[trans(p)] for p,v in old.items())
        tree=('*',tree,('+','C','G'))
print("64 exact stationary zero-graph recursive label and coefficient diagnostics PASS")
