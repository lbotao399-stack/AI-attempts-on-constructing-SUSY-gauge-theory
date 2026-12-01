from fractions import Fraction as F

def g(q,u,n):
    return (q**u+q**(n-u))/(1+q**n)

def A(q,t,n):
    C=g(q,t,n)
    return C,(g(q,t+1,n)-g(q,t-1,n))/(2*C)

checks=0
for n in range(6,61,6):
    t=n//3
    qs={"+":1-F(1,n),"-":1-F(2,n)}
    G={s:A(q,t,n) for s,q in qs.items()}
    cp,bp=G["+"]
    cm,bm=G["-"]
    for c,b in G.values():
        assert c>0 and b<0
        checks+=2
    W=-2*cp*cm*(bp+bm)
    P=[]
    for k in (F(1),F(0)):
        rp,rm=k*bp,bm/2
        delta=-2*cp*cm*(rp+rm)
        p=2*cp*cm*(bm*rp-bp*rm)
        assert delta>0 and W>0
        c1,c2=cm-cp,cm+cp
        s1,s2=cp*bp+cm*bm,cm*bm-cp*bp
        t1,t2=cm*rm+cp*rp,cm*rm-cp*rp
        assert p==s2*t1-s1*t2
        assert delta==c1*t2-c2*t1
        assert W==c1*s2-c2*s1
        P.append(p)
        checks+=5
    assert P[0]>0 and P[1]==-P[0]
    checks+=2
    V=n**3
    for u in (t-1,t,t+1):
        for q in qs.values():
            gh,soft=g(F(1,2),u,n),g(q,u,n)
            def K(d):
                return (gh if d%n==0 else 0)+(soft-gh)*(1+(-1)**(d%n))/V
            def reader(d,sign):
                return K(d)/2+sign*(K(d+1)+K(d-1))/4
            def norm(d,sign):
                return reader(d,sign)/2+sign*(reader(d+1,sign)+reader(d-1,sign))/4
            for d in range(n):
                assert reader(d,1)==(-1)**d*reader(d,-1)
                assert norm(d,1)==(-1)**d*norm(d,-1)
                checks+=2
print(f"{checks} exact AP momentum-concentration and sign checks passed")

