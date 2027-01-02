import random
rng=random.Random(20270102)
for i in range(10000):
    L=rng.choice(range(3,30,2)); P=rng.randrange(0,1000); r=rng.randrange(1,10**10)
    R=r//100000; Rc=R//L
    bsel=rng.randrange(0,10000); bself=rng.randrange(0,10000)
    B=max(4*(R+4)+1,4*(16*P+2*L)+1)
    D=((B+1)//2)//L+1; DL=D+2
    Q=(16*P+2*L+1)//L+1; A=max((R+5)//L+1,Q)
    Coff=max((R+2)//L+1,Rc+1+max(Rc,bsel)+2)+Q
    Doff=A+Coff; DF=max(Doff,D+max(DL,2))
    Dw=(((L*r//10)+1)//2)//L+1
    H=Dw+max(DL,DF,D+2)+bself+3
    C=10*(16*P+2*L+20)
    assert 20*Dw<=r+40
    assert 100000*H<=5004*r+100000*(bsel+bself+C)
    if A+H<r:
        assert 600*r-(A+H)>10*r
        assert 200*r-(A+H)>10*r
print('PASS 10000 original floor and actual projected numerical/offset/frozen hull bounds')
