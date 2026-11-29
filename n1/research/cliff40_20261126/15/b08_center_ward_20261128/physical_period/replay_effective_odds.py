"""Two complete measured time orbits at fixed effective hot-to-cold odds."""
from fractions import Fraction as F
from pathlib import Path

from replay_complete_curve import mean_curve
from replay_mass_curve import add,evaluate,mul_const,num_tangent,read_curves,records,ward


def field(path,hot,seed,digest):
    origins=set()
    for sha,data in records(path,True):
        header=data.splitlines()[0].split()
        n,field_seed,init,sweep,origin=map(int,header[1:6])
        assert sha.decode()==digest and (n,field_seed,init,sweep)==(36,seed,hot,8)
        assert origin not in origins
        origins.add(origin)
    assert origins==set(range(36))
    return mean_curve(list(read_curves(path,True).values()))


def mixed(cold,hot,x,odds,derivative=False):
    c=evaluate(cold,x,derivative)
    h=evaluate(hot,x,derivative)
    return [mul_const(add(a,mul_const(b,odds)),1/(1+odds)) for a,b in zip(c,h,strict=True)]


if __name__=='__main__':
    root=Path(__file__).resolve().parent
    cold=field(root/'complete_cold36.xz',0,16000320,
               '3b442a6acc75fe6fa95a206c67e683ca883ae673372d924cff67467979a6ee98')
    hot=field(root/'complete_hot36.xz',1,16000321,
              '99c2572d73463ab462a6e1e9ebacb61bfeead6ed5d8d338cc81c9e07b15e74b9')
    odds=F(6881,10000)
    for x,sign in ((-1,-1),(1,1)):
        p,_=ward(mixed(cold,hot,(F(x),F(x)),odds))
        assert p[1]<0 if sign<0 else p[0]>0
    for j in range(32):
        x=F(j,16)-1,F(j+1,16)-1
        rows=mixed(cold,hot,x,odds)
        _,den=ward(rows)
        slope=num_tangent(rows,mixed(cold,hot,x,odds,True))
        assert den[1]<-F(2222,10**18)
        assert slope[0]>F(375,10**20) and slope[1]<F(609,10**20)
    print('Fixed effective odds 6881/10000 on the two reference lifts give one simple mass zero.')
