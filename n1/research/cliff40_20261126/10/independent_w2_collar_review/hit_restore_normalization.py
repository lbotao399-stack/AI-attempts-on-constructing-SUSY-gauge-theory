"""Exact three-stratum inclusion/exclusion and support countercontrol; synthetic."""
from fractions import Fraction as F
# mass, Schur F, ordered score S, direct derivative/contact K
state={"G":(2,1,2,0),"A_only":(3,3,-1,2),"AB":(5,-2,4,-1)}
def moments(keys):
    return tuple(sum(row) for row in zip(*[(m,m*x,m*y,m*(x*y+k))
                                           for m,x,y,k in (state[s] for s in keys)]))
def response(v):
    b,t,z,tz=map(F,v)
    assert b>0
    return tz/b-t*z/b**2
G=moments(["G"])
A=moments(["A_only","AB"])
B=moments(["AB"])
AB=moments(["AB"])
direct=moments(state)
restored=tuple(g+a+b-ab for g,a,b,ab in zip(G,A,B,AB))
assert direct==restored
assert response(restored)!=response(G)
assert response(restored)!=response(G)+response(A)+response(B)-response(AB)
assert response(restored)!=response(tuple(g+a+b for g,a,b in zip(G,A,B)))
read={"F":{0},"S":{0},"K":{0},"flagA":{1},"flagB":{2}}
supports={key:set().union(*(read[s] for s in fields)) for key,fields in {
    "G":("F","S","K","flagA","flagB"),
    "A":("F","S","K","flagA"),
    "B":("F","S","K","flagB"),
    "AB":("F","S","K","flagA","flagB")}.items()}
assert supports["AB"]==supports["A"]|supports["B"]=={0,1,2}
assert supports["A"] < supports["AB"] and supports["B"] < supports["AB"]
print("nonnegative strata moments",[(k,moments([k])) for k in state])
print("signed restore rows (G,+A,+B,-AB)",[G,A,B,tuple(-a for a in AB)])
print("positive original Z00",restored[0],"correct mixed",response(restored))
print("cut-only mixed",response(G),"sector-renormalized restore",response(G)+response(A)+response(B)-response(AB))
print("omit intersection",response(tuple(g+a+b for g,a,b in zip(G,A,B))))
print("intersection label complete support", sorted(supports["AB"]))
