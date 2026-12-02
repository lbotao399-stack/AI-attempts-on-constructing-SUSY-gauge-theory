"""Exact rotation projections and center-sign Taylor coefficients on a two-cube prism."""
from fractions import Fraction as F
from itertools import product


def characters(t):
    values=[1,1+t]
    for j in range(2,7):
        values.append(t*values[-1]-values[-2])
    return values


def fivefold_pair():
    # Each cosine parameter t=2cos(v) satisfies t^2=1-t and their sum is -1.
    prev,cur=(1,0),(1,1)
    pairs=[prev,cur]
    for j in range(2,7):
        nxt=(cur[1]-prev[0],cur[0]-cur[1]-prev[1])
        pairs.append(nxt)
        prev,cur=cur,nxt
    return [2*a-b for a,b in pairs]


def check_rotations():
    unit,half,third,fourth=map(characters,(2,-2,-1,0))
    fifth=fivefold_pair()
    cube=[F(unit[j]+9*half[j]+8*third[j]+6*fourth[j],24) for j in range(7)]
    ico=[F(unit[j]+15*half[j]+20*third[j]+12*fifth[j],60) for j in range(7)]
    assert cube[:5]==[1,0,0,0,1]
    assert ico==[1,0,0,0,0,0,1]


def spin_moments(q,degree):
    # Three transverse caps (0,1,2) and four walls per slab. Each cube
    # parity fixes one cap from the previous cap and its four lateral faces.
    result={key:[F(0)]*(degree+1) for key in ('Z','A','B','AB')}
    for free in product((-1,1),repeat=9):
        cap=free[0]
        middle=cap
        for sign in free[1:5]:middle*=sign
        last=middle
        for sign in free[5:]:last*=sign
        faces=[cap,middle,last,*free[1:]]
        source=sum(a*b for a,b in zip(faces,q))
        power=F(1,2**9)
        for j in range(degree+1):
            for key,factor in [('Z',1),('A',cap),('B',last),('AB',cap*last)]:
                result[key][j]+=factor*power
            power*=F(source,j+1)
    return result


def convolve(x,y,j):
    return sum(x[k]*y[j-k] for k in range(j+1))


def check_marks():
    q=[F(k,13) for k in range(1,12)]
    coeff=spin_moments(q,5)['AB']
    ab=q[0]*q[2]
    assert coeff==[0,0,ab,0,ab*(sum(t*t for t in q)/2-(q[0]**2+q[2]**2)/3),0]
    raw=spin_moments([1]*11,8)
    # Z(0)=1; Z^2 times the connected covariance starts with the same term.
    connected=[convolve(raw['Z'],raw['AB'],j)-convolve(raw['A'],raw['B'],j) for j in range(9)]
    assert connected==[0]*8+[1]


if __name__=='__main__':
    check_rotations()
    check_marks()
    assert F(32,31)**21 < 2 and F(1,1024)/(1-F(400,1024)) == F(1,624) < F(1,32)
    print('Exact rotation characters, order-four bare rows and degree-eight connected response passed.')
