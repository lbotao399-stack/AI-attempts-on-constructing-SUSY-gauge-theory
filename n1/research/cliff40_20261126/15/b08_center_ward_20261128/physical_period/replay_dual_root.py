"""Root enclosure using twelve adjoint sink solves at each measured origin."""
from fractions import Fraction as F
from pathlib import Path

from replay_center_root import field_identity
from replay_complete_curve import mean_curve
from replay_mass_curve import add,evaluate,num_tangent,read_curves,read_duals,ward

ROOT=Path(__file__).resolve().parent


def check():
    origins=(1,3,20,22)
    archive=ROOT/'four_origins.xz'
    digest=field_identity(archive,origins)
    words=(ROOT/'center_price36.txt').read_text().splitlines()
    result=words[-1].split()
    assert result[:2]==['surface_price','32'] and result[3:]==['untranslated_sha256',digest]
    price=F(float.fromhex(result[2]))
    assert price>F(3,4)
    q=F(80,36**6)
    exponent=4*36**4*(q/80)**6+F(6*36**4,800)*q**10/(1-q)
    probability=exponent/(1-exponent)
    assert 0<probability<F(1,10**49)
    duals=read_duals(ROOT/'four_duals.xz')
    assert {key[-1] for key in duals}==set(origins) and len(duals)==4
    data=read_curves(archive,True,duals)
    assert set(data)==set(duals)
    curve=mean_curve(list(data.values()))
    for radius,left,right in [(2*576*800*probability,F(55955,100000),F(55969,100000)),
                              (F(1,2**40),F(55817,100000),F(56108,100000))]:
        def rows(x,derivative=False):
            return [add(v,(-radius,radius)) for v in evaluate(curve,x,derivative)]
        for value,index in ((left,1),(right,0)):
            num,_=ward(rows((value,value)))
            assert num[index]<0 if index else num[index]>0
        for j in range(32):
            cell=F(j,16)-1,F(j+1,16)-1
            vals=rows(cell)
            _,den=ward(vals)
            slope=num_tangent(vals,rows(cell,True))
            assert den[0]>F(79,10**14) and slope[0]>F(5,10**16)
        print(left,'< 2592 m_root <',right)


if __name__=='__main__':
    check()
