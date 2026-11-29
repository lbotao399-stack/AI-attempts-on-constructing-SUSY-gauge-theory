"""Exclude a common zero of the two highest mass coefficients in the bare odds."""
from fractions import Fraction as F
import json
from pathlib import Path
from replay_mass_curve import add,minus,cross

ROOT=Path(__file__).resolve().parent
ZERO=(F(0),F(0))

def enclose(x,r):
    return x[0]-r,x[1]+r

def load_field(data,price,expected,radius):
    header,*lines=data['output'].splitlines()
    assert header=='heavy '+' '.join(map(str,expected))
    assert data['field']==price.split()[-1]
    assert data['binary']=='070bf068ac647d61c9dce14402881967f8def544a74ee171036b3f009db8a837'
    rows={}
    for line in lines:
        tag,k,ch,*hexes=line.split()
        key=int(k),int(ch)
        assert tag=='coefficient' and key not in rows and len(hexes)==4
        v=[F(float.fromhex(h)) for h in hexes]
        assert v[0]<=v[1] and v[2]<=v[3]
        rows[key]=[enclose((v[0],v[1]),radius),enclose((v[2],v[3]),radius)]
    assert set(rows)=={(i,j) for i in (0,1) for j in (1,2)}
    return rows

def determinant(s,t):
    return minus(cross(s[1],t[0]),cross(s[0],t[1]))

def mass_coefficients(cold,other):
    fields=[cold,other]
    polys=[]
    for k in (0,1):
        p=[ZERO]*3
        for i,s in enumerate(fields):
            for j,t in enumerate(fields):
                for h in range(k+1):
                    p[i+j]=add(p[i+j],determinant(s[h,2],t[k-h,1]))
        polys.append(p)
    return polys

def resultant(p,q):
    c,b,a=p
    f,e,d=q
    afcd=minus(cross(a,f),cross(c,d))
    aebd=minus(cross(a,e),cross(b,d))
    bfce=minus(cross(b,f),cross(c,e))
    return minus(cross(afcd,afcd),cross(aebd,bfce))

def center_probability(n):
    q=F(1,2**{36:22,39:23}[n])
    assert (80/q)**5<n**28
    x=F(6*n**4,80)*q**6/(1-q)
    return x/(1-x)

def matched_price(prices, identity, digest):
    n, seed, hot, sweeps = identity
    price = prices[f'c{n}{hot}s{sweeps}']
    assert price.splitlines()[0].split()[:5] == ['center', *map(str, identity)]
    assert price.split()[-1] == digest
    return price


def center_error(prices, identity, digest, row_bound):
    price = matched_price(prices, identity, digest)
    assert F(float.fromhex(price.splitlines()[-1].split()[2])) > F(7, 10)
    return 2 * row_bound * center_probability(identity[0])


def main():
    data=json.loads((ROOT/'heavy_orbit_rows.json').read_text())
    prices=json.loads((ROOT/'surface_prices.json').read_text())
    for n,labels,ids,centers in [
        (36,('36c8','36h8'),[(36,16000320,0,8),(36,16000321,1,8)],False),
        (36,('36c8','36c48'),[(36,16000320,0,8),(36,17100100,0,48)],True),
        (39,('39c8','39c16'),[(39,16000322,0,8),(39,17102000,0,16)],True)]:
        rows=[]
        for key,identity in zip(labels,ids,strict=True):
            digest = data[key]['field']
            price = matched_price(prices, identity, digest)
            radius=F(0)
            if centers:
                radius = center_error(prices, identity, digest, 288*n)
                assert radius<F(1,2**100)
            rows.append(load_field(data[key],price,identity,radius))
        p,q=mass_coefficients(*rows)
        lower,upper=resultant(p,q)
        scale=10**40
        print(*labels,'resultant times 10^40 in',lower*scale//1,-(-upper*scale//1))
        assert lower>0 or upper<0,(n,float(lower),float(upper))

if __name__=='__main__':
    main()
