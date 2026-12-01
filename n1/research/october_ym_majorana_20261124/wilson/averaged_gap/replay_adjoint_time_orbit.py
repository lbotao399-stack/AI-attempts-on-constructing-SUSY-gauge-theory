"""Recover every time origin at the three Ward lags from oriented interval rows."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import importlib.util
import hashlib
import lzma

base=Path(__file__).resolve().parent
folder=base
spec=importlib.util.spec_from_file_location('certified_planes',folder/'check_folded_plane_pilots.py')
helpers=importlib.util.module_from_spec(spec)
spec.loader.exec_module(helpers)
number,add,scale,subtract=helpers.number,helpers.add,helpers.scale,helpers.subtract

def intersection(left,right):
    if left is None:return right
    if right is None:return left
    result=max(left[0],right[0]),min(left[1],right[1])
    assert result[0]<=result[1]
    return result

def load(file):
    packed=file.read_bytes()
    assert hashlib.sha256(packed).hexdigest()=='d3b48e78d2a012382c95ac455ba7d98fffa9304deee722bb5f96f34fbf02ff7f'
    result={}
    for record in lzma.decompress(packed).decode('ascii').split('running_field ')[1:]:
        header,*lines=record.splitlines()
        n,seed,hot,sweeps,origin,lo,hi,gap=header.split()
        n,seed,hot,sweeps,origin=map(int,(n,seed,hot,sweeps,origin))
        assert n==48 and hot in (0,1) and seed==30004800+hot and sweeps==48 and 0<=origin<=32
        sign=1 if number(lo)>0 else -1
        assert number(lo)<=Fraction(sign,2592)<=number(hi) and number(gap)>Fraction(1,2592)
        rows,planes={},{}
        for line in lines:
            fields=line.split()
            if fields[0]=='cert_row':
                channel=int(fields[1])
                assert channel not in rows
                rows[channel]=tuple(map(number,fields[2:]))
            if fields[0]!='cert_plane_gram':continue
            _,_,u,s,x,y,*bounds=fields
            key=int(u),int(s),x,y
            assert key not in planes
            a,b,c,d=map(number,bounds)
            assert a<=b and c<=0<=d
            planes[key]=(a,b),(c,d)
        assert set(planes)==set(product((-1,0,1,15,16,17),(-1,1),'EB','EB'))
        helpers.check_rows({key:value[0] for key,value in planes.items()},rows)
        assert (hot,sign,origin) not in result
        result[hot,sign,origin]=planes
    assert set(result)==set(product((0,1),(-1,1),range(33)))
    return result

def average(data,hot,sign):
    means={}
    overlaps=0
    for shift,spin,x,y in product((-1,0,1),(-1,1),'EB','EB'):
        boxes=[]
        for origin in range(48):
            sink=(origin+16+shift)%48
            direct=data.get((hot,sign,origin),{}).get((shift,spin,x,y))
            reverse=data.get((hot,sign,sink),{}).get((16-shift,-spin,y,x))
            assert direct is not None or reverse is not None
            overlaps+=int(direct is not None and reverse is not None)
            if direct is not None and reverse is not None:
                intersection(direct[1],scale(reverse[1],-1))
            boxes.append(intersection(direct[0] if direct else None,
                                      reverse[0] if reverse else None))
        means[shift,spin,x,y]=scale(add(*boxes),Fraction(1,48))
    return means,overlaps

def mul(a,b):
    q=[x*y for x,y in product(a,b)]
    return min(q),max(q)

def ward(planes):
    p,a,z={},{},{}
    for spin in (-1,1):
        def read(shift,letters):
            return add(*(planes[shift,spin,left,right] for left,right in product(letters,'EB')))
        p[spin]=read(0,'EB')
        a[spin]=scale(subtract(read(-1,'EB'),read(1,'EB')),Fraction(1,2))
        z[spin]=scale(subtract(read(-1,'E'),read(1,'E')),Fraction(1,2))
    return subtract(mul(a[1],z[-1]),mul(z[1],a[-1])),add(mul(p[1],z[-1]),mul(z[1],p[-1]))

def blend(cold,hot,w):
    return {k:add(scale(cold[k],1-w),scale(hot[k],w)) for k in cold}

def main():
    data=load(base/'ward_adjoint48.xz')
    samples={}
    for sign in (-1,1):
        for hot in (0,1):
            means,overlaps=average(data,hot,sign)
            assert overlaps==432
            samples[sign,hot]=means
            bound={(-1,0):3664,(-1,1):2278,(1,0):3596,(1,1):2240}[sign,hot]
            assert means[1,1,'E','E'][1]*10**12 < -bound

    def products(sign,weight):
        return tuple(scale(x,2) for x in ward(blend(samples[sign,0],samples[sign,1],weight)))

    def difference(weight):
        return subtract(products(-1,weight)[0],products(1,weight)[0])

    for i in range(64):
        left,mid,right=(difference(Fraction(2*i+j,128)) for j in range(3))
        middle=subtract(scale(mid,2),scale(add(left,right),Fraction(1,2)))
        assert min(left[0],middle[0],right[0])*10**19>53
    for sign in (-1,1):
        for weight,sgn in [(0,1),(Fraction(18,100),-1),(Fraction(1,2),-1),(1,1)]:
            assert scale(products(sign,weight)[0],sgn)[0]>0
        for weight,sgn in [(0,1),(Fraction(18,100),1),(Fraction(20,100),-1),(1,-1)]:
            assert scale(products(sign,weight)[1],sgn)[0]>0
        assert products(sign,Fraction(20,100))[0][1]<0
    weight=Fraction(33,200)
    for sign,ranges in [(-1,((67,80),(6126,6141))),(1,((-63,-49),(5812,5826)))]:
        for measured,(lo,hi) in zip(products(sign,weight),ranges):
            assert lo<=measured[0]*10**19<=measured[1]*10**19<=hi
    print('132 field-mass-origin records; 1728 complex overlaps; 4608 central entries')
    print('48-site mean: plus electric lag 17 below -2240 / 10^12 on both fields and masses')
    print('64 exact quadratic cells: common-weight lower-minus-upper numerator > 53 / 10^19')

if __name__=='__main__':
    main()
