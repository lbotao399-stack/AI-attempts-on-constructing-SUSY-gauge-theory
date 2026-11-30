"""Enclose the joint Pfaffian integral and its discrepancy from two anchored single-link integrals."""
import argparse
from pathlib import Path
from flint import acb, acb_mat, arb, ctx
from paired_fibers import records, unpack
from replay_fibers import solutions


def product(a,b):
    w,x,y,z=a
    v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j+y*v+z*i-x*k,w*k+z*v+x*j-y*i)


def conjugate(q):
    return (q[0],-q[1],-q[2],-q[3])


def length(q):
    return sum(v*v for v in q).sqrt()


def normalized(q):
    r=length(q)
    return tuple(v/r for v in q)


def read_staples(path):
    result={}
    lines=iter(path.read_text().splitlines())
    for line in lines:
        tag,n,seed,hot,origin,time,*values=line.split()
        assert tag=='staple'
        old=tuple(float.fromhex(s) for s in values[:4])
        stored=tuple(float.fromhex(s) for s in values[4:])
        assert len(stored)==4
        staple=[arb(0) for _ in range(4)]
        for plane in range(3):
            for expected in ('forward','backward'):
                direction,*values=next(lines).split()
                assert direction==expected and len(values)==12
                a,b,c=[normalized(tuple(arb(float.fromhex(v)) for v in values[k:k+4])) for k in (0,4,8)]
                leaf=product(product(a,b),conjugate(c)) if direction=='forward' else product(product(conjugate(a),b),c)
                staple=[x+y for x,y in zip(staple,leaf)]
        key=tuple(map(int,(n,seed,hot,origin,time)))
        assert key not in result
        result[key]=(old,stored,staple)
    return result


def rotation(q):
    w,x,y,z=q
    return [[1-2*(y*y+z*z),2*(x*y-w*z),2*(x*z+w*y)],
            [2*(x*y+w*z),1-2*(x*x+z*z),2*(y*z-w*x)],
            [2*(x*z-w*y),2*(y*z+w*x),1-2*(x*x+y*y)]]


def update(old,new):
    a,b=rotation(old),rotation(new)
    h=acb_mat(12,12)
    for s in range(4):
        for i in range(3):
            for j in range(3):
                k,l=(j,i) if s<2 else (i,j)
                h[3*s+i,3*s+j]=a[k][l]-b[k][l]
    return h


def quadrature(old,staple,beta):
    norm=length(staple)
    assert norm>0
    mean=normalized(staple)
    z=beta*norm
    denominator=z.bessel_i(1)
    moments=[j*z.bessel_i(j)/denominator for j in range(1,6)]
    u=(arb(3)/5).sqrt()
    nodes=[]
    for k in range(1,6):
        angle=arb(k)/6
        w,s=angle.cos_pi(),angle.sin_pi()
        radial=s*sum((angle*j).sin_pi()*moments[j-1] for j in range(1,6))/3
        for v,weight in ((-u,5),(0,8),(u,5)):
            radius=(arb(1)-v*v).sqrt()
            for azimuth in range(5):
                phi=arb(2*azimuth)/5
                q=(w,s*radius*phi.cos_pi(),s*radius*phi.sin_pi(),s*v)
                nodes.append((radial*weight/90,update(old,product(q,mean))))
    assert len(nodes)==75 and sum(w for w,h in nodes).contains(1)
    return nodes


def compression(block,name):
    errors=solutions(block['bond_column_error'],12,1)
    values,=block[name]
    assert len(values)==288
    matrix=acb_mat(12,12)
    for i in range(12):
        for j in range(12):
            p=2*(12*i+j)
            radius=float(errors[j][0])
            matrix[i,j]=acb(arb(float(values[p]),radius),arb(float(values[p+1]),radius))
    return matrix


def positive_root(matrix):
    value=matrix.det()
    assert value.imag.contains(0) and value.real>0
    return value.real.sqrt()


def certify(raw,staples):
    key,_,_,_,blocks=unpack(raw)
    n,seed,hot,sweep,origin,m=key
    assert sweep==8
    nodes=[]
    for i,block in enumerate(blocks):
        site,*values=block['bond'][0]
        old,raw_staple,physical=staples[n,seed,hot,origin,int(site)%n]
        assert list(old+raw_staple)==list(map(float,values))
        nodes.append(quadrature(normalized(tuple(map(arb,old))),physical,4*arb(n).log()))
    a,b=[compression(block,'bond_local') for block in blocks]
    c,d=[compression(block,'bond_other_rows') for block in blocks]
    identity=acb_mat([[int(i==j) for i in range(12)] for j in range(12)])
    single_b=sum(w*positive_root(identity+v*b) for w,v in nodes[1])
    joint=arb(0)
    difference=arb(0)
    for w,u in nodes[0]:
        first=identity+u*a
        p=positive_root(first)
        after=b-c*first.solve(u)*d
        avg=sum(v*positive_root(identity+h*after) for v,h in nodes[1])
        joint+=w*p*avg
        difference+=w*p*(avg-single_b)
    return key,joint,difference


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('staples',type=Path)
    args=parser.parse_args()
    ctx.prec=112
    staples=read_staples(args.staples)
    results=[]
    for raw in records(args.archive):
        key,joint,difference=certify(raw,staples)
        print(*key,'joint',joint.str(10),'difference',difference.str(7),flush=True)
        results.append((key,joint,difference))
    assert len({key for key,_,_ in results})==16 and len(staples)==16 and len(results)==16
    assert all(joint>0 and abs(diff)>arb(36)/10**7 and abs(diff)<arb(457)/10**7 for _,joint,diff in results)
    for (n,seed,hot,sweep,origin,mass),joint,difference in results:
        positive=(not hot) if (n,origin)==(39,0) else bool(hot)
        assert (difference>0) if positive else (difference<0)
