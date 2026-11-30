"""Replay simultaneous-link Ward bounds from blocks of the compressed inverse."""
import argparse
from collections import defaultdict
from fractions import Fraction
import lzma
from pathlib import Path

from replay_bond import sqrt_upper
from replay_fibers import by_tag, solutions
from replay_orbits import coefficients, exact_bounds


def sites(n,seed):
    space=seed % n**3
    places=[space]
    for stride in (1,n,n*n):
        index=space//stride % n
        places.append(space+((index+n//2)%n-index)*stride)
    return [p*n+t for p in places for t in range(2,n-1,2) if t<n//3-2 or t>n//3+1]


def read(path):
    fields=defaultdict(dict)
    digests={}
    for block in lzma.decompress(path.read_bytes()).decode().split('column ')[1:]:
        header,*parts=block.split('field ')
        index,digest=header.split()
        index=int(index)
        assert len(parts)==2 and len(bytes.fromhex(digest))==32
        for sign,raw in zip((1,-1),parts):
            field,*rows=raw.splitlines()
            n,seed,hot,sweep,m,beta=field.split()
            n,seed,hot,sweep=map(int,(n,seed,hot,sweep))
            key=(n,seed,hot,sweep)
            assert digests.setdefault(key,digest)==digest and hot in (0,1)
            assert float(m)==sign/2592
            order=sites(n,seed)
            site=order[index]
            tags=by_tag(rows)
            assert tags['time_origin']==[['0']] and int(tags['bond'][0][0])==site
            (gap,),=tags['spatial_gap']
            h=Fraction(float.fromhex(gap))+Fraction(sign,2592)
            assert h>0
            diag={}
            for col,target,upper in tags['column_block']:
                target=int(target)
                assert int(col)==site and target not in diag
                diag[target]=Fraction(float.fromhex(upper))
            assert set(diag)==set(order) and all(v>=0 for v in diag.values())
            errors=solutions(tags['bond_column_error'],12,1)
            e=sqrt_upper(sum(v*v for (v,) in errors.values()))
            src_res=solutions(tags['cert_residual'],4,1)
            flat,=tags['bond_source']
            assert len(flat)==96
            src=[]
            for spin in range(4):
                values=[Fraction(float(flat[8*i+2*spin+j])) for i in range(12) for j in (0,1)]
                src.append(sqrt_upper(sum(v*v for v in values))+src_res[spin][0]/h)
            upper=solutions(tags['bond_sink_upper'],12,12)
            sink=[sqrt_upper(sum(v[k]**2 for v in upper.values()))+12*sqrt_upper(Fraction(n**3))*e for k in range(12)]
            g=fields[key+(sign,)]
            assert site not in g
            g[site]=(diag,e,src,sink,exact_bounds(rows),h)
    return fields


def up_dyadic(x):
    scale=1<<90
    return Fraction(-(-x.numerator*scale//x.denominator),scale)


def enclose(columns,selected):
    # Nonnegative matrix of certified block norms, doubled for the hopping change.
    u=[[2*up_dyadic(columns[j][0][i]+columns[j][1]) for j in selected] for i in selected]
    q=max(map(sum,u))
    if q>=1:
        raise ValueError(f'Block norm test exceeds one on {len(selected)} selected bonds')
    # Independent solves at the same exact binary field enclose the same anchor.
    fixed=[]
    for ch in range(3):
        row=[(min if k%2 else max)(columns[j][4][ch][k] for j in selected) for k in range(4)]
        assert row[0]<=row[1] and row[2]<=row[3]
        fixed.append(row)
    radii=[0,0,0]
    for spin in range(4):
        rhs=[2*up_dyadic(columns[j][2][spin]) for j in selected]
        v=rhs[:]
        for _ in range(8):
            v=[base+up_dyadic(sum(a*b for a,b in zip(row,v))) for base,row in zip(rhs,u)]
        # v contains powers up to order eight; a constant tail supersolution suffices.
        extra=max(rhs)*q**9/(1-q)
        for ch in range(3):
            radii[ch]+=sum((x+extra)*columns[j][3][4*ch+spin] for x,j in zip(v,selected))
    return q,[tuple(x+(-r if i%2==0 else r) for i,x in enumerate(row)) for r,row in zip(radii,fixed)]


def replay(path,lines):
    groups=defaultdict(dict)
    for (n,seed,hot,sweep,sign),cols in sorted(read(path).items()):
        order=sites(n,seed)
        selected=order[:len(order)//4*lines]
        if not set(selected)<=cols.keys():
            print(n,hot,sign,'pending',len(set(selected)-cols.keys()))
            continue
        q,bounds=enclose(cols,selected)
        groups[n,sweep,sign][hot]=bounds
        print(n,hot,sign,len(selected),'row norm upper in thousandths',-(-1000*q//1))
    for (n,sweep,sign),g in sorted(groups.items()):
        if set(g)!={0,1}:continue
        for channel in (0,2):
            p=coefficients(g[0],g[1],channel)
            print(n,sweep,sign,channel,'coefficients in 1e-18 units',[(x*10**18//1,-(-y*10**18//1)) for x,y in p])
    return groups


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('--lines',type=int,choices=range(1,5),default=4)
    args=parser.parse_args()
    replay(args.archive,args.lines)
