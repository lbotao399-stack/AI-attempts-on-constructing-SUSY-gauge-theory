"""Independently enclose native loop sums using only integer quaternion arithmetic."""
from fractions import Fraction as F
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from hopping_loops import plan

HERE=Path(__file__).resolve().parent


def quaternion_product(a,b):
    r,i,j,k=a
    s,x,y,z=b
    return r*s-i*x-j*y-k*z,r*x+i*s+j*z-k*y,r*y+j*s+k*x-i*z,r*z+k*s+i*y-j*x


def integer_ray(components):
    parts=[v.as_integer_ratio() for v in components]
    power=max(den for _,den in parts)
    return tuple(num*(power//den) for num,den in parts)


def compare(exe,root):
    side=9
    words=plan(4)+plan(6)
    path=root/'plan'
    path.write_text(''.join(''.join(map(str,word))+' '+str(w.numerator)+'\n' for word,w in words))
    out=subprocess.check_output([str(exe),str(side),'3329','1','0',str(path),str(root/'links')],text=True)
    rows=out.splitlines()
    tag,n,_,_,_,g=rows.pop(0).split()
    assert (tag,int(n))==('moments',side) and F(float.fromhex(g))>0
    raw=(root/'links').read_bytes()
    links=[integer_ray(v) for v in struct.iter_unpack('=4d',raw)]
    steps=[]
    for site in range(side**4):
        edges=[]
        for mu in range(4):
            stride=side**mu
            index=(site//stride)%side
            for direction in (1,-1):
                other=site+(((index+direction)%side)-index)*stride
                q=links[4*(site if direction==1 else other)+mu]
                edges.append((other,q if direction==1 else (q[0],-q[1],-q[2],-q[3])))
        steps.append(edges)
    # Every degree-four type and a deterministic sample containing both
    # spin multiplicities of the degree-six types exercise noncommuting fields.
    selected=set(range(6)) | set(range(6,len(words),11))
    seen=set()
    for index,(row,(word,weight)) in enumerate(zip(rows,words,strict=True)):
        text,mult,total=row.split()
        assert tuple(map(int,text))==word and int(mult)==weight
        if index not in selected:
            continue
        lower=0
        for x in range(side**4):
            q=(1,0,0,0)
            at=x
            for d in word:
                at,u=steps[at][d]
                q=quaternion_product(q,u)
            assert at==x
            norm=sum(v*v for v in q)
            lower+=(4*q[0]*q[0]-norm)*2**34//norm
        native=F(int(total),2**30)
        lower=F(lower,2**34)
        assert native-F(side**4,2**27)<=lower<=lower+F(side**4,2**34)<=native+F(side**4,2**27)
        seen.add(weight)
    assert seen=={-3,-4,-6}
    print('Exact integer products enclose all selected native sums, including both sixth-order weights.')


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        exe=root/'moments'
        subprocess.run([os.environ.get('CXX','c++'),'-O2','-std=c++17','-fno-fast-math',
                        '-ffp-contract=off',str(HERE/'hopping_moments.cpp'),'-o',str(exe)],check=True)
        compare(exe,root)
