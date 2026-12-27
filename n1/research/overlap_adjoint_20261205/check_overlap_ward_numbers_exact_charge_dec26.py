"""Exact charged-sector image inclusion audit for #938 (research-only).

Run: OPENBLAS_NUM_THREADS=1 python3 -I -B exact_ward_charge.py DONOR.py +4
or -4. Donor must be the exact Git blob below. This is a finite algebraic
supplement, not an audit of analytic hypotheses or the neutral sector.

The input basis dimensions (40,169,5,10) come from the independent
integer-character/Koszul audit. Planar contractions and derivative
assignments span; a nonzero evaluated minor mod p proves rational
independence, and the dimension count proves completeness. Each
tested coefficient uses precisely one source variation or CLOSE
registration; clearing the common denominator by 12 therefore
multiplies the entire evaluation by 12, not a variable factor.

All evaluated tensors are integers. Checked int64 einsum optionally
uses exact binary64 arithmetic only when a conservative absolute
sum-of-products bound proves every intermediate integer <=2^53-1.
This is not a floating-rank or approximate equality check. The
remaining contractions run as checked int64. R and annihilator N
are calculated over Q, and exact fraction-free RREF verifies that
every padded [N,0] row belongs to the rational rowspace of finite
consistency samples. This directly gives the required inclusion
without needing a rational rank upper bound for the full sample
matrix or for B. Finite evaluations are necessary conditions on
a polynomial identity, which is sufficient in this direction.
"""
import sys
from hashlib import sha1
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
data=Path(sys.argv[1]).read_bytes()
assert sha1(b"blob %d\0"%len(data)+data).hexdigest()=="82ae13a7e521ce9ca34fec4b87de5ffbbdc65f8a"
source=data.decode("utf8")
source=source[:source.index("def rank_of")]
source=source[:source.index("class Local:")]
source=source.replace("complex)","np.int64)").replace("complex,","np.int64,")
source=source.replace("return RNG.normal(size=shape) + 1j * RNG.normal(size=shape)","return RNG.integers(-3, 4, size=shape, dtype=np.int64)")
source=source.replace("float(Fraction(v))","scaled12(v)")
source=source.replace("c = np.zeros((len(iu), len(iv)))","c = np.zeros((len(iu), len(iv)), dtype=np.int64)")
source=source.replace("np.eye(1), E2","np.eye(1, dtype=np.int64), E2")
source=source.replace("((s + s.transpose(0, 2, 1, 4, 3)) / 2)","(s + s.transpose(0, 2, 1, 4, 3))")
source=source.replace("out + v","safeadd(out,v)").replace("new[both] + v","safeadd(new[both],v)").replace("field[marks] + v","safeadd(field[marks],v)").replace("new[marks] + t","safeadd(new[marks],t)")
source=source.replace("S, MOVED, CLOSE = Rule(SOURCE), Rule(MOVE), Rule(ETA)\nDV, DC, DM = Rule(D_VECTOR), Rule(D_CHIRAL), Rule(D_MASS)","S, CLOSE = Rule(SOURCE), Rule(ETA)")
i,j=source.index("# ---- 1. the table"),source.index("# ---- 3. the numbers")
source=source[:i]+source[j:]
guard=r'''def safeadd(a,b):
    assert maxabs(a)+maxabs(b) < 2**63
    return a+b

def maxabs(a):
    return int(np.abs(a).max(initial=0))

_real_einsum=np.einsum
def checked_einsum(pattern,*arr,**kwargs):
    dims={}
    inp,out=pattern.split("->")
    for labs,x in zip(inp.split(","),arr,strict=True):
        assert x.dtype==np.int64,(pattern,x.dtype)
        for lab,d in zip(labs,x.shape,strict=True):
            if lab in dims: assert dims[lab]==d
            dims[lab]=d
    bound=1
    for x in arr:bound*=max(1,maxabs(x))
    for lab,d in dims.items():
        if lab not in out:bound*=d
    assert bound<2**63,(pattern,bound)
    if bound<2**53 and all(maxabs(x)<2**53 for x in arr):
        out=_real_einsum(pattern,*(x.astype(np.float64) for x in arr),**kwargs)
        integer=out.astype(np.int64)
        assert (out==integer).all()
        return integer
    return _real_einsum(pattern,*arr,**kwargs)
np.einsum=checked_einsum


def scaled12(v):
    q=12*Fraction(v)
    assert q.denominator==1
    return q.numerator
'''
source=source.replace("def check(value, text):",guard+"\ndef check(value, text):")
exec(compile(source,"<exact integer donor transform>","exec"),globals())

# The counterterm image really lies in the declared invariant space:
# all SOURCE monomials have the output weight/charge/parity, and output T
# is a symmetric vector tensor. Planar epsilon contractions are equivariant.
for head,terms in rows(SOURCE):
    out,expr=head.split("<")
    fields=tuple((z[-1],len(z)-1) for z in expr.split())
    assert sum(WEIGHT[z]+d for z,d in fields)==WEIGHT[out],head
    assert sum(CHARGE[z] for z,d in fields)==CHARGE[out],head
    assert sum(z in ODD for z,d in fields)%2==int(out in ODD),head
for out,word,c in S.items:
    if out=="T":
        t=c.reshape(c.shape[0],c.shape[1],2,2,2,2)
        assert np.array_equal(t,t.transpose(0,1,3,2,5,4)),word.text

from sympy import Matrix, ZZ, QQ
from sympy.polys.matrices import DomainMatrix
P=1000033

def pivots(m):
    m=np.array(m, dtype=np.int64)%P
    rows,cols=m.shape
    r=0; cp=[]; rp=[]; ix=list(range(rows))
    for c in range(cols):
        z=np.nonzero(m[r:,c])[0]
        if not len(z): continue
        i=r+z[0]
        m[[r,i]]=m[[i,r]];ix[r],ix[i]=ix[i],ix[r]
        m[r]=(m[r]*pow(int(m[r,c]),-1,P))%P
        m[r+1:]=(m[r+1:]-m[r+1:,c,None]*m[r])%P
        cp.append(c);rp.append(ix[r]);r+=1
        if r==rows:break
    return cp,rp

class LocalExact:
    def __init__(self,heads,weight,charge):
        self.groups=[]
        for head in heads:
            for names,k in contents(weight,charge,head):
                fields=head+names
                if len(fields)<2: continue
                word_dict={}
                for d in spread(k,len(fields)-1):
                    word=Word(' '.join('d'*i+f for i,f in zip(d+(0,),fields)))
                    word_dict.setdefault(tuple(sorted(zip(fields,d+(0,)))),word)
                words=[z for z in word_dict.values() if z.size]
                if words:
                    ncols=sum(z.size for z in words)
                    n=max(8,min(ncols*2,16))
                    a=[];old=-1;stall=0
                    while True:
                        frame=Frame(fields,n)
                        a.append(self.stack(words,frame,fill(fields,n)))
                        v=np.concatenate(a)
                        cp,rp=pivots(v)
                        if len(cp)==old:stall+=1
                        else:old=len(cp);stall=0
                        if stall>=2 or len(cp)==ncols:break
                        n=min(16,n*2)
                    if cp:
                        self.groups.append((words,cp))
                        print('basis',fields,k,ncols,len(cp),flush=True)
        self.size=sum(len(cp) for _,cp in self.groups)
    @staticmethod
    def stack(words,frame,config,cache=None):
        if cache is None:cache={}
        return np.concatenate([z.values(frame,config,frame.full,cache) for z in words],1)
    def __call__(self,frame,config):
        cache={}
        if int(sys.argv[-1])>0:
            return np.concatenate([np.zeros((frame.n,0),np.int64)]+[self.stack(words,frame,config,cache)[:,cp]for words,cp in self.groups],1)
        out=[]
        for words,cp in self.groups:
            offset=0
            for word in words:
                local=[x-offset for x in cp if offset<=x<offset+word.size]
                offset+=word.size
                if not local:continue
                t=word.multiply(frame,config,frame.full,cache).get(frame.full)
                if t is None:
                    out.append(np.zeros((frame.n,len(local)),np.int64));continue
                down=len(matchings(word.down))
                ui=sorted(set(x//down for x in local));di=sorted(set(x%down for x in local))
                vals=np.einsum('iu,nuv,jv->nij',invariants(word.up)[ui],t,invariants(word.down)[di],optimize=True)
                out.append(np.array([vals[:,ui.index(x//down),di.index(x%down)]for x in local]).T)
        return np.concatenate([np.zeros((frame.n,0),np.int64)]+out,1)


from math import lcm
def sources_of(waves):return {k:v for k,v in waves.items() if k in 'JKRfg'}

def matrix_rows(heads,weight,charge,build,repeat=8):
    out=[]
    for head in heads:
        for names,_ in contents(weight,charge,head):
            marks=head+names
            if len(marks)<2:continue
            for j in range(repeat):
                frame=Frame(marks,8)
                a=build(frame,fill(marks,8),head)
                assert a.dtype==np.int64
                out.append(a[np.any(a,axis=1)])
            print('rows',marks,sum(len(x)for x in out),flush=True)
    return np.concatenate(out)

def check_q(charge):
    weight=2;one=[('e',),('E',)]
    a0,a1=LocalExact(one,2,charge),LocalExact([h+('T',)for h in one],2,charge)
    u0,u1=LocalExact([()],2,charge),LocalExact([('T',)],2,charge)
    print('dimensions',a0.size,a1.size,u0.size,u1.size,flush=True)
    assert (a0.size,a1.size,u0.size,u1.size)==(40,169,5,10)
    # A single nonzero modulo-p evaluation minor per basis proves independence over Q.
    # The independent character count bounds the exact dimension, hence these are bases.
    size=a0.size
    def renormalize(frame,waves,head):
        moved=total(sources_of(waves),S(frame,waves))
        return np.concatenate([a0(frame,waves),u0(frame,moved),u1(frame,moved)],1)
    v=matrix_rows(one,2,charge,renormalize,repeat=5)
    pv,_=pivots(v[:,:size].T)
    assert len(pv)==size
    vm=Matrix(v[pv,:size].tolist());vr=Matrix(v[pv,size:].tolist())
    R=vm.inv()*vr
    assert Matrix(v[:,:size].tolist())*R == Matrix(v[:,size:].tolist())
    assert R.rank()==15
    N=R.T.nullspace()
    print('R exact rank, left annihilator',R.rank(),len(N),flush=True)
    def consistency(frame,waves,head):
        src,other=sources_of(waves),{'u':'e','U':'E'}
        e1={k:v for k,v in waves.items() if k in 'eE'}
        e2={other[k]:v for k,v in waves.items() if k in other}
        c1={**total(src,S(frame,{**src,**e1})),**e2}
        c2={**total(src,S(frame,{**src,**e2})),**e1}
        new=CLOSE(frame,waves)
        eta={k:v for k,v in new.items() if k in 'eE'}
        p,q=(np.concatenate([a0(frame,c),a1(frame,c)],1)for c in(c1,c2))
        r=np.concatenate([a0(frame,{**src,**eta}),np.zeros((frame.n,a1.size),np.int64)],1)
        assert maxabs(p)+maxabs(q)+maxabs(r)<2**63
        return p-q-r
    c=matrix_rows([('e','u'),('e','U'),('E','U')],2,charge,consistency)
    pc,_=pivots(c.T)
    print('C selected rows',len(pc),'of',len(c),flush=True)
    C=c[pc]
    dm=DomainMatrix.from_list_sympy(*C.shape,C.tolist()).convert_to(ZZ)
    red,den,piv=dm.rref_den(method='FF')
    print('exact rref',len(piv),'den bits',int(den).bit_length(),flush=True)
    assert len(piv)==len(pc)
    nr=red.to_list()
    for n in N:
        v=list(n)+[0]*a1.size
        scale=lcm(*(int(x.q) for x in n));v=[int(x*scale) for x in v]
        for j,x in enumerate(v):
            assert int(den)*x==sum(v[k]*int(nr[i][j]) for i,k in enumerate(piv)),(charge,j)
    print('PASS exact inclusion for charge',charge,flush=True)
    return R,C

if __name__=='__main__':
    import sys
    check_q(int(sys.argv[2]))
