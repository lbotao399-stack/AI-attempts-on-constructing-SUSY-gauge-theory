"""Independent graded coherent source test, including odd fields and AP time.

All arithmetic is exact. Grassmann coefficients are placed left of
Fock matrix units; odd coefficients anticommute with odd matrix units.
"""
import itertools
import json
import sympy as s


def multiply(a,b):
    out={}
    for i,x in a.items():
        for j,y in b.items():
            if i & j:
                continue
            sign=(-1)**sum(bin(j & ((1<<r)-1)).count("1")
                           for r in range(i.bit_length()) if i & (1<<r))
            out[i|j]=s.expand(out.get(i|j,0)+sign*x*y)
    return {i:x for i,x in out.items() if x != 0}


def add(a,b,scale=1):
    out=dict(a)
    for i,x in b.items():
        out[i]=s.expand(out.get(i,0)+scale*x)
    return {i:x for i,x in out.items() if x != 0}


def word(labels):
    out={0:1}
    for i in labels:
        out=multiply(out,{1<<i:1})
    return out


def exponential(a,nvars):
    out={0:1}
    power={0:1}
    for k in range(1,nvars+1):
        power=multiply(power,a)
        if not power:
            break
        out=add(out,power,s.Rational(1,s.factorial(k)))
    return out


def integrate(a,nvars):
    return s.expand((-1)**(nvars//2)*a.get((1<<nvars)-1,0))


def annihilators(q):
    ans=[]
    for i in range(q):
        op=s.zeros(1<<q)
        for col in range(1<<q):
            if col & (1<<i):
                op[col^(1<<i),col]=(-1)**(bin(col & ((1<<i)-1)).count("1"))
        ans.append(op)
    return ans


def local_exponent(b,a,offset=0):
    q=b.rows
    ans={}
    for i in range(q):
        for j in range(q):
            ans=add(ans,word([offset+2*i,offset+2*j+1]),-b[i,j])
            ans=add(ans,word([offset+2*i+1,offset+2*j+1]),-a[i,j]/2)
            ans=add(ans,word([offset+2*i,offset+2*j]),-a.H[i,j]/2)
    return ans


def coherent_outer(q,t):
    ans=[]
    for row in range(1<<q):
        line=[]
        ii=[i for i in range(q) if row & (1<<i)]
        for col in range(1<<q):
            jj=[j for j in range(q) if col & (1<<j)]
            p,r=len(ii),len(jj)
            sign=(-1)**(p*(p+1)//2+p*r)
            poly=word([2*i+1 for i in ii]+[2*j for j in jj])
            line.append({k:sign*s.sqrt(t)**(p+r)*v for k,v in poly.items()})
        ans.append(line)
    return ans


def local_source_maps(b,a,t):
    q=b.rows
    weight=exponential(local_exponent(b,a),2*q)
    outer=coherent_outer(q,t)
    maps={}
    for mask in range(1<<(2*q)):
        wp=multiply(weight,{mask:1})
        maps[mask]=s.Matrix([[integrate(multiply(wp,outer[i][j]),2*q)
                             for j in range(1<<q)] for i in range(1<<q)])
    return maps


def verify_single_slice(b,a,t):
    q=b.rows
    maps=local_source_maps(b,a,t)
    c=annihilators(q)
    for mask,actual in maps.items():
        ps=[i for i in range(q) if mask & (1<<(2*i+1))]
        bs=[i for i in range(q) if mask & (1<<(2*i))]
        reorder=word([2*i+1 for i in ps]+[2*i for i in bs]).get(mask,0)
        expected=maps[0]
        left=s.eye(1<<q)
        right=s.eye(1<<q)
        for i in ps:
            left=left*c[i]
        for i in bs:
            right=right*c[i].H
        expected=s.sqrt(t)**(-len(ps)-len(bs))*reorder*left*expected*right
        assert s.simplify(actual-expected)==s.zeros(1<<q), (q,mask,actual,expected)
    return maps


def verify_antiperiodic(slices,t):
    q=slices[0][0].rows
    nt=len(slices)
    nvars=2*q*nt
    exponent={}
    maps=[]
    for j,(b,a) in enumerate(slices):
        exponent=add(exponent,local_exponent(b,a,2*q*j))
        maps.append(verify_single_slice(b,a,t))
    for j in range(nt):
        nxt=(j+1)%nt
        sign=1 if j+1<nt else -1
        for i in range(q):
            exponent=add(exponent,word([2*q*j+2*i,2*q*nxt+2*i+1]),sign*t)
    weight=exponential(exponent,nvars)
    checked=0
    for mask in range(1<<nvars):
        direct=integrate(multiply(weight,{mask:1}),nvars)
        product=s.eye(1<<q)
        for j in range(nt):
            local=(mask>>(2*q*j)) & ((1<<(2*q))-1)
            product=product*maps[j][local]
        assert s.simplify(direct-s.trace(product))==0,(q,nt,mask,direct,s.trace(product))
        checked+=1
    return {"complex_modes_per_slice":q,"time_slices":nt,"all_monomials_checked":checked}


def main():
    t=s.Rational(1,4)
    one=verify_single_slice(s.Matrix([[2]]),s.zeros(1),t)
    assert one[1]==s.Matrix([[0,0],[s.Rational(1,2),0]])
    assert one[2]==s.Matrix([[0,s.Rational(1,2)],[0,0]])
    q1=[(s.Matrix([[b]]),s.zeros(1)) for b in [2,3,5]]
    q2=[
        (s.Matrix([[2,s.I/3],[-s.I/3,3]]),s.Matrix([[0,(1+s.I)/5],[-(1+s.I)/5,0]])),
        (s.Matrix([[3,s.Rational(1,4)],[s.Rational(1,4),4]]),s.Matrix([[0,(2-s.I)/7],[-(2-s.I)/7,0]])),
    ]
    results=[verify_antiperiodic(q1,t),verify_antiperiodic(q2,t)]
    print(json.dumps({"one_mode_bar_sign":"positive creation map",
                     "one_mode_psi_sign":"positive annihilation map",
                     "antiperiodic_results":results,
                     "passed":True},indent=2))


if __name__=="__main__":
    main()
