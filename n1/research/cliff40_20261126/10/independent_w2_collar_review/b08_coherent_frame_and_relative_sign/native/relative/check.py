from fractions import Fraction as F
from copy import deepcopy
from json import dumps

def gate(p):
    keys = ('law','scale','mass','beta0')
    a,b = p['plus'],p['minus']
    if p['sign'] not in (-1,1) or any(not a[k] or a[k]!=b[k] for k in keys):
        raise ValueError('mismatched or per-side normalized original input')
    if p['measure']!='full-original-double-Haar' or any(row['normalization']!='common-positive-raw-scale' for row in (a,b)):
        raise ValueError('fixture/normalized sides are not original masses')
    if p['sign']==-1:a,b=b,a
    n=p['N']; delta=F(p['delta_beta']); W=24*n**4
    if n<6 or n%3 or F(a['beta0'])<=0 or F(a['beta0'])+delta<=0:raise ValueError('invalid native parameter')
    A,B=[list(map(F,z['J'])) for z in (a,b)]
    X,Y=[list(map(F,z['M'])) for z in (a,b)]
    for j,k in ((A,X),(B,Y)):
        if not 0<=j[0]<=j[1] or not 0<=k[0]<=k[1]<=W*j[1]:raise ValueError('invalid action moments')
    if A[0]<=B[1]:return ('abstain',None)
    if B[1]==0:return ('pass',None)
    eps=(A[0]-B[1])/(A[0]+B[1])
    L=2*sum(eps**(2*k+1)/F(2*k+1) for k in range(7))
    coarse=L-W*abs(delta)
    if B[0]>0:
        D=(X[0]/A[1]-Y[1]/B[0],X[1]/A[0]-Y[0]/B[1])
        curved=L-max(delta*x for x in D)-F(W**2,8)*delta**2
        lower=max(coarse,curved)
    else:lower=coarse
    return ('pass' if lower>0 else 'abstain',str(lower))

def run():
    def row(j,m):
        return dict(law='synthetic-arithmetic-only',scale='common-fixture-scale',mass='0',beta0='14',
                    normalization='common-positive-raw-scale',J=[j,j],M=[m,m])
    def example(a,b,sign,delta):
        return {'N':36,'delta_beta':delta,'plus':a,'minus':b,'sign':sign,'measure':'full-original-double-Haar'}
    w=24*36**4
    p=example(row(101,505),row(99,495),1,F(39,100*w))
    assert gate(p)[0]=='pass' # Means match; radius exceeds the crude radius.
    n=example(row(99,495),row(101,505),-1,F(-39,100*w))
    assert gate(n)[0]=='pass'
    assert gate(example(row(101,505),row(99,495),1,F(41,100*w)))[0]=='abstain'
    assert gate(example(row(100,500),row(100,500),1,0))[0]=='abstain'
    assert gate(example(row(100,500),row(0,0),1,1))[0]=='pass'
    # Higher-action positive mass is penalized by beta increasing, not decreasing.
    hot=row(101,101*w);cold=row(99,0)
    assert gate(example(hot,cold,1,F(3,100*w)))[0]=='abstain'
    assert gate(example(hot,cold,1,F(-3,100*w)))[0]=='pass'
    for key,value in [('scale','separate-side-rescale'),('normalization','independently-normalized'),('beta0','15')]:
        x=deepcopy(p);x['minus'][key]=value
        try:gate(x)
        except ValueError:pass
        else:raise AssertionError('invalid input accepted')
    print(dumps(dict(scope='synthetic receiver self-test only',passing_signs=[1,-1],cancel_abstain=True,
                     zero_opponent_pass=True,action_sign_checked=True,overwidth_abstain=True,illegal_side_normalizations_rejected=True,
                     N36_action_range=w),sort_keys=True))
if __name__=='__main__':run()
