"""Fixed physical-coordinate Gaussian score and hard selector checks."""
import sympy as S
import math
from scipy.integrate import quad
import numpy as np

b=S.symbols('beta',positive=True)
a,m,c=S.symbols('a m c',real=True,positive=True)
p=S.sqrt(b/(2*S.pi*c))*S.exp(-b*(a-m)**2/(2*c))
score=(1-b*(a-m)**2/c)/2
assert S.simplify(b*S.diff(p,b)-score*p)==0
d,t=S.symbols('d t',positive=True)
M=S.exp(d*t/2)*(1+t)**(-d/2)
assert S.simplify(S.diff(M,t).subs(t,0))==0
assert S.simplify(S.diff(M,t,2).subs(t,0)-d/2)==0
# Hard region a>threshold, independent of beta in physical coordinates.
for beta in (0.7,1.2,3.0,11.0):
    mu=.4; cov=.9; th=.25
    def density(x): return math.sqrt(beta/(2*math.pi*cov))*math.exp(-beta*(x-mu)**2/(2*cov))
    observed=quad(lambda x:density(x)*(1-beta*(x-mu)**2/cov)/2,th,np.inf,epsabs=1e-12)[0]
    w=(th-mu)*math.sqrt(beta/cov)
    expected=-w*math.exp(-w*w/2)/(2*math.sqrt(2*math.pi))
    assert abs(observed-expected)<1e-11
rng=np.random.default_rng(901)
T=rng.normal(size=(5,5)); C=T@T.T+np.eye(5)
I=np.array([0,2,4]); CI=C[np.ix_(I,I)]
# CI agrees with true marginal; not inverse principal precision
assert np.max(np.abs(CI-np.linalg.inv(np.linalg.inv(C)[np.ix_(I,I)])))>.01
beta=2.3; d=len(I); raw=rng.multivariate_normal(np.zeros(d),CI/beta,size=250000)
scores=(d-beta*np.einsum('bi,ij,bj->b',raw,np.linalg.inv(CI),raw))/2
assert abs(scores.mean())<.012
assert abs(scores.var()-d/2)<.025
print('PASS exact beta score and moments, 4 hard-threshold derivatives, correlated true marginal check')
