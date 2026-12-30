# per-ell fits (arithmetic on r1p.py outputs): rest = q - C0 tau^4 over a single weight column
import sys, numpy as np
exec(open(__file__.replace('fitl.py','fit.py')).read().split("nI=lambda")[0].split("print('rows")[0])
def q(v,j):
    if j=='bA': return col(v,29)/(4*col(v,34))
    return col(v,j)
def C0l(j,l): return max(q(v,j)/col(v,2)**4 for f,ll,v in R if f.startswith('free') and ll==l)
for j,nm in ((5,'za'),('bA','wA/4mu'),(31,'wl'),(33,'wu')):
    for l in (3,5):
        C0=C0l(j,l); out=[]
        for w,lab in ((20,'win rhobar'),(18,'Fg'),(23,'Wbar^a2 rhobar'),(21,'tau^2 win rhobar')):
            c=0
            for f,ll,v in R:
                if ll!=l or f.startswith('free') or f.startswith('intra') or f.startswith('ir'): continue
                rest=q(v,j)-C0*col(v,2)**4
                if rest>0 and col(v,w)>0: c=max(c,rest/col(v,w))
            out.append('%s %.3e'%(lab,c))
        print('%-7s l=%d C0=%.3e (non-I rows) | '%(nm,l,C0)+' | '.join(out))
