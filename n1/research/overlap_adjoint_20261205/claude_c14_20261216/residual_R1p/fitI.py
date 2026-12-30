# I_l rows only (Zsub = 0, all l-loop data trivial): per-ell constants; C0 from free rows of the same ell
import sys, numpy as np
R=[]
for f in sys.argv[1:]:
    for L in open(f):
        if L[0]=='#' or L.startswith('   ['): continue
        p=L.replace('|',' ').split(); R.append((f.split('/')[-1],int(p[1]),[float(x) for x in p[2:]]))
col=lambda v,j: v[j-2]
def q(v,j): return col(v,29)/(4*col(v,34)) if j=='bA' else col(v,j)
isI=lambda f: f.startswith(('intra','ir','i5'))
for j,nm in ((5,'za'),('bA','wA/4mu'),(31,'wl'),(33,'wu'),(9,'zu')):
    for l in (3,5):
        C0=max(q(v,j)/col(v,2)**4 for f,ll,v in R if f.startswith('free') and ll==l)
        out=[]
        for w,lab in ((22,'tau^2 win^2'),(21,'tau^2 win'),(20,'win')):
            c=0; arg=None
            for f,ll,v in R:
                if ll!=l or not isI(f): continue
                rest=q(v,j)-C0*col(v,2)**4
                if rest>0 and rest/col(v,w)>c: c=rest/col(v,w); arg=(f,col(v,2))
            out.append('%s %.3e %s'%(lab,c,arg))
        n=sum(1 for f,ll,v in R if ll==l and isI(f))
        print('%-6s l=%d (%d I rows) C0=%.3e | '%(nm,l,n,C0)+' | '.join(out))
print('I rows: max |zsub|/k %.1e'%max(col(v,6) for f,ll,v in R if isI(f)))
print('rms fine plaquette angle on I rows via win: max win-weight per row (W1/k): %.3f'%max(col(v,20) for f,ll,v in R if isI(f)))
