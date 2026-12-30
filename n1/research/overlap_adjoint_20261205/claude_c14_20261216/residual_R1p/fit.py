# arithmetic on r1p.py outputs. columns (after removing '|'): 2 tau, 3 k, 4 zz, 5 za, 6 zsub, 7 zsuba, 8 zl, 9 zu (all /k),
# 13 sumLHS/k, 14 RHS_L'/k, 15 maxratio, 16 mu, 17 min mu', 18 Fg, 19 tau^2 Fg, 20 W1, 21 tau^2 W1, 22 tau^2 W2, 23 Wb2, 24 Wbmax2, 25 vr (all /k), 26 dec, 27 inv
import sys, numpy as np
R=[]
for f in sys.argv[1:]:
    for L in open(f):
        if L[0]=='#' or L.startswith('   ['): continue
        p=L.replace('|',' ').split(); R.append((f.split('/')[-1],int(p[1]),[float(x) for x in p[2:]]))
def col(v,j): return v[j-2]
I=lambda f: f.startswith('intra') or f.startswith('ir')
print('rows %d (intra %d); max dec_res %.1e; max inv_res %.1e; max Prop L\' ratio (per offset) %.3f; min mu %.3f, min mu\' %.3f'%(
    len(R),sum(I(f) for f,l,v in R),max(col(v,26) for f,l,v in R),max(col(v,27) for f,l,v in R),max(col(v,15) for f,l,v in R),
    min(col(v,16) for f,l,v in R),min(col(v,17) for f,l,v in R)))
print('max ||Zsub Pi||^2 / sum_a LHS_a = %.3f ; max sum_a LHS_a / RHS_L\' = %.3f'%(max(col(v,6)/col(v,13) for f,l,v in R if col(v,13)>1e-20),
    max(col(v,13)/col(v,14) for f,l,v in R if col(v,14)>1e-20)))
def q(v,j):
    if j=='bA': return col(v,29)/(4*col(v,34))   # proved upper bound of za (Theorem A)
    if j=='b0': return col(v,30)/(4*col(v,16))   # proved upper bound of zz
    return col(v,j)
def C0of(j): return max(q(v,j)/col(v,2)**4 for f,l,v in R if f.startswith('free'))
def need(j,ws,sel):
    C0=C0of(j); c=0; arg=None
    for f,l,v in R:
        if not sel(f): continue
        rest=q(v,j)-C0*col(v,2)**4; den=sum(col(v,w) for w in ws)
        if rest>0:
            x=rest/den if den>0 else np.inf
            if x>c: c=x; arg=(f,l,col(v,2))
    return c,arg
nI=lambda f: not I(f) and not f.startswith('free'); yI=I; allr=lambda f: True
names={23:'Wbar^a2 rhobar',24:'Wbar_max2 rhobar',22:'tau^2 win^2 rhobar',21:'tau^2 win rhobar',20:'win rhobar',18:'Fg = sum_ab eps_ab^2 rho_sub',25:'v_b rhobar',19:'tau^2 Fg'}
for j,nm in ((5,'za = ||Z_a Pi||^2'),(8,'zl = ||Zl Pi||^2'),(9,'zu = ||(D_l-Dflat)Pi||^2'),(7,'zsuba'),(4,'zz'),('bA','wA/(4 mu_a) = Thm A bound of za'),(31,'wl = ||Q(D_W^(l)-2Dflat)Pi||^2'),(33,'wu = ||(D_W^(l)-2Dflat)Pi||^2'),(32,'hop = ||(DWa Q - Q D_W^(l))Pi||^2'),('b0','w0/(4 mu_0) = Thm A bound of zz')):
    print('== %s : C0 = sup_free /(k tau^4) = %.4e'%(nm,C0of(j)))
    for ws,sel,lab in (([23],nI,'non-I'),([24],nI,'non-I'),([18],nI,'non-I'),([25],nI,'non-I'),([20],nI,'non-I'),
                       ([22],yI,'I'),([21],yI,'I'),([20],yI,'I'),([23,22],allr,'all'),([18,20],allr,'all'),([24,21],allr,'all')):
        c,a=need(j,ws,sel); print('   %-6s %-45s C = %.3e  at %s'%(lab,' + '.join(names[w] for w in ws),c,a))
# (R1') four-constant check for zl with the residual_Za constants
C0=9.857e-3; Ca=2.363e-2; Cin=2.9e-3
bad=[(f,l,col(v,2)) for f,l,v in R if col(v,8)>C0*col(v,2)**4+Ca*col(v,23)+Cin*col(v,22)+1e-18]
print('zl <= C0 tau^4 + Ca Wbar^a2 rhobar + Cin tau^2 win^2 rhobar (residual_Za constants): violated in %d rows %s'%(len(bad),bad[:5]))
print('zsuba/za: max %.3e ; zl/za: min %.3f max %.3f (non-free rows)'%(max(col(v,7)/col(v,5) for f,l,v in R if not f.startswith('free')),
    min(col(v,8)/col(v,5) for f,l,v in R if not f.startswith('free')),max(col(v,8)/col(v,5) for f,l,v in R if not f.startswith('free'))))
print('zu/zl: min %.2f max %.2f'%(min(col(v,9)/col(v,8) for f,l,v in R),max(col(v,9)/col(v,8) for f,l,v in R)))
print('Theorem A ratio za*4mu_a/wA: min %.3f max %.3f ; zz*4mu0/w0: min %.3f max %.3f ; unblocked zu*4mu_l/wu: min %.3f max %.3f'%(
    min(col(v,35) for f,l,v in R),max(col(v,35) for f,l,v in R),min(col(v,36) for f,l,v in R),max(col(v,36) for f,l,v in R),min(col(v,37) for f,l,v in R),max(col(v,37) for f,l,v in R)))
print('hop/wA max %.3e ; wl/wA min %.3f max %.3f ; min mu_a %.3f'%(max(col(v,32)/col(v,29) for f,l,v in R),min(col(v,31)/col(v,29) for f,l,v in R),max(col(v,31)/col(v,29) for f,l,v in R),min(col(v,34) for f,l,v in R)))
for lab,j in (('bA',None),):
    bad=[(f,l,col(v,2)) for f,l,v in R if q(v,'bA')>C0of('bA')*col(v,2)**4+need('bA',[23],nI)[0]*col(v,23)+need('bA',[22],yI)[0]*col(v,22)+1e-18]
    print('Thm A bound with its own (C0, C_a from non-I, C_in from I): violated in %d rows %s'%(len(bad),bad[:4]))
