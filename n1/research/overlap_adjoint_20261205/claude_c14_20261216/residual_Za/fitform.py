# candidate local forms for za = ||Za Pi_t||^2_HS (arithmetic on rz.py outputs).
# v indices: 0 tau,1 k,2 za/k,3 za/(k tau^4),4 e2r,5 vr,6 ws1,7 S1,8 Wf2s1,9 Wf2r,10 Wb2r,11 ZW,12 ZSb,13 ZS,14 ZDD,15 ZSDD,
#            16 res,17 lhs,18 rhs,19 mt,20 maxeps,21 maxv,22 rf,23 rc,24 Win (= tau^2 sum_X win(X)^2 rhobar(X) / k)
import sys, numpy as np
R=[]
for f in sys.argv[1:]:
    for L in open(f):
        if L[0]=='#' or L.startswith('   ['): continue
        p=L.replace('|',' ').split(); v=[float(x) for x in p[2:]]; R.append((int(p[1]),v,f))
C0=max(v[3] for l,v,f in R if f.startswith('free'))
print('C0 = sup_free za/(k tau^4) = %.4e  (rows: %d)'%(C0,len(R)))
def need(cols,excl=()):
    c=0; arg=None
    for l,v,f in R:
        if any(f.startswith(e) for e in excl): continue
        rest=v[2]-C0*v[0]**4; den=sum(v[j] for j in cols)
        if rest>0:
            x=rest/den if den>0 else np.inf
            if x>c: c=x; arg=(f,l,v[0])
    return c,arg
print('Wbar_a^2 rhobar only:                    C=%.3e at %s'%need([10]))
print('Wbar_a^2 rhobar only, excl. intra:       C=%.3e at %s'%need([10],('intra','ir')))
print('Wbar_a^2 rhobar + Wf^2 s1:               C=%.3e at %s'%need([10,8]))
print('Wbar_a^2 rhobar + tau^2 win^2 rhobar:    C=%.3e at %s'%need([10,24]))
print('eps^2 rhobar + v rhobar, excl. intra:    C=%.3e at %s'%need([4,5],('intra','ir')))
# hopping lemma check, decomposition residual
print('max lhs/rhs (||Q T^l (1-P) Pi||^2 <= sum_b v_b s_1): %.3f ; max decomposition residual %.1e'%(max(v[17]/v[18] for l,v,f in R if v[18]>1e-12),max(v[16] for l,v,f in R)))
def need_only(cols,incl):
    c=0; arg=None
    for l,v,f in R:
        if not any(f.startswith(e) for e in incl): continue
        rest=v[2]-C0*v[0]**4; den=sum(v[j] for j in cols)
        if rest>0:
            x=rest/den if den>0 else np.inf
            if x>c: c=x; arg=(f,l,v[0])
    return c,arg
print('intra rows only (all l-loop data trivial): C_in for tau^2 win^2 rhobar: %.3e at %s'%need_only([24],('intra','ir')))
print('intra rows: number with za > C0 tau^4 k: %d of %d'%(sum(1 for l,v,f in R if (f.startswith('intra') or f.startswith('ir')) and v[2]>C0*v[0]**4),sum(1 for l,v,f in R if (f.startswith('intra') or f.startswith('ir')))))
