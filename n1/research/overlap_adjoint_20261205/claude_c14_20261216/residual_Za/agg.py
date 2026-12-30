# aggregation of rz.py outputs (arithmetic only)
import sys, numpy as np
print("# file l | za/k | za/(k tau^4) | za/Wbar2rho | za/Wf2s1 | za/(vrho) | hop lhs/rhs max | max(ZW,ZS,ZDD)/za | ZS/za | S1/k | maxeps maxv | rmsfine rmscoarse")
for f in sys.argv[1:]:
    rows={}
    for L in open(f):
        if L[0] in '#' or L.startswith('   ['): continue
        p=L.replace('|',' ').split()
        l=int(p[1]); v=[float(x) for x in p[2:]]
        rows.setdefault(l,[]).append(v)
    for l,R in rows.items():
        R=np.array(R)  # tau k za/k za/kt4 e2r vr ws1 S1 Wf2s1 Wf2r Wb2r ZW ZSb ZS ZDD ZSDD res lhs rhs mt maxeps maxv rf rc
        za=R[:,2]; k=R[:,1]
        def rg(x): return '%.2e-%.2e'%(np.min(x),np.max(x))
        print(f"{f} {l} | {rg(za)} | {rg(R[:,3])} | {rg(za/np.maximum(R[:,10],1e-300))} | {rg(za/np.maximum(R[:,8],1e-300))} | {rg(za/np.maximum(R[:,5],1e-300))} | {np.max(R[:,17]/np.maximum(R[:,18],1e-300)):.3f} | {rg(np.max(R[:,[11,13,14]],1)/za)} | {rg(R[:,13]/za)} | {rg(R[:,7])} | {R[:,20].max():.2e} {R[:,21].max():.2e} | {R[:,22].mean():.3f} {R[:,23].mean():.3f}")
