# per-row check of the local form: zz <= C0 tau^6 k + C1*Om ; report C0 from free rows and max zz/(C0 tau^6 k + Om)
# also zz/(k dA^2) and za/(k dA^2), fine^2/dA^2
import sys
rows=[]
for fn in sys.argv[1:]:
    for L in open(fn):
        if not L[0].isdigit(): continue
        p=L.replace('|',' ').split(); rows.append((fn,int(p[1]),float(p[2]),int(p[3]),*map(float,p[4:18])))
C0=max(r[5]/r[2]**6 for r in rows if r[0].startswith('free'))
print(f"C0 = sup_free zz/(k tau^6) = {C0:.4f}")
import collections
M=collections.defaultdict(list)
for r in rows:
    fn,l,tau,k,S1,zz,za,zg,z1,Om,kap,Wf,e2a,e2p,eap,fp,cp,dA=r
    if fn.startswith('free'): continue
    M[(fn,l)].append((zz/(C0*tau**6+Om), zz/dA**2, za/dA**2, fp**2/dA**2, tau))
print(" file l | max zz/(C0 tau^6 k+Om) | zz/(k dA^2) tau<=.3 [min,max] | za/(k dA^2) tau<=.3 [min,max] | fine^2/dA^2")
for (fn,l),v in sorted(M.items()):
    a=[x for x in v if x[4]<=0.3]
    print(f" {fn:14s} {l} | {max(x[0] for x in v):.3f} | {min(x[1] for x in a):.3f} {max(x[1] for x in a):.3f} | {min(x[2] for x in a):.4f} {max(x[2] for x in a):.4f} | {v[0][3]:.2f}")
