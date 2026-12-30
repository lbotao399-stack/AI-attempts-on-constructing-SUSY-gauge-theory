# aggregate zmean.py outputs: ensemble sums per (l,tau)
import sys, collections
for fn in sys.argv[1:]:
    A=collections.defaultdict(lambda: collections.defaultdict(float))
    for L in open(fn):
        if not L[0].isdigit(): continue
        p=L.replace('|',' ').split()
        s,l,tau,k=int(p[0]),int(p[1]),float(p[2]),int(p[3])
        S1,zz,za,zg,z1,Om,kap,Wf,e2a,e2p,eap=map(float,p[4:15]); fp,cp,dA=map(float,p[15:18])
        a=A[(l,tau)]; a['n']+=1; a['k']+=k
        for nm,v in (('zz',zz),('za',za),('zg',zg),('z1',z1),('Om',Om),('Wf',Wf),('e2p',e2p),('eap',eap),('S1',S1)): a[nm]+=v*k
        rb=k*(1-S1); a['rb']+=rb; a['om']+=Om*k/(kap*rb); a['fp']+=fp; a['cp']+=cp; a['dA']+=dA
    print(f"## {fn}\n l  tau  n   <k>  | zz/k     z1/Om  zz/Om  za/zz  zG/zz | kappa_ens | za/Wf    | e2pos/zz eapos/za | fine_rms coarse_rms dA_rms")
    for (l,tau),a in sorted(A.items()):
        n=a['n']; kap=a['Om']/((a['om']/n)*a['rb'])
        print(f" {l} {tau:.2f} {int(n):2d} {a['k']/n:5.1f} | {a['zz']/a['k']:.2e} {a['z1']/a['Om']:.3f} {a['zz']/a['Om']:.3f} {a['za']/a['zz']:.3f} {a['zg']/a['zz']:.3f} | {kap:.3f}     | {a['za']/a['Wf']:.2e} | {a['e2p']/a['zz']:.2f} {a['eap']/a['za']:.2f} | {a['fp']/n:.4f} {a['cp']/n:.4f} {a['dA']/n:.4f}")
