import glob,re,math
rows=[]
for f in sorted(glob.glob('s_*.out')):
    fld=re.match(r's_([a-z]+)',f).group(1); N=int(re.search(r'(\d\d)\.out',f).group(1))
    for ln in open(f):
        if not ln.startswith('0 '): continue
        P=[p.strip() for p in ln.split('|')]
        h=P[0].split(); l=int(h[1]); tau=float(h[2]); k=int(h[3])
        D2,Lam2,Hess,sig2,S2m1,comm,DPhi=[float(x)*k for x in P[1].split()]
        resH,resC=map(float,P[2].split())
        r=dict(f=fld,N=N,l=l,tau=tau,k=k,D2=D2,Lam2=Lam2,Hess=Hess,sig2=sig2,S2m1=S2m1,comm=comm,DPhi=DPhi,resH=resH,resC=resC)
        r['old']=float(P[5]); Swf,Swb2,_,_=[float(x) for x in P[6].split()]; r['Swf']=Swf*k; r['Swb2']=Swb2*k
        r['pl']=float(P[7]); r['Swfg_t2Swf']=float(P[4].split()[1])
        hs={}
        for blk in P[8:]:
            key,vals=blk.split(':'); hs[key.strip()]=[float(x) for x in vals.split()]
        r['heat']=hs; rows.append(r)
print("rows",len(rows)," max resH",max(r['resH'] for r in rows)," max resC",max(r['resC'] for r in rows))
fr=[r for r in rows if r['f']=='free']; cv=[r for r in rows if r['f']!='free']
t2=lambda r:(r['tau']/r['l'])**2
print("free: sup Hess/(t2 D2)=%.3f sup Hess/(t4k)=%.3f sup Hess/(12 DPhi)=%.4f sup sig2/Hess=%.2e sup S2m1/Hess=%.3f sup Lam2/Hess=%.3f"%(
 max(r['Hess']/(t2(r)*r['D2']) for r in fr),max(r['Hess']/(t2(r)**2*r['k']) for r in fr),max(r['Hess']/(12*r['DPhi']) for r in fr),
 max(r['sig2']/r['Hess'] for r in fr),max(r['S2m1']/r['Hess'] for r in fr),max(r['Lam2']/r['Hess'] for r in fr)))
print("all: sup Lam2/Hess=%.3f sup sig2/Hess=%.3f sup S2m1/Hess=%.3f"%(max(r['Lam2']/r['Hess'] for r in rows),max(r['sig2']/r['Hess'] for r in rows),max(r['S2m1']/r['Hess'] for r in rows)))
print("curved: sup Hess/(12 DPhi)=%.3f ; sup Hess/(24 t2 D2+24 comm)=%.3f ; sup comm/Swf=%.3f ; sup Hess/Swf=%.3f ; sup sig2/Swf=%.3f ; propL max=%.3f"%(
 max(r['Hess']/(12*r['DPhi']) for r in cv),max(r['Hess']/(24*t2(r)*r['D2']+24*r['comm']) for r in cv),max(r['comm']/r['Swf'] for r in cv),
 max(r['Hess']/r['Swf'] for r in cv),max(r['sig2']/r['Swf'] for r in cv),max(r['pl'] for r in cv if not math.isnan(r['pl']))))
print("DPhi/((1+th)t2D2+(1+1/th)comm), th=1: sup=%.3f"%max(r['DPhi']/(2*t2(r)*r['D2']+2*r['comm']) for r in rows))
print("old Prop-Lambda bound / Hess: range [%.2f, %.2f]"%(min(r['old'] for r in rows),max(r['old'] for r in rows)))
print("curved Swfgrad/(t^2 Swf): range [%.2f, %.2e]"%(min(r['Swfg_t2Swf'] for r in cv),max(r['Swfg_t2Swf'] for r in cv)))
print()
print("field  N l | sup_tau: heat s=1: A  Bbnd | s=l: A Bbnd | s=l^2/4: A Bbnd | dir dyadic | dir one-cut(no lasso) | cut l^-1.5 with lassos | min over cut, log2 argmin(range)")
keys=sorted(set((r['f'],r['N'],r['l']) for r in rows))
for key in keys:
    R=[r for r in rows if (r['f'],r['N'],r['l'])==key]
    hk=list(R[0]['heat'].keys())
    out=[]
    for kk in hk[:3]:
        out.append("%.2e %.2e"%(max(r['heat'][kk][0] for r in R),max(r['heat'][kk][2] for r in R)))
    dy=max(r['heat']['dir'][0] for r in R); on=max(r['heat']['dir'][1] for r in R)
    cl=max(r['heat']['cutL'][0] for r in R); cm=max(r['heat']['cutL'][1] for r in R); am=sorted(set(int(r['heat']['cutL'][2]) for r in R))
    print("%-6s %d %d | %s | %.2e | %.2e | %.2e | %.2e %s"%(key[0],key[1],key[2]," | ".join(out),dy,on,cl,cm,am))

print()
print("ratio l=3->5 (N=30), l=5->7 (N=35) of sup_tau one-cut-with-lassos; heat s=1 A; heat s=l^2/4 A")
for f in sorted(set(r['f'] for r in rows)):
    def g(N,l,fn):
        R=[r for r in rows if r['f']==f and r['N']==N and r['l']==l]; return max(fn(r) for r in R)
    for N,(a,b) in ((30,(3,5)),(35,(5,7))):
        c=lambda r:r['heat']['cutL'][0]; h=lambda r:r['heat']['1.0'][0]; hl=lambda r:list(r['heat'].values())[2][0]
        print("%-6s N=%d %d->%d: cutL x%.2f (exp %.2f) | heat1 A x%.2f (exp %.2f) | heat l^2/4 A x%.2f (exp %.2f)"%(f,N,a,b,
          g(N,b,c)/g(N,a,c),math.log(g(N,b,c)/g(N,a,c))/math.log(b/a),g(N,b,h)/g(N,a,h),math.log(g(N,b,h)/g(N,a,h))/math.log(b/a),
          g(N,b,hl)/g(N,a,hl),math.log(g(N,b,hl)/g(N,a,hl))/math.log(b/a)))
