# [D] fits for the decomposition E2..E5 of Q(DW^(l)-2Dflat)Pi from r_*.out (wl.py)
import glob, numpy as np, re
rows=[]
for f in sorted(glob.glob('r_*.out')):
    hdr=open(f).readline(); m=re.search(r'model=(\S+) amp=(\S+) N=(\d+)',hdr); model,amp,N=m.group(1),float(m.group(2)),int(m.group(3))
    per=re.search(r'ls=\[(\d+)',hdr).group(1)
    for ln in open(f):
        if ln.startswith('#') or 'sample' in ln: continue
        p=ln.split('|'); a=p[0].split(); s,l,tau,k=int(a[0]),int(a[1]),float(a[2]),int(a[3])
        tot,E2,E3,E4,E5=[float(x)*k for x in p[1].split()]
        res,resX=[float(x) for x in p[2].split()]
        D2,Swf,Swb2,Slas=[float(x)*k for x in p[3].split()]
        tel=float(p[4]); e4b,e3b=[float(x)*k for x in p[7].split()]
        rows.append(dict(f=f,model=model,amp=amp,N=N,per=int(per),s=s,l=l,tau=tau,k=k,tot=tot,E2=E2,E3=E3,E4=E4,E5=E5,res=res,resX=resX,D2=D2,Swf=Swf,Swb2=Swb2,Slas=Slas,tel=tel,e4b=e4b,e3b=e3b))
R=rows; print('rows',len(R),' max dec res %.1e  max resX %.1e  max tel %.3f'%(max(r['res'] for r in R),max(r['resX'] for r in R),max(r['tel'] for r in R)))
print('proved: max E2/(4 tau^4 k) %.3f  max E3/e3b %.3f  max E4/e4b %.3f'%(max(r['E2']/(4*r['tau']**4*r['k']) for r in R),max(r['E3']/r['e3b'] for r in R if r['e3b']>0),max(r['E4']/r['e4b'] for r in R)))
fr=[r for r in R if r['model']=='free']
a5=max(r['E5']/(r['k']*r['tau']**4) for r in fr); a0=max(r['tot']/(r['k']*r['tau']**4) for r in fr)
print('free: sup E5/(k tau^4) = %.3f   sup tot/(k tau^4) = %.4f   sup E2/(k tau^4) = %.3f'%(a5,a0,max(r['E2']/(r['k']*r['tau']**4) for r in fr)))
nf=[r for r in R if r['model']!='free']
key=lambda r:(r['model'],r['amp'],r['N'],r['per'])
groups=sorted(set(key(r) for r in nf))
print('\nper field family and l: sup over rows (seeds, taus)')
print('model amp N per l | E4/(l Swf) E4/D2 E4/(l D2) | X5:=(E5-a5 tau^4 k)_+ : X5/Swf X5/(l Swf) X5/(l^2 Swf) X5/Swb2 X5/(l Swf+Swb2) | Xt:=(tot-a0 tau^4 k)_+ : Xt/(l Swf+Swb2) Xt/(tau^2 l^2 Swf + Swb2) | E5/tot')
for g in groups:
    for l in sorted(set(r['l'] for r in nf if key(r)==g)):
        G=[r for r in nf if key(r)==g and r['l']==l]
        def sup(fn): 
            v=[fn(r) for r in G]; v=[x for x in v if np.isfinite(x)]; return max(v) if v else np.nan
        X5=lambda r:max(0.0,r['E5']-a5*r['tau']**4*r['k']); Xt=lambda r:max(0.0,r['tot']-a0*r['tau']**4*r['k'])
        sd=lambda a,b: a/b if b>1e-12 else (0.0 if a<1e-14 else np.inf)
        print('%-10s %.2f %2d %d %d | %.2e %.2e %.2e | %.2e %.2e %.2e %.2e %.2e | %.2e %.2e | %.1f'%(g[0],g[1],g[2],g[3],l,
          sup(lambda r:sd(r['E4'],l*r['Swf'])),sup(lambda r:sd(r['E4'],r['D2'])),sup(lambda r:sd(r['E4'],l*r['D2'])),
          sup(lambda r:sd(X5(r),r['Swf'])),sup(lambda r:sd(X5(r),l*r['Swf'])),sup(lambda r:sd(X5(r),l*l*r['Swf'])),sup(lambda r:sd(X5(r),r['Swb2'])),sup(lambda r:sd(X5(r),l*r['Swf']+r['Swb2'])),
          sup(lambda r:sd(Xt(r),l*r['Swf']+r['Swb2'])),sup(lambda r:sd(Xt(r),r['tau']**2*l*l*r['Swf']+r['Swb2'])),sup(lambda r:r['E5']/r['tot'])))
# amplitude-additive fits: c := sup ((sqrt(Y) - sqrt(a tau^4 k))_+)^2 / weight   (norm triangle inequality form)
print('\namplitude-additive: Y <= (sqrt(a tau^4 k) + sqrt(c w))^2 ; a = free sup of Y/(k tau^4)')
print('model amp N per l | Y=E5 (a=%.3f): c[Swf] c[l Swf] c[Swb2] c[l Swf+Swb2] c[Swf+Swb2] | Y=tot (a=%.4f): c[Swf] c[l Swf] c[Swb2] c[l Swf+Swb2] c[Swf+Swb2] | Y=E4: c[Swf] c[l Swf] c[Swb2/l^2+l Swf]'%(a5,a0))
def amp(Y,a,r): return max(0.0,np.sqrt(Y)-np.sqrt(a*r['tau']**4*r['k']))**2
for g in groups:
    for l in sorted(set(r['l'] for r in nf if key(r)==g)):
        G=[r for r in nf if key(r)==g and r['l']==l]
        def sup(fn):
            v=[fn(r) for r in G]; v=[x for x in v if np.isfinite(x)]; return max(v) if v else np.nan
        sd=lambda a,b: a/b if b>1e-12 else (0.0 if a<1e-14 else np.inf)
        W=[lambda r:r['Swf'],lambda r:l*r['Swf'],lambda r:r['Swb2'],lambda r:l*r['Swf']+r['Swb2'],lambda r:r['Swf']+r['Swb2']]
        c5=[sup(lambda r,w=w:sd(amp(r['E5'],a5,r),w(r))) for w in W]
        ct=[sup(lambda r,w=w:sd(amp(r['tot'],a0,r),w(r))) for w in W]
        c4=[sup(lambda r:sd(r['E4'],r['Swf'])),sup(lambda r:sd(r['E4'],l*r['Swf'])),sup(lambda r:sd(r['E4'],r['Swb2']/l**2+l*r['Swf']))]
        print('%-10s %.2f %2d %d %d | '%(g[0],g[1],g[2],g[3],l)+' '.join('%.2e'%x for x in c5)+' | '+' '.join('%.2e'%x for x in ct)+' | '+' '.join('%.2e'%x for x in c4))
