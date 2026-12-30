# [D] aggregation of w_*.out (wp.py rows)
import glob,re
rows=[]
for f in sorted(glob.glob('w_*.out')):
    m=re.match(r'w_([a-z]+)',f).group(1)
    for ln in open(f):
        if ln[0] in '#' or ln.startswith('   [') : continue
        P=[p.split() for p in ln.split('|')]
        s,l,tau,k=P[0]; r=dict(f=f,m=m,l=int(l),tau=float(tau),k=int(k))
        r['res']=list(map(float,P[1]))
        for key,v in zip('E5 UE5 Lam2 sig2 Del2 Hmix cross XB'.split(),map(float,P[2])): r[key]=v
        r['E5dC'],r['UE5dC']=map(float,P[3]); r['L16'],r['E5fl'],r['s4']=map(float,P[4]); r['Bq'],r['XBq']=map(float,P[5])
        r['absH'],r['absS']=map(float,P[6]); r['P2'],r['R2']=map(float,P[7]); r['Swf'],r['Swb2']=map(float,P[8])
        rows.append(r)
print('rows',len(rows),' max residuals (K-form, normality, identity (1.1) of SO, Bochner):',[max(r['res'][i] for r in rows) for i in range(4)])
fr=[r for r in rows if r['m']=='free']; nf=[r for r in rows if r['m']!='free']
print('free: sup Lam2/(16t^4k)=%.3f sup E5/(4d(1-1/l)^2tau^4k)=%.3f sup sig2/(t^4k)=%.2e sup absH=%.3e sup absS=%.3f'%tuple(max(r[x] for r in fr) for x in ('L16','E5fl','s4','absH','absS')))
print('all rows: E5/(d C2^2 Lam2) in [%.3e,%.3e], UE5/(dC2^2Lam2) max %.3f'%(min(r['E5dC'] for r in rows),max(r['E5dC'] for r in rows),max(r['UE5dC'] for r in rows)))
print('nonfree: max B ratio %.3f  max XB/XBbnd %.3f  max absS %.3f  max absH %.3f'%tuple(max(r[x] for r in nf) for x in ('Bq','XBq','absS','absH')))
aL=max(r['L16'] for r in fr); aS=max(r['s4'] for r in fr)
print('%-10s %2s | %9s %9s | %9s %9s | %9s %9s %9s | %9s %9s'%('field','l','supL16','supS4','bL2','bsig','naive/adm','E5/adm','loss','absH','R2/sig2'))
for m in sorted(set(r['m'] for r in nf)):
    for l in (3,5,7):
        R=[r for r in nf if r['m']==m and r['l']==l]
        if not R: continue
        t4k=lambda r:(r['tau']/r['l'])**4
        bL=max(max(r['Lam2']-aL*16*t4k(r),0)/r['Swf'] for r in R)   # Lam2/k <= aL*16 t^4 + bL Swf/k
        bs=max(r['sig2']/r['Swf'] for r in R)
        C2=l*(l-1)/2
        nv=max(2*C2*C2*bL*r['Swf']/(l*r['Swf']+r['Swb2']) for r in R)  # weight part of naive bound / admissible weight
        ea=max(r['E5']/(l*r['Swf']+r['Swb2']) for r in R)
        loss=max(1/r['E5dC'] for r in R)
        print('%-10s %2d | %9.3e %9.3e | %9.3e %9.3e | %9.3e %9.3e %9.3e | %9.3e %9.3e'%(m,l,max(r['L16'] for r in R),max(r['s4'] for r in R),bL,bs,nv,ea,loss,max(r['absH'] for r in R),max(r['R2']/max(r['sig2'],1e-300) for r in R)))
import math
ch=max(r['Lam2']/((4*(r['tau']/r['l'])**2+2*math.sqrt(r['sig2']))**2+r['XB']) for r in rows)
ch2=max(r['Del2']/(4*(r['tau']/r['l'])**2+2*math.sqrt(r['sig2']))**2 for r in rows)
print('chain check (per k): max Lam2/[(4t^2+2sig)^2+XB] = %.3f ; max Del2/(4t^2+2sig)^2 = %.3f'%(ch,ch2))
for r in rows:
    if r['m']=='flux':
        N=int(re.search(r'_(\d+)',r['f']).group(1)); b=2*math.pi*2/N**2; c=2*math.sin(b/2)
        print('flux N=%d l=%d tau=%.2f k=%d t=%.4f chord c=%.4e: Lam2/k=%.3e Lam2/(k c^2)=%.3f Del2/(k c^2)=%.3f Lam2/(16t^4k)=%.2f'%(N,r['l'],r['tau'],r['k'],r['tau']/r['l'],c,r['Lam2'],r['Lam2']/c**2,r['Del2']/c**2,r['L16']))
a5=max(r['E5']/r['tau']**4 for r in fr)
print('free sup E5/(k tau^4) = %.3f'%a5)
for m in sorted(set(r['m'] for r in nf)):
    v={}
    for l in (3,5,7):
        R=[r for r in nf if r['m']==m and r['l']==l]
        if not R: continue
        C2=l*(l-1)/2
        v[l]=(max(r['E5']/(a5*r['tau']**4+l*r['Swf']+r['Swb2']) for r in R), max(1/r['E5dC'] for r in R))
    ex=math.log(v[7][1]/v[3][1])/math.log(7/3)
    print('%-7s E5/(a5 tau^4 k + l Swf + Swb2): '%m+' '.join('l=%d:%.3f'%(l,v[l][0]) for l in v)+' | loss exponent (3->7) %.2f'%ex)
