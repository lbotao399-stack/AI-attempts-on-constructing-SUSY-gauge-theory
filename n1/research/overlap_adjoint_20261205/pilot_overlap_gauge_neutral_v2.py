#!/usr/bin/env python3
"""Finite 2^4 all-AP overlap gauge diagnostic: augmented positive collar, mass bridge.
Not continuum, not a physical Ward-normalized K-J coefficient. Floating arithmetic;
local chains are unvalidated for mixing. Exact target and flags in companion memo.
"""
import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'): os.environ[k]='1'
import argparse, itertools, math, json, sys, time
import numpy as np
S=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]]); I2=np.eye(2,dtype=complex)
G=np.array([[[0,0,0,-1j],[0,0,-1j,0],[0,1j,0,0],[1j,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],[[0,0,-1j,0],[0,0,0,1j],[1j,0,0,0],[0,-1j,0,0]],[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]],complex)
CHI=np.diag([1,1,-1,-1]); JS=np.array([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
shape_arg=next((sys.argv[i+1] for i,x in enumerate(sys.argv) if x=='--shape'), '2,2,2,2')
SHAPE=tuple(map(int,shape_arg.split(',')));assert len(SHAPE)==4 and all(n>=2 and n%2==0 for n in SHAPE)
sites=list(itertools.product(*(range(n) for n in SHAPE))); idx={x:i for i,x in enumerate(sites)}; V=len(sites); N=12*V; eye=np.eye(N,dtype=complex)
planes=list(itertools.combinations(range(4),2)); pkeys=[(x,mu,nu) for x in sites for mu,nu in planes]; lkeys=[(x,mu) for x in sites for mu in range(4)]
Ci=np.kron(np.eye(V),np.kron(JS@CHI,np.eye(3))); C=-Ci; Ch=np.kron(np.eye(V),np.kron(CHI,np.eye(3))); bigG=[np.kron(np.eye(V),np.kron(g,np.eye(3))) for g in G]

def nb(x,mu,sign=1): y=list(x);y[mu]=(y[mu]+sign)%SHAPE[mu];return tuple(y)
def dagger(u):return u.conj().T
def renorm(u):
    # Numerical SU(2) projection to suppress roundoff drift; exact algorithm stays on SU(2).
    v=np.array([np.trace(u).real/2]+[(np.trace(a@u)/(2j)).real for a in S]);v/=np.linalg.norm(v)
    return v[0]*I2+1j*np.einsum('a,aij->ij',v[1:],S)
def rand_r(rng,step):
    a=rng.normal(size=3);a/=np.linalg.norm(a);t=rng.uniform(-step,step)
    return np.cos(t)*I2+1j*np.sin(t)*np.einsum('a,aij->ij',a,S)
def haar(rng):
    q=rng.normal(size=4);q/=np.linalg.norm(q);return q[0]*I2+1j*np.einsum('a,aij->ij',q[1:],S)
def pfaff(A):
    a=np.array(A,copy=True);ans=1.+0j
    for k in range(0,len(a),2):
        p=k+1+np.argmax(abs(a[k,k+1:]));z=a[k,p]
        if abs(z)<1e-25:return 0j
        if p!=k+1:
            a[[k+1,p],:]=a[[p,k+1],:];a[:,[k+1,p]]=a[:,[p,k+1]];ans=-ans
        z=a[k,k+1];ans*=z
        b=a[k,k+2:].copy();c=a[k+1,k+2:].copy();a[k+2:,k+2:]+=(np.outer(c,b)-np.outer(b,c))/z
    return ans

def adj(u):
    # use adjoint representation in the same Pauli basis as donor
    r=np.einsum('aij,bji->ab',S,u@S@dagger(u))/2
    assert np.max(abs(r.imag))<2e-12
    return r.real

def path(U,x,steps):
    q=I2.copy()
    for mu,di in steps:
        y=nb(x,mu,di)
        q=q@(U[x,mu] if di==1 else dagger(U[y,mu]));x=y
    return q

def plaqs(U):return {key:path(U,key[0],[(key[1],1),(key[2],1),(key[1],-1),(key[2],-1)]) for key in pkeys}
def clover(U,x,mu,nu):
    leaves=[[(mu,1),(nu,1),(mu,-1),(nu,-1)],[(nu,1),(mu,-1),(nu,-1),(mu,1)],[(mu,-1),(nu,-1),(mu,1),(nu,1)],[(nu,-1),(mu,1),(nu,1),(mu,-1)]]
    val=sum((q-dagger(q) for q in (path(U,x,s) for s in leaves)),np.zeros((2,2),complex))/8
    coeff=np.array([1j*np.trace(s@val) for s in S]);assert np.max(abs(coeff.imag))<1e-12
    return coeff.real

def logf(U):
    # Stable norm squared instead of cancellation 2-Tr(U). For SU(2), equal to Frobenius²/2.
    d2=np.sum(abs(I2-U)**2)/2;t=1-240**2*d2
    return -1/t if t>0 else -np.inf

def gauge_log(P,Z,beta):
    ans=0.
    for k in pkeys:
        p=P[k];z=Z[k];v=logf(z)+logf(dagger(p)@z)
        if not np.isfinite(v):return -np.inf
        # subtract beta per face (exact overall constant, cancels all ratios)
        ans+=v+beta*(np.trace(p).real/2-1)
    return ans

def build(U):
    # O(V) local Wilson blocks; no dense gamma multiplication or dense shift matrices.
    h0=3*eye.copy()
    for mu in range(4):
        forward=(G[mu]-np.eye(4))/2;back=(-G[mu]-np.eye(4))/2
        for x in sites:
            i=12*idx[x];j=12*idx[nb(x,mu)];sign=-1 if x[mu]==SHAPE[mu]-1 else 1
            r=adj(U[x,mu]);h0[i:i+12,j:j+12]+=sign*np.kron(forward,r)
            h0[j:j+12,i:i+12]+=sign*np.kron(back,r.T)
    H=Ch.diagonal()[:,None]*h0; herm=float(np.max(abs(H-dagger(H)))); assert herm<1e-11
    e,Q=np.linalg.eigh(H);gap=float(min(abs(e)));assert gap>1/np.sqrt(2)-1e-10
    D=(eye+Ch.diagonal()[:,None]*((Q*np.sign(e))@dagger(Q)))/2
    gw=float(np.max(abs(Ch.diagonal()[:,None]*D+D*Ch.diagonal()[None,:]-2*(D*Ch.diagonal()[None,:])@D)))
    skew=float(np.max(abs(C@D+(C@D).T)))
    assert max(gw,skew)<1e-10
    nu=int(-np.sign(e).sum()/2)
    return D,gap,gw,skew,nu

def logpf(D,m):
    z=m*eye+(1-m)*D
    phase,val=np.linalg.slogdet(z)
    assert abs(phase-1)<2e-8,phase # positive determinant of positive mass Majorana, orientation Pf C = +1
    return float(val/2)

def rows(U,where,beta):
    R=np.zeros((24,N),complex);g=2/np.sqrt(beta)
    loc=12*idx[where]
    for p,(mu,nu) in enumerate(planes):
        F=clover(U,where,mu,nu)/g # dimensionless a=1, bare a^(1/2)=1
        for sp in range(4):R[4*p+sp,loc+3*sp:loc+3*sp+3]=F
    return R

def obs(U,D,mbridge,beta):
    # Full two-row centered opposite- and same-charge matrices. No current normalization.
    lp0=logpf(D,0);pm=logpf(D,mbridge);pm2=logpf(D,.23)
    sv=float(np.linalg.svd(D,compute_uv=False)[-1]);assert sv>1e-4,'pilot observed near singular D; switch to saturated bordered Pf instead of inverse'
    x=(0,0,0,0);y=(0,0,0,SHAPE[3]//2);R=rows(U,x,beta);T=rows(U,y,beta)
    # field order: -A^-1 + C^-1, equivalent -(D^-1-I)C^-1
    propag=-np.linalg.solve(D,Ci)+Ci
    full=R@propag@T.T
    same=[4*p+s for p in range(6) for s in (0,1)]; other=[4*p+s for p in range(6) for s in (2,3)]
    sameerr=max(float(np.max(abs(full[np.ix_(same,same)]))),float(np.max(abs(full[np.ix_(other,other)]))))
    # All six centered raw bilinears at each point. Four-row Wick on invertible D
    # is equivalent to the full polynomial; add a direct bordered-Pf comparison below.
    spins=list(itertools.combinations(range(4),2)); X0=12*idx[x];Y0=12*idx[y]
    BB=np.zeros((6,6),complex);B0=np.zeros(6,complex);B1=np.zeros(6,complex)
    for i,(al,be) in enumerate(spins):
        B0[i]=sum(propag[X0+3*al+a,X0+3*be+a] for a in range(3))
        B1[i]=sum(propag[Y0+3*al+a,Y0+3*be+a] for a in range(3))
        for j,(ga,de) in enumerate(spins):
            for a,b in itertools.product(range(3),repeat=2):
                ii,jj,kk,ll=X0+3*al+a,X0+3*be+a,Y0+3*ga+b,Y0+3*de+b
                BB[i,j]+=propag[ii,jj]*propag[kk,ll]-propag[ii,kk]*propag[jj,ll]+propag[ii,ll]*propag[jj,kk]
    bbad=max(abs(BB[i,j]) for i,(al,be) in enumerate(spins) for j,(ga,de) in enumerate(spins) if sum((1 if k<2 else -1) for k in (al,be,ga,de)))
    # two-fermion charge-neutral bare channel; representative matrices, not physical J normalization.
    mixed=full[np.ix_(same,other)]
    # K candidate highest component using charge matrix and gamma commutator, raw reader basis only.
    coeff=np.array([(JS@CHI@(G[mu]@G[nu]-G[nu]@G[mu])/2)[0,0] for mu,nu in planes]);
    krow=np.zeros(24,complex);krow[::4]=coeff
    kreader=krow@full[:,other]
    # Actual bare S_mu=gamma(F) gamma_mu lambda; use plus output (minus input).
    # This is NOT the fitted S/T-renormalized physical supercurrent J.
    Smatrix=np.zeros((8,24),complex)
    for mu in range(4):
        for ip,(rho,sigma) in enumerate(planes):
            gpair=(G[rho]@G[sigma]-G[sigma]@G[rho])/2
            Smatrix[2*mu:2*mu+2,4*ip:4*ip+4]=(gpair@G[mu])[:2,:]
    kS=krow@full@Smatrix.T
    # Opposite chirality free null check: this is rank/centered algebra, NOT a SUSY Ward defect.
    anti=float(np.max(abs(full+(T@propag@R.T).T)))
    # Pivoted Pfaffian orientation check at positive mass, independently of logdet formula.
    pf=pfaff(C@(mbridge*eye+(1-mbridge)*D));pforient=float(abs(pf/np.exp(pm)-1));assert pforient<1e-7
    # Explicit bordered Pfaffian on largest mixed entry, including local contact correction.
    i,j=np.unravel_index(np.argmax(abs(full)),full.shape);rr=np.array([R[i],T[j]])
    AA=C@D; B=np.block([[AA,rr.T],[-rr,np.zeros((2,2))]])
    border=-pfaff(B)/np.exp(lp0)+(rr@Ci@rr.T)[0,1]
    bd=float(abs(border-full[i,j]));assert bd<1e-10
    # Four-row independent raw Pfaffian + known local contact subtraction on one neutral tuple.
    pp=[X0,X0+6,Y0,Y0+6]; rr=np.eye(N,dtype=complex)[pp];
    # Pf bordered matrix yields raw field order k=4 (sign +). Two-row raw has sign −.
    Bfour=np.block([[AA,rr.T],[-rr,np.zeros((4,4))]]);raw4=pfaff(Bfour)/np.exp(lp0)
    short=Ci[np.ix_(pp,pp)];whole=propag[np.ix_(pp,pp)];raw=whole-short
    # Pf(A+B) cross terms on 4x4, keep raw-four from independent border.
    def pf4(a):return a[0,1]*a[2,3]-a[0,2]*a[1,3]+a[0,3]*a[1,2]
    center4=raw4+pf4(raw+short)-pf4(raw);bborder=float(abs(center4-pf4(whole)));assert bborder<1e-8
    return dict(w=float(np.exp(lp0-pm)),w23=float(np.exp(pm2-pm)),w0_23=float(np.exp(lp0-pm2)),mixed=mixed,full=full,BB=BB,B0=B0,B1=B1,bbad=float(bbad),bborder=bborder,kreader=kreader,kS=kS,same=sameerr,anti=anti,pf=pforient,border=bd,sv=sv)

def one_chain(seed,sweeps,beta,mbridge):
    rng=np.random.default_rng(seed);U={k:rand_r(rng,.00017) for k in lkeys};Z={k:I2.copy() for k in pkeys};P=plaqs(U);gl=gauge_log(P,Z,beta);D,gap,gw,skew,nu=build(U);pm=logpf(D,mbridge)
    ac=[0,0,0];att=[0,0,0];samples=[];maxgw=gw;maxskew=skew;mingap=gap;sectors={nu}
    for it in range(sweeps):
        # Single-link kernel + six auxiliary updates; tiny independent global Haar proposal.
        if rng.uniform()<1e-3:
            att[2]+=1;UU={k:haar(rng) for k in lkeys};ZZ={k:haar(rng) for k in pkeys};PP=plaqs(UU);gg=gauge_log(PP,ZZ,beta)
            if np.isfinite(gg):
                DD,gp,ggw,ss,nn=build(UU);mm=logpf(DD,mbridge)
                if math.log(rng.uniform())<gg+mm-gl-pm:U,Z,P,gl,D,pm=UU,ZZ,PP,gg,DD,mm;ac[2]+=1
        else:
            att[0]+=1;k=lkeys[rng.integers(len(lkeys))];UU=dict(U);UU[k]=renorm(U[k]@rand_r(rng,.0009));PP=plaqs(UU);gg=gauge_log(PP,Z,beta)
            if np.isfinite(gg):
                DD,gp,ggw,ss,nn=build(UU);mm=logpf(DD,mbridge)
                maxgw=max(maxgw,ggw);maxskew=max(maxskew,ss);mingap=min(mingap,gp);sectors.add(nn)
                if math.log(rng.uniform())<gg+mm-gl-pm:U,P,gl,D,pm=UU,PP,gg,DD,mm;ac[0]+=1
        for _ in range(6):
            att[1]+=1;k=pkeys[rng.integers(len(pkeys))];zz=renorm(Z[k]@rand_r(rng,.0015));p=P[k]
            diff=logf(zz)+logf(dagger(p)@zz)-logf(Z[k])-logf(dagger(p)@Z[k]);
            if math.log(rng.uniform())<diff:Z[k]=zz;gl+=diff;ac[1]+=1
        # periodically recalculate full log density to detect drift
        if it%20==0:assert abs(gauge_log(P,Z,beta)-gl)<1e-7
        if it>=sweeps//3 and it%max(4,sweeps//8)==0:
            record=obs(U,D,mbridge,beta);record.update(U=np.array([U[key] for key in lkeys]),Vaux=np.array([Z[key] for key in pkeys]),step=it);samples.append(record)
    assert samples
    ww=np.array([s['w'] for s in samples]);w23=np.array([s['w23'] for s in samples]);w02=np.array([s['w0_23'] for s in samples]);Y=np.array([s['mixed'] for s in samples]);K=np.array([s['kreader'] for s in samples]);KS=np.array([s['kS'] for s in samples]);
    mean=np.einsum('i,ijk->jk',ww,Y)/sum(ww);km=np.einsum('i,ij->j',ww,K)/sum(ww);ksm=np.einsum('i,ij->j',ww,KS)/sum(ww);trans=w23*w02
    if len(samples)>3:
        n=len(samples)//2;blocks=[np.einsum('i,ijk->jk',ww[s],Y[s])/sum(ww[s]) for s in (slice(0,n),slice(n,None))]; split=float(np.linalg.norm(blocks[0]-blocks[1]))
    else: split=None
    def weighted(key):return np.tensordot(ww,np.array([s[key] for s in samples]),axes=(0,0))/sum(ww)
    fullmean=weighted('full');BBmean=weighted('BB');bm=weighted('B0');bn=weighted('B1');BBconn=BBmean-np.outer(bm,bn)
    # Explicit support/roundoff audit. Every accepted auxiliary pair has f>0; triangle gives cap <1/120.
    cap=max(float(np.linalg.norm(p-I2,2)) for p in P.values()); assert cap<1/120
    max_unitary=max(float(np.linalg.norm(dagger(u)@u-I2,2)) for u in list(U.values())+list(Z.values()))
    # correlated alternate bridge identity: both target estimators must be equal samplewise.
    return {'seed':seed,'shape':SHAPE,'steps':sweeps,'max_final_plaquette_cap':cap,'max_final_unitarity_error':max_unitary,'max_bilinear_centered_wrong_charge':max(s['bbad'] for s in samples),'max_bilinear_border_defect':max(s['bborder'] for s in samples),'mean_BB_Frobenius':float(np.linalg.norm(BBmean)),'mean_BB_connected_Frobenius':float(np.linalg.norm(BBconn)),'samples':len(samples),'accept':ac,'attempts':att,'observed_proposal_index_values':sorted(sectors),'min_H_gap':mingap,'max_GW_algebra_defect':maxgw,'max_skew_defect':maxskew,'max_centered_same_chirality':max(s['same'] for s in samples),'max_field_order_antisymmetry':max(s['anti'] for s in samples),'max_Pf_orientation_defect':max(s['pf'] for s in samples),'max_bordered_defect':max(s['border'] for s in samples),'min_D_singular':min(s['sv'] for s in samples),'mass_bridge_identity_defect':float(np.max(abs(trans/ww-1))),'iid_weight_ESS_not_chain_ESS':float(sum(ww)**2/sum(ww**2)),'mean_mixed_Frobenius':float(np.linalg.norm(mean)),'mean_kreader_norm':float(np.linalg.norm(km)),'mean_bare_K_S_candidate_norm':float(np.linalg.norm(ksm)),'within_chain_half_difference':split,'mean':mean,'fullmean':fullmean,'BBmean':BBmean,'BBconn':BBconn,'B0mean':bm,'B1mean':bn, 'all_sample_weights':ww,'all_sample_full':np.array([s['full'] for s in samples]),'all_sample_BB':np.array([s['BB'] for s in samples]),'all_sample_B0':np.array([s['B0'] for s in samples]),'all_sample_B1':np.array([s['B1'] for s in samples]),'all_sample_kS':np.array([s['kS'] for s in samples]),'all_sample_w23':w23,'all_sample_w0_23':w02,'all_sample_U':np.array([s['U'] for s in samples]),'all_sample_Vaux':np.array([s['Vaux'] for s in samples]),'all_sample_steps':np.array([s['step'] for s in samples]),'lkeys':np.array([(*x,mu) for x,mu in lkeys]),'pkeys':np.array([(*x,mu,nu) for x,mu,nu in pkeys]),'shape_array':np.array(SHAPE),'beta_array':np.array([beta]),'bridge_mass_array':np.array([mbridge])}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--shape',default=shape_arg);ap.add_argument('--out',default='pilot_overlap_matrix_v2.npz');ap.add_argument('--steps',type=int,default=220);ap.add_argument('--beta',type=float,default=6.);ap.add_argument('--mass',type=float,default=.12);a=ap.parse_args();out=[];means=[]
    for seed in (361,913):
        start=time.monotonic();r=one_chain(seed,a.steps,a.beta,a.mass);r['seconds']=time.monotonic()-start;means.append(r.pop('mean'));out.append({k:r.pop(k) for k in list(r) if isinstance(r[k],np.ndarray)});print(json.dumps(r,sort_keys=True),flush=True)
    np.savez_compressed(a.out,**{f'chain{i}_{key}':val for i,row in enumerate(out) for key,val in row.items()})
    print(json.dumps({'between_chain_Frobenius_difference':float(np.linalg.norm(means[0]-means[1])),'warning':'unvalidated local-chain pilot; not physical Ward normalization, not continuum, no reliable MCMC error bar'}),flush=True)
