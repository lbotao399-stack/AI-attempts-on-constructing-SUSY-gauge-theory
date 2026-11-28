from pathlib import Path
s=Path('e07_kl_paired_quiet_receiver_final_gate.py').read_text()
exec(s[:s.index('V0=[]')])
p='e07_kl_paired_quiet_original_cap_moments.json'
C=get(p)
assert f('e07_kl_paired_quiet_original_cap_moments.py')==C['code_sha']
CM={literal_eval(k):iv(z)for k,z in C['W'].items()}
assert set(CM)==set(M0)
wc=[sm(sc(CM[b],u)for u,b in zip(q[19:],ows))for q in Q]
for k,b in enumerate(ows):ix(CM[b],sm(sc(w,v[2][k])for w,v in zip(wc,V)))
C0=[];C1=[];N0=[];D0=[]
for i,(x,ww,cc) in enumerate(zip(Qs,W,wc)):
 j=get(f'e07_kl_paired_quiet_receiver_{i}.json')
 assert (j['physical_pair'],j['Q'],j['V'],j['mass'],j['source_sha'],j['roster_sha'])==(i,x['U'],x['V'],0,seed,pins['e07_kl_paired_quiet_invariant_roster.json'])
 n,ds=iv(j['raw_N']),iv(j['pstar_D'])
 C0.append(mul(n,cc));C1.append(mul(ds,cc))
 N0.append(ix(mul(n,ww),iv(j['weighted_N'])));D0.append(ix(mul(ds,ww),iv(j['weighted_pstar_D'])))
nc,dc=map(sm,(C0,C1));no,do=map(sm,(N0,D0))
CM0=iv(C['M']);assert CM0==CM[(0,0,0)] and CM0[0]>0 and dc[0]>0
NF,DP=sm([nc,no]),sm([dc,do])
# Independent whole-law projection via adding exact moments before inverting.
NW=[sm(sc(sm([M0[b],CM[b]]),u)for u,b in zip(q[19:],ows))for q in Q]
rn=[];rd=[]
for i,w in enumerate(NW):
 j=get(f'e07_kl_paired_quiet_receiver_{i}.json')
 rn.append(mul(iv(j['raw_N']),w));rd.append(mul(iv(j['pstar_D']),w))
NF=ix(NF,sm(rn));DP=ix(DP,sm(rd))
exec(s[s.index('def lc('):s.index('assert N[0]>0')].replace('D=Dc(Dp,L)','D=Dc(DP,L)'))
norm=sm([CM0,MM])
qcap=dv(CM0,norm)
z=get('e07_kl_paired_quiet_wilson_moments.json')
ix(qcap,iv(z['q_cap_new'])) # original completely independent full−outside scalar audit
assert NF[0]>0 and D[0]>0
R=dv(NF,D)
DN=dv(D,norm);NN=dv(NF,norm)
print('original cap Q×full V raw N,D_pstar and raw positive D',*[list(map(float,w))for w in (nc,dc,Dc(dc,L))])
print('cap required raw lower, achieved, exterior-to-cap consistency difference',float(-no[0]),float(nc[0]),list(map(float,qcap)))
print('whole Q,V common raw N,D; normalized N,D ; repaired ratio',*[list(map(float,w))for w in (NF,D,NN,DN,R)])
out=dict(scope='native AP N6 beta8 m0: p/r full original .002 caps, x/w/Q/V all SU2, original shared Wilson bridge, remaining exterior fixed. Original Q cap restored explicitly with no mass extrapolation.',cap_raw_N=enc(nc),cap_raw_D_pstar=enc(dc),cap_raw_D=enc(Dc(dc,L)),outside_raw_N=enc(no),raw_N=enc(NF),raw_D=enc(D),normalized_N=enc(NN),normalized_D=enc(DN),ratio=enc(R),cap_wilson_fraction=enc(qcap),whole_wilson_mass=enc(norm),whole_projection_weights=[enc(w)for w in NW],pins=pins)
Path('e07_kl_paired_quiet_cap_restore_gate.json').write_text(json.dumps(out,indent=2)+'\n')
