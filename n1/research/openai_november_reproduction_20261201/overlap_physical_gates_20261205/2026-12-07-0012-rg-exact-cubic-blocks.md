# Exact binary-octahedral reduction for the canonical native Wilson sign index

> **Regulator-scope correction (Dec 7, 02:12 UTC):** the compact N=12 profile and all its unchanged copies pass only the looser Wilson-action cutoff checked in the diagnostic. They **do not** belong to the main physical gauge weight's support, which requires the fundamental operator norm `||1−U_p|| < 1/120`. All field-specific numerics and Green comparisons below are diagnostic for that loose profile, with no physical admissibility, score, or gate inference. General algebraic lemmas remain valid with their stated hypotheses. See [the scope correction](2026-12-07-0212-regulator-scope-correction.md).

This reduction is for the **same** admitted smoothed N=12 rational seam and canonical AP H_W(1) as the 22:42, 23:12, and 23:42 numerical rounds. It is not a new profile, a stochastic trace, or a certified index. It gives three substantially smaller exact sparse Hermitian inertia targets and certifies exact bases for the compression.

## Symmetry and dimensions

Let R act as any of the 24 orientation-preserving signed coordinate permutations on the spatial variables, with the centered cubic torus convention. Let its binary octahedral lift q_R act on both Weyl spin components by its fundamental SU(2) matrix, on color by the same adjoint R, and on sites by spatial rotation. Every Wilson link obeys the exact covariance U_{R e_j}(R x)=q_R U_{e_j}(x)q_R^-1, interpreting a negatively directed link as the translated inverse. The seam obeys the same rule because g is radial quaternionic and time is untouched. A BigInt exhaustive audit below checked **1,534,464** exact link covariance equalities across all 24 rotations, including all temporal seam updates. Wilson spin projectors transform covariantly, and gamma5 and temporal AP signs are fixed by the rotation. Therefore H_W and chirality commute with the full binary-octahedral action. Its central element acts as -I on the native space.

There are exactly three irreducibles of this finite group on which the center acts as -1: the two-dimensional spin-1/2 representation U; its twist U′ by parity of the induced permutation of the four unoriented cube body diagonals; and the four-dimensional Sym³ U. This can be proved directly, without assuming classification. Let χ=2 cos(θ/2) for a chosen lift and χ4=χ³−2χ. Quotient rotations count 1 identity, 6 quarter turns, 9 half turns, 8 rotations by ±2π/3. Opposite lifts change every spinorial character sign, so orthogonality sums use the 24 quotient representatives. Norms are (4+12+8)/24=1 for U and U′ and (16+8)/24=1 for Sym³ U. Cross U–U′ is (4−12+8)/24=0, since quarter turns are odd and ±2π/3 turns even on diagonals; cross to Sym³ U is (8−8)/24=0. The dimension squares 4+4+16=24 exhaust the center-odd part of the 48-element regular representation.

Trace of the native rotation is [number of fixed space-time sites] × [2χ] × [1+2 cos θ]. Only identity and quarter turns contribute: the Dirac spin trace vanishes for half turns, adjoint color trace vanishes for ±2π/3. Each quarter turn fixes 2×12×12=288 sites; exact fixed-count histograms from the link audit are 1728 spatial (identity), 24 (quarter), 48 or 24 (half), and 12 (±2π/3). Thus the multiplicity dimensions are
[
m_U=248832/12+288=21024,quad m_{U'}=248832/12-288=20448,quad
m_{mathrm{Sym}^3 U}=248832/6=41472 .
]
Equivalently the C4 generator with spatial rotation π/2 has spin lift S=exp(−πγ1γ2/4), T^4=−I; inverse-eigenvalue pairing by the perpendicular half-turn gives two coarser target sizes 62496 and 61920. The full group gains a further factor.

## Exact orbit-local decomposition and modular basis pilot

For irreducible ρ of dimension d use the exact matrix unit
[
P_{11}^{ρ}=rac d{48}sum_{gin2O}overline{ρ_{11}(g)} U_{g,mathrm{native}} .
]
Pairing central lifts turns this into d/24 over 24 rotations. Choose the upper spin row for the two spin-1/2 reps, and the highest Sym³ vector for the four-dimensional rep, so the diagonal matrix coefficients are u11, parity×u11, u11³. All entries lie in Q(i,√2)=Q(ζ8), no irrational field extension from choosing the other Sym³ rows is needed. Projectors preserve each 24-or-smaller site orbit at each time and are identical on the two Weyl copies. Determine a basis B from independent columns of each exact orbit projector. Then B* H_W(1) B is the Hermitian congruence for the multiplicity block, without demanding orthonormalization. Columns are orbit-local, so the projected operator remains sparse in orbit blocks. The exact canonical index, provided no zero in H_W, is
[
 - operatorname{sig}(h_{U}) - operatorname{sig}(h_{U'}) -2operatorname{sig}(h_{mathrm{Sym}^3 U}).
]
An exact sparse Hermitian LDL over Q(i,√2) could use real pivots in Q(√2), sign by rational comparison of a+b√2, and a 2×2 pivot on a nonzero offdiagonal when the diagonal is zero, contributing one sign each. The block inertias themselves have not been computed.

The actual modular pilot reduced i→469, √2→439 mod 1009, denominators prime to p. Gaussian elimination on all 94 actual spatial orbit projectors, for one Weyl copy and one time slice, gave ranks 876, 852, 1728. Multiplying by 2×12 gives precisely the character multiplicities, so rank cannot have dropped on **any** orbit. A nonzero pivot minor modulo p lifts to a nonzero field minor, hence modular pivot columns give exact bases in characteristic zero and avoid exact dense rank tests. Modular idempotence-vector checks matched 31,104 entries. Orbit statistics and rank sums:
```
size  number   rank(U),rank(U′),rank(Sym³)
 1       2         2,    0,    2
 3       2         4,    2,    6
 6      10        40,   20,   60
 8       5        20,   20,   40
12      15        90,   90,  180
24      60       720,  720, 1440
```
This is an exact symmetry and basis reduction, not a passing spectral certificate or scoring gate.

### Reproducer A (BigInt spatial/seam covariance)

Use the 22:12 exact quaternion chart through construction of array A, omitting its plaquette loop, then append:
```js

const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const sign=p=>(p[0]>p[1])+(p[0]>p[2])+(p[1]>p[2])&1?-1:1;
const rotations=[];
for (const p of perms)for(const a0 of [-1,1])for(const a1 of [-1,1])for(const a2 of [-1,1]){
 const sg=[a0,a1,a2];if(sign(p)*a0*a1*a2===1)rotations.push([p,sg]);}
const mod=x=>(x+2*N)%N;
const action=(x,p,sg)=>idx(...p.map((j,i)=>mod(sg[i]*(x[j]-N/2)+N/2)));
const same=(x,y)=>x.every((v,i)=>v===y[i]);
const rotq=(q,p,sg)=>[q[0],...p.map((j,i)=>BigInt(sg[i])*q[j+1]),q[4]];
let cases=0, fixed={};let orb=new Map();
for (const [p,sg] of rotations){
  let tr=p.reduce((s,j,i)=>s+(j===i?sg[i]:0),0), count=0;
  for(let x=0;x<coord.length;x++){
    const y=action(coord[x],p,sg);if(x===y)count++;
    if(!same(qs[y],rotq(qs[x],p,sg)))throw Error("seam:"+x);
    cases++;
    for(let j=0;j<3;j++){
      const k=p.indexOf(j), sy=sg[k], z=sy===1?y:action(coord[next[x][j]],p,sg);
      for(let t=0;t<N;t++){
        const target=sy===1?A[t][z][k]:conj(A[t][z][k]);
        if(!same(target,rotq(A[t][x][j],p,sg)))throw Error('spatial equivariance');
        cases++;
      }
    }
  }
  const tag=tr+'/'+count;fixed[tag]=(fixed[tag]||0)+1;
}
for(let i=0;i<coord.length;i++){
 let o=new Set(rotations.map(([p,sg])=>action(coord[i],p,sg)));if(i===Math.min(...o))orb.set(o.size,(orb.get(o.size)||0)+1);}
console.log({cases,fixed,orbits:Object.fromEntries(orb)});

```

### Reproducer B (modular exact matrix-unit rank)

```js

const p=1009, mod=x=>(x%p+p)%p, inv=x=>{let y=1,e=p-2;while(e){if(e&1)y=mod(y*x);x=mod(x*x);e>>=1;}return y;};
const sqrt=(a)=>Array.from({length:p},(_,j)=>j).find(j=>mod(j*j)===mod(a));
const I0=sqrt(-1), SQ=sqrt(2), Q=[];
for(let i=0;i<4;i++)for(let e of [-2,2]){let a=[0,0,0,0];a[i]=e;Q.push([a,a.map(x=>x/2)]);}
for(let k=0;k<16;k++){let a=[0,1,2,3].map(i=>k>>i&1?1:-1);Q.push([a,a.map(x=>x/2)]);}
for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let e of [-1,1])for(let f of [-1,1]){
 let a=[0,0,0,0];a[i]=e;a[j]=f;Q.push([a.map(x=>x*SQ),a.map(x=>x/Math.sqrt(2))]);
}
const rot=([a,b,c,d])=>[
 [a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)],
 [2*(b*c+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)],
 [2*(b*d-a*c),2*(c*d+a*b),a*a-b*b-c*c+d*d],];
const Ds=[[1,1,1],[1,1,-1],[1,-1,1],[1,-1,-1]];
const coord=[];const ix=(a,b,c)=>(a*12+b)*12+c;
for(let a=0;a<12;a++)for(let b=0;b<12;b++)for(let c=0;c<12;c++)coord.push([a,b,c]);
const mult=(R,x)=>R.map(v=>v.reduce((acc,z,i)=>acc+z*x[i],0));
const rotSite=(R,s)=>ix(...mult(R,coord[s].map(x=>x-6)).map(x=>(x+18)%12));
const stab=new Map;
for(let [raw,rationalApprox] of Q){
 let R=rot(rationalApprox).map(row=>row.map(Math.round)), key=R.flat().join(',');
 if(stab.has(key))continue;
 const Qm=raw.map(x=>mod(x*inv(2)));
 if(rot(Qm).flat().some((x,i)=>mod(x)!==mod(R.flat()[i])))throw Error('rotation mod mismatch');
 const ds=Ds.map(x=>{let y=mult(R,x);if(y[0]===-1)y=y.map(v=>-v);return Ds.findIndex(z=>z.every((v,i)=>v===y[i]));});
 let parity=1;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if(ds[i]>ds[j])parity=-parity;
 let [a,b,c,d]=Qm, U=[[mod(a-I0*d),mod(-I0*b-c)],[mod(-I0*b+c),mod(a+I0*d)]];
 let V=mod(a+I0*d), weights=[mod(2*V*inv(24)), mod(2*V*parity*inv(24)), mod(4*V*V*V*inv(24))];
 let nz=[];
 for(let s=0;s<2;s++)for(let t=0;t<2;t++)for(let u=0;u<3;u++)for(let v=0;v<3;v++)if(R[u][v])nz.push([s*3+u,t*3+v,mod(U[s][t]*R[u][v])]);
 stab.set(key,{R,weights,nz});
}
if(stab.size!==24)throw Error('rot count');
const gg=Array.from(stab.values());
const rank=A=>{let n=A.length,k=0;for(let x=0;x<n;x++){let j=k;while(j<n&&!A[j][x])j++;if(j===n)continue;[A[j],A[k]]=[A[k],A[j]];
 let u=inv(A[k][x]);for(let l=k+1;l<n;l++)if(A[l][x]){let c=mod(A[l][x]*u);for(let z=x;z<n;z++)A[l][z]=mod(A[l][z]-c*A[k][z]);}
 k++;}return k;};
let total=[0,0,0], checked=0, bysize={}, checks=0;
for(let s=0;s<coord.length;s++){
 const os=Array.from(new Set(gg.map(g=>rotSite(g.R,s)))).sort((a,b)=>a-b);
 if(s!==os[0])continue;
 const joins=new Map(os.map((x,i)=>[x,i])), n=os.length*6;
 const all=[0,1,2].map(x=>Array.from({length:n},()=>new Int32Array(n)));
 for(const g of gg)for(let j=0;j<os.length;j++){
   let i=joins.get(rotSite(g.R,os[j]));if(i===undefined)throw Error('orbit');
   for(let [u,v,c] of g.nz)for(let a=0;a<3;a++) all[a][i*6+u][j*6+v]=mod(all[a][i*6+u][j*6+v]+g.weights[a]*c);
 }
 const md=(A,y)=>A.map(a=>mod(a.reduce((s,v,i)=>s+v*y[i],0)));
 const y=Array.from({length:n},(_,j)=>mod(j*j+19*j+791*s));
 for(const A of all){let u=md(A,y),v=md(A,u);if(u.some((x,i)=>x!==v[i]))throw Error("idempotent");checks+=n;}
 const rr=all.map(A=>rank(A));
 for(let a=0;a<3;a++)total[a]+=rr[a];
 if(!bysize[os.length])bysize[os.length]={orbits:0,ranks:[0,0,0]};
 bysize[os.length].orbits++;
 for(let a=0;a<3;a++)bysize[os.length].ranks[a]+=rr[a];
 checked++;
}
if(total.join(',')!=='876,852,1728')throw Error('rank mismatch');
console.log({p,I0,SQ,checked,checks,total,m:total.map(x=>x*24),bysize});

```
