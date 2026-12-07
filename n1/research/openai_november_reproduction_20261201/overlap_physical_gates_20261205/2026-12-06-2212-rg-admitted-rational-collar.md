# RG: rational smoothed clutching seed passes a loose action-cap diagnostic

> **Regulator-scope correction (Dec 7, 02:12 UTC):** the compact N=12 profile and all its unchanged copies pass only the looser Wilson-action cutoff checked in the diagnostic. They **do not** belong to the main physical gauge weight's support, which requires the fundamental operator norm `||1−U_p|| < 1/120`. All field-specific numerics and Green comparisons below are diagnostic for that loose profile, with no physical admissibility, score, or gate inference. General algebraic lemmas remain valid with their stated hypotheses. See [the scope correction](2026-12-07-0212-regulator-scope-correction.md).

This is an **exact admission certificate, not an index or nullity certificate**. Unlike the preceding one-time-slice profile, smooth the links on the spatial slices while retaining the same temporal seam, so the seam plaquettes are exactly flat. Work on the isotropic periodic gauge torus \(N=12\) with the candidate fermion boundary condition antiperiodic in time. This is a small pilot, not the canonical mass-tuning regime \(N\ge36\). Coordinates \(x_i\in\{-6,\ldots,5\}\); \(R=5\) and \(k=1\). If \(s=|x|^2<R^2\), set \(u=R^2-s,\ c=R^2s\) and
\[
g(x)=\frac{(c-u^2,\,2Rux)}{c+u^2}.
\]
Set g=1 otherwise. Use quaternion multiplication and \(P_i(x)=g(x)g(x+e_i)^{-1}\), with periodic x. For \(P=(a,\mathbf b)\), set \(\mathbf w=\lambda\mathbf b/(1+a)\) and
\[
 B_\lambda(P)=((1-|\mathbf w|^2),\,2\mathbf w)/(1+|\mathbf w|^2).
\]
All \(1+a\) are positive on the selected links, the construction is rational, and \(B_0(P)=1,\ B_1(P)=P\) exactly. Spatial links are \(U_i(t,x)=B_{t/(N-1)}(P_i(x))\); temporal links equal identity except \(U_t(N-1,x)=g(x)\). At the seam, the oriented temporal–spatial plaquette product is \(g(x)g(x+e_i)^{-1}U_i(N-1,x)^{-1}=1\). Interior temporal plaquette is \(U_i(t+1,x)U_i(t,x)^{-1}\). These are lattice gauge plaquettes; AP signs enter the fermion stencil separately.

Taking the Wilson plaquette cost \(1-\operatorname{Re}q\) for the resulting unit quaternion, exact BigInt quotient comparisons found:

| Type | Count | Maximum cost |
|---|---:|---:|
| Spatial | 62208 | \(1102147347913540403200/158116024790365908912897\) |
| Interior temporal | 57024 | \(162/48481\) |
| Seam | 5184 | \(0\) |

Each individual rational comparison to \(1/120\) passed, with overall maximum less than \(7/1000\). This supplies a strictly admitted rational nontrivial seed on an isotropic AP geometry, not the finite overlap index or its smallest spectral signs. The compact radial clutching profile has continuum degree ±1, but that fact does not assign the finite N=12 overlap index on its own. Next evaluate the native Wilson sign index of the smoothed field; neither the previous unadmitted rank update results nor continuum resolution claims establish this finite seed's index. The temporal smoothing introduces more than seam rank, so previous finite-rank numerical timings do not directly transfer.

Exact reproducer (Node/BigInt, no input):
```js
const N=12,R=5n,I=[1n,0n,0n,0n,1n];
const abs=a=>a<0n?-a:a;
const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){let c=a%b;a=b;b=c;}return a;};
const red=a=>{let g=a.reduce(gcd,0n);return a.map(x=>x/g);};
const conj=([a,b,c,d,q])=>[a,-b,-c,-d,q];
const mul=([a,b,c,d,q],[e,f,g,h,w])=>red([a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e,q*w]);
const q=(x,y,z)=>{[x,y,z]=[x,y,z].map(BigInt);let s=x*x+y*y+z*z;if(s>=R*R)return I;let u=R*R-s,c=s*R*R;return red([c-u*u,2n*R*u*x,2n*R*u*y,2n*R*u*z,c+u*u]);};
const cay=([a,b,c,d,q],t)=>{let v=BigInt(t),K=BigInt(N-1)*(q+a);if(K<=0n)throw Error("Cayley chart");[b,c,d]=[b*v,c*v,d*v];let S=b*b+c*c+d*d;return red([K*K-S,2n*K*b,2n*K*c,2n*K*d,K*K+S]);};
const idx=(x,y,z)=>(x*N+y)*N+z,coord=[],qs=[];
for(let x=0;x<N;x++)for(let y=0;y<N;y++)for(let z=0;z<N;z++){coord.push([x,y,z]);qs.push(q(x-N/2,y-N/2,z-N/2));}
const next=coord.map(w=>[0,1,2].map(i=>idx(...w.map((s,j)=>i===j?(s+1)%N:s))));
const a=qs.map((g,j)=>next[j].map(x=>mul(g,conj(qs[x]))));
const A=Array.from({length:N},(_,t)=>a.map(z=>z.map(u=>cay(u,t))));
let max=[[0n,1n],[0n,1n],[0n,1n]],cnt=[0,0,0];const see=(p,k)=>{let r=[p[4]-p[0],p[4]];if(r[0]*120n>=r[1])throw Error("cap");if(r[0]*max[k][1]>r[1]*max[k][0])max[k]=r;cnt[k]++;};
for(let t=0;t<N;t++)for(let j=0;j<qs.length;j++)for(let i=0;i<3;i++){
 for(let l=i+1;l<3;l++)see(mul(mul(A[t][j][i],A[t][next[j][i]][l]),conj(mul(A[t][j][l],A[t][next[j][l]][i]))),0);
 if(t+1<N)see(mul(A[t+1][j][i],conj(A[t][j][i])),1);
 else see(mul(mul(qs[j],conj(qs[next[j][i]])),conj(A[t][j][i])),2);
}
console.log(cnt,max.map(a=>a.map(String)));
```

## Exact extension to the canonical cutoff geometry

For every isotropic N ≥ 12, put the same twelve spatial slices on t=0,…,11 and the same temporal defect g on the link from t=11 to t=12 modulo N. Keep all other temporal links and all spatial slices t≥12 identity. The destination slice t=0 (for N=12) or t=12 (otherwise) is spatially identity, so all active seam plaquettes remain the same and exactly identity. The spatial support has at least its identity collar inside the padded centered twelve-cell box; moving the spatial wrap farther away adds only identity plaquettes. Thus all nonzero plaquette costs on the new torus are among the exactly certified N=12 values. In particular this supplies a fixed compact admitted rational AP family on the physical 3-divisible cutoffs N≥36, not just a small-cutoff fixture. No native index or four-mode nullity follows from admission alone.
