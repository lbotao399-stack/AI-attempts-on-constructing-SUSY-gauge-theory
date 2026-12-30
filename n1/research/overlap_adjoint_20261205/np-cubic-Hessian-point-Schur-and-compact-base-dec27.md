# Follow-up: ideal point-profile Schur and compact-base term diagnostic
27 December UTC. Signed 947_breaking_scope. Research only. Companion to np-cubic-full-Hessian-principal-short-distance-nonzero-dec27.md, with identical source conventions and previously pinned principal coefficient. Below is the signed follow-up (sections 6–7).

## 6. Matched lower descendant crossing and neutral free Gram principal: conditional point-separation Schur test

The same ideal BPST covariance computes B_raw=(D_+^dotα F_{++})v_dotα rather than E₂. On SC modes at y=r e₄, use e_D=(c_SC r) Σμ ∂_μ δF_{++} row(L_μ P^a M₄). Replace third derivative in the integer contraction by ∂_μ∂_ρ[8C](e₄), and M_μ in e row by M₄. Analytic second derivative table (zero-based 3=e4, X as before): if μ=ρ=4, +δλκ; if one is 4 and other j spatial, −X_j; if both spatial μ,ρ, δλμδκρ+δλρδκμ−2δμρδλ4δκ4−δμρδλκ. Exact Gaussian integer contraction with l_actual gives +48, μ contributions −8,−8,+40,+24. With factors 1/8 C, 1/(2π²) Green and cubic6 (no E row half), this yields Q_B(r)=+18 c_SS² c_SC²/(π² r). Therefore
 ** Q_E/Q_B=−2/(3 r²) **
in the explicitly declared frame. This shows that a fixed additive finite multiple of the lower derivative-current row cannot cancel the distinct primitive r^-3 singularity by an r^-1 singularity, when the coefficient is fixed independently of the probe scale. If instead the Gram projection is evaluated at shrinking profiles, its neutral coefficient may itself scale r^-2, so it must be checked rather than dismissed.

For that conditional leading point-separation test, compute neutral free Gram ratio in the same Weyl conventions. Let z=y−x=r e₄, x reflected time partner of y. Under time reflection signs s=(+,+,+,−), curvature projection dual g_{ρν}=s_ρ s_ν conjugate(f_{ρν}) (anti-selfdual). The dual spin coefficient for reflected derivative row is q_ν=s_ν L₄ L_ν† e_+, since R_D(re₄)L₄ is positive scalar on dotted spinors. An overall reflection phase cancels from the neutral ratio. Contract the free right spinor with dual-left row using R_D(z)=Lbar_λ z_λ/(2π² r⁴). Curvature covariance C_F(z)=−Σ_{ρσν} f_{ρν}g_{σν} ∂_ρ∂_σ Δ(z), Δ=1/(4π²r²). This follows from derivative-of-vector propagator, with no arbitrary curvature contact shift at separation. Define derivative contractions R_{μν;I}=row(L_μ)(∂_I R_D)q_ν.

The free B=D on-shell derivative row is e_D=Σ L_μ v ∂_μ F; E₂ on free on-shell v has only the two average-rule terms because free Dslash Δ v=0. Then, omitting the common color factor and common 1/(4π²)·1/(2π²), the reflected neutral point correlators are
 G_DD=−Σ_{μν} (∂μ∂ν C_F) R_{μν;∅},
 G_DE=−½Σ_{μν}[(∂μ∂ν C_F)R_{μν;μμ}+(∂μ²∂ν C_F)R_{μν;μ}].
Minus in both expressions is derivative at x versus z. Exact Taylor derivatives using Δ∝(1+u)^−1, R∝z(1+u)^−2 at e₄ give G_DD=960, G_DE=7680, with respective r powers r^-9 and r^-11. This independently matches the archived free DD=960 spin-divergence coefficient. Thus
 ** G_DE/G_DD=+8/r². **
For the ideal leading point-separation mixed probe with this free neutral projection, E₂−(G_DE/G_DD)D has charged coefficient Q_E−8Q_B/r²=−(26/3r²)Q_B, nonzero. For the raw B−D mismatch the overall sign flips because B−∂J=−E_cut−EOM; noncancellation unchanged. With shrinking normalized profiles first take small profile radius relative separation; pairings converge to these point ratios by continuity, so strict nonzero persists for sufficiently narrow matched reflected bumps in this formal leading geometry. This is **not** a full nonperturbative Schur evaluation: the charged coefficients here are ideal one-instanton local principal at chosen center, and the neutral coefficient is free separated point Gram; collective-coordinate integration, actual renormalized composite/source fit, interacting neutral ratio, and cutoff normalization can change both. Likewise the point-profile procedure is not the same as a fixed physical reference normalization.

Executable extension (append to the checker above; all symbols L,Lb,P,M,sig,J,fs,eps,det,row,MM and Gaussian pair functions already defined):

```javascript
const laa=[[0,1],[1,0],[0,0]];
const Der2=(m,r,la,ka)=>m===3?(r===3?d(la,ka):-X(la,ka,r)):
 (r===3?-X(la,ka,m):d(la,m)*d(ka,r)+d(la,r)*d(ka,m)-2*d(m,r)*d(la,3)*d(ka,3)-d(m,r)*d(la,ka));
let Btotal=z, Bby=[];
for(let m=0;m<4;m++){
 let mt=z;
 for(let r=0;r<4;r++)for(let n=0;n<4;n++)for(let la=0;la<4;la++)for(let ka=0;ka<4;ka++){
  const dv=Der2(m,r,la,ka);if(!dv)continue;
  for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){
   const ep=eps(c,a,b);if(!ep)continue;
   const er=row(MM(MM(L[m],P[a]),M[3]));
   const tt=row(MM(MM(MM(Lb[la],L[n]),P[b]),M[ka]));
   mt=add(mt,sc(mul(mul(laa[c],fs[r][n]),det(er,tt)),dv*ep));
  }
 }
 Bby.push(mt); Btotal=add(Btotal,mt);
}
console.log({Btotal,Bby}); // [48,0], [-8,-8,40,24]
const poly=(terms)=>new Map(terms.map(([e,v])=>[e.join(""),v]));
const cn=v=>poly([[[0,0,0,0],v]]), XX=Array.from({length:4},(_,i)=>poly([[Array.from({length:4},(_,j)=>+(i===j)),1]]));
const plus=(A,B)=>{const R=new Map(A);for(const [k,v] of B)R.set(k,(R.get(k)||0)+v);return R;};
const scl=(A,s)=>new Map([...A].map(([k,v])=>[k,v*s]));
const prod=(A,B)=>{let R=new Map;for(const [k,v] of A)for(const [q,w] of B){let ex=[...k].map((e,i)=>+e+ +q[i]);if(ex.reduce((a,b)=>a+b,0)>5)continue;let key=ex.join("");R.set(key,(R.get(key)||0)+v*w)}return R;};
const sum=xs=>xs.reduce(plus,new Map), u=plus(scl(XX[3],2),sum(XX.map(x=>prod(x,x)))), up=[cn(1)];
for(let k=1;k<=5;k++)up.push(prod(up[k-1],u));
const inv=sum(up.map((p,k)=>scl(p,(-1)**k))), inv2=sum(up.map((p,k)=>scl(p,(-1)**k*(k+1))));
const Y=XX.map((x,i)=>i===3?plus(x,cn(1)):x);
const deriv=(p,idx)=>{let e=[0,0,0,0];idx.forEach(i=>e[i]++);let fac=e.reduce((s,k)=>{for(let i=2;i<=k;i++)s*=i;return s},1);return(p.get(e.join(""))||0)*fac;};
const signs=[1,1,1,-1], gg=fs.map((r,i)=>r.map((x,j)=>sc(cj(x),signs[i]*signs[j])));
const col=A=>A.map(r=>[r[0]]);
const q=L.map((l,i)=>MM(L[3],col(dag(l))).map(r=>r.map(x=>sc(x,signs[i]))));
const Fder=idx=>{let acc=z;for(let r=0;r<4;r++)for(let s=0;s<4;s++)for(let n=0;n<4;n++)acc=add(acc,sc(mul(fs[r][n],gg[s][n]),-deriv(inv,[r,s,...idx])));return acc;};
const Rder=(m,n,idx)=>{let acc=z;for(let la=0;la<4;la++)acc=add(acc,sc(MM(MM(L[m],Lb[la]),q[n])[0][0],deriv(prod(Y[la],inv2),idx)));return acc;};
let DD=z,ED=z;
for(let m=0;m<4;m++)for(let n=0;n<4;n++){
 DD=add(DD,neg(mul(Fder([m,n]),Rder(m,n,[]))));
 const e1=neg(mul(Fder([m,n]),Rder(m,n,[m,m]))),e2=neg(mul(Fder([m,m,n]),Rder(m,n,[m])));
 ED=add(ED,sc(add(e1,e2),.5));
}
console.log({DD,ED}); // [960,0], [7680,0]
```

## 7. Compact base terms and why local singular response remains a distinct diagnostic

On compact smooth glued background, choose y and x profiles inside exact opposite-duality core. Then e₀(y)=0 exactly for the leading E₂ coefficient, but t₀(x) may nonzero. General normalized Gaussian coefficient contains e_ij(y)∧t₀(x), e_i(y)∧t_j(x), and measure/cubic-action cross from F_i=e_i(y)∧t₀(x), as in prior Hessian note. The first and last groups, after their required **single-point** local renormalization in the ideal smooth continuum fluctuation theory, depend smoothly on y with x entering only through fixed smooth t₀(x). They cannot alone produce the genuinely separated kernel's r^-3 singularity as y→x, unless one prescribes additional mixed-source contact at coincidence (local contact distribution not altering separated r>0). At finite cutoff or a finite mode set they are explicit smooth functions, with possible UV growth of coefficients; one cannot take continuum limits without their subtraction. The e_i∧t_j term is the two-point Green contraction analyzed here. In compact core its full local singular expansion can also have r^-4 term from nonzero SC base evaluation, and its r^-3 jet coefficient is continuous in rescaled BPST core frame, approaching the nonzero ideal value. No claim of uniform compact full normalized renormalization, but the principal signed separated response is distinguishable from local one-row counterterms. A finite raw source scheme may include higher derivative artifacts of the same weight whose own separated response can change r^-3; fixing that scheme and actual cutoff prescription is essential. The exact matched descendant theorem remains untouched.
