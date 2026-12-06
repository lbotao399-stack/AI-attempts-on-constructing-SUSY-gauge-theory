# Ward 12:12: fixed-action conditional twirl and Haar flux certificate

Let \(d\mu=\chi e^{-\beta E}dH\) be the original single-history collar×Wilson probability weight up to its physical normalization (the marks are raw, not divided by their Pfaffian). Write \(W_i=\int\tau_i\,d\mu\) for the literal two-distance marks \(i=t,u\). Assume \(W_tW_u>0\) as in the signed criterion. On independent native histories set \(K(U,V)=\tau_t(U)\tau_u(V)-\tau_u(U)\tau_t(V)\). For common absolutely continuous mixing profile \(b(E)\), its exact mismatch multiplied by \(W_tW_u\) is
\[
I_b=\frac12\iint [b(E_U)-b(E_V)]K(U,V)\,d\mu(U)d\mu(V),
\]
with the factor \(1/2\) from exchange antisymmetry. This uses the complete native marks.

### Exact projection with the original measure

Freeze all but one SU(2) gauge link. Its original Wilson action is \(E=A-B\cos\theta\) around its staple center (the sum of SU(2) staple matrices has the quaternionic form; a zero staple gives \(B=0\)). Let \(P_e\) be conditional expectation with respect to the actual collar×Wilson law given the frozen links and the action \(E\). At nonzero \(B\) this is angular averaging on the actual fixed-\(\theta\) sphere with the collar conditional, not with a substituted spherical measure. At \(B=0\) it is entire-link collar conditional. Degenerate zero-measure fibers are immaterial by disintegration. It is an orthogonal projection on \(L^2(d\mu)\), a contraction on \(L^1(d\mu)\), preserves mass and fixes every measurable function of \(E\). It does not have to be implemented by differentiating a discontinuous cap.

For any ordered finite composition \(P\) of these link expectations, replace both original \(\tau_i\) by \(P\tau_i\) in the wedge above. Each signed action pushforward and each \(W_i\) is unchanged, as tested against every bounded action function. This follows one projection at a time (the final product need not be self-adjoint). Let \(K_P=(P\tau_t)\wedge(P\tau_u)\), with \(f\wedge g(U,V)=f(U)g(V)-g(U)f(V)\). At the next projection \(\tilde K=(P_e\otimes P_e)K_P\) because the two histories are independent before multiplying their raw marks. Conditional Jensen shows monotonicity
\[
 C(P_eP)\le C(P),\qquad C(P)=\tfrac12\iint |E_U-E_V|\,|K_P(U,V)|\,d\mu(U)d\mu(V).
\]
Both action variables are fixed on the joint conditioning. Hence \(|I_b|\le\mathrm{Lip}(b)\,C(P)\) at any depth, an a posteriori deterministic cost retaining signed angular cancellation. It is strictly sharper when angular fiber averaging cancels signs of the wedge on some distinct-action fibers. Substitution in the signed Ward criterion: if \(H\) is the original residual contrast and \(q_t-q_u>0\), then
\[
|H|+\mathrm{Lip}(b)C(P)/(W_tW_u)<q_t-q_u
\]
implies strictly negative Ward cross, at its original normalized margin. No mixing time or uniform bound is implied. One still has to prove the a posteriori inequality, the actual lower current margins, and the residual contrast at the prescribed coupling.

### Quotient-free continuous flux variant

On product Haar write a decomposition \(\chi(U)\chi(V)K=\mathcal D_\beta J+R\), with \(\mathcal D_\beta J=\operatorname{div}_H J-\beta J(E_U+E_V)\), smooth or weak zero-flux so integration by parts is legal. Both \(J\) and \(R\) may be antisymmetrized under history swap, preserving the equation. With \(dM=e^{-\beta(E_U+E_V)}dH(U)dH(V)\), the exact identity is
\[
 I_b=-\tfrac12\int [b'(E_U)J_U E_U-b'(E_V)J_V E_V]\,dM
   +\tfrac12\int[b(E_U)-b(E_V)]R\,dM .
\]
Thus a tangent flux contributes nothing; a transverse flux is priced by its smooth action derivative and the residual by the paired energy gap, not by the full action range. All collar derivatives must be retained if the collar is absorbed into \(J\). An explicit action-tangent local Haar direction is \((XE)Y-(YE)X\) with left-invariant generator fields \(X,Y\), whose Haar divergence is \(-[X,Y]E\) and which uses no division by a gradient. The decomposition is a sufficient certificate, not an assertion that the true marks admit small residual. Both variants preserve the original action and contact terms; neither proves the physical sign or changes score.

Fixture (discrete exact analog of the projection identities, not a physical overlap integral): 22,000 BigInt assertions, 1,637 strict wedge-cost contractions.

```js
const w=Array.from({length:9},(_,i)=>BigInt(i%3+1));
const E=[0n,1n,5n], e=i=>E[Math.floor(i/3)], b=[3n,-1n,7n];
const abs=x=>x<0n?-x:x, sum=a=>a.reduce((u,v)=>u+v,0n);
function P(a,z){const m=a.map(x=>15n*x);for(let k=0;k<3;k++){
 const i=3*k+z, j=i+1; m[i]=m[j]=15n*(w[i]*a[i]+w[j]*a[j])/(w[i]+w[j]);
}return m}
function F(a,g){return sum(a.map((x,i)=>w[i]*x*g(i)))}
function K(f,g){let c=0n,q=0n,v=0n;
for(let i=0;i<9;i++)for(let j=0;j<9;j++){
 const h=w[i]*w[j]*(f[i]*g[j]-g[i]*f[j]); let B=b[Math.floor(i/3)], C=b[Math.floor(j/3)];
 c+=abs(e(i)-e(j))*abs(h);q+=B*h;v+=(B-C)*h;
}
return [c,q,v]}
let checks=0,strict=0;
function ck(x){if(!x)throw Error('fails at '+checks);checks++}
for(let s=0;s<500;s++){
 let f=w.map((_,i)=>BigInt((7*i+31*s+3*i*s)%43-21)),g=w.map((_,i)=>BigInt((13*i+11*s+7*i*s)%31-15));
 for(let z of [0,1,0,1]){
 const scale=15n, a=P(f,z),b0=P(g,z);
 for(let t of E){ck(F(a,i=>BigInt(e(i)<=t))===scale*F(f,i=>BigInt(e(i)<=t)));ck(F(b0,i=>BigInt(e(i)<=t))===scale*F(g,i=>BigInt(e(i)<=t)))}
 const [c,q,v]=K(f,g),[C,Q,V]=K(a,b0);
 ck(v===2n*q);ck(Q===scale*scale*q);ck(V===2n*Q);
 ck(C<=scale*scale*c);ck(abs(v)<=4n*c); if(C<scale*scale*c)strict++;
 f=a; g=b0;
 }
}
console.log({checks,strict});
```

### Three computable symmetric Gram moments

Let \(\lambda=d\mu/\mu(1)\) and \(z=(P\tau_t,P\tau_u)^T\), with each component real. Define \(G_j=\mathbb E_\lambda[E^j zz^T]\), \(j=0,1,2\). Direct bilinear expansion gives
\[
 \mathbb E_{\lambda^{\otimes2}}[(E_U-E_V)^2K_P^2]
 =2\operatorname{tr}(\operatorname{adj}G_0\,G_2)-4\det G_1 .
\]
Thus the paired cost is at most \(\mu(1)^2/2\) times the square root above. When \(G_0\) is singular the wedge vanishes a.e. If positive, whiten and set \(A=G_0^{-1/2}G_2G_0^{-1/2}\), \(B=G_0^{-1/2}G_1G_0^{-1/2}\). Dividing the squared expectation by \(2\det G_0\) gives
\[
 \operatorname{tr}(A-B^2)+(\lambda_1(B)-\lambda_2(B))^2.
\]
Here \(A-B^2\) is the Gram of the leakage of energy multiplication out of the span of the marks, hence positive semidefinite. The other term is the range of its compression squared. This separates checkable sources of paired mismatch and is invariant under shifting the energy by a constant. For a profile of the action density \(h(E/N^4)\), the Lipschitz factor multiplying the cost is \(\mathrm{Lip}(h)/N^4\). No statement about the actual values of the moments follows.

500 independent BigInt Gram fixture checks:

```js

let n=0;
const E=[0n,1n,5n,-3n,7n],w=[1n,2n,7n,4n,3n];
const sum=a=>a.reduce((u,v)=>u+v,0n);
function det([a,b,c]){return a*c-b*b}
for(let s=0;s<500;s++) {
 const f=w.map((_,i)=>BigInt((19*i+7*s+3*i*s)%43-21));
 const g=w.map((_,i)=>BigInt((13*i+11*s+7*i*s)%31-15));
 const G=j=>[[f,f],[f,g],[g,g]].map(([a,b])=>sum(w.map((v,i)=>v*E[i]**BigInt(j)*a[i]*b[i])));
 const [a0,b0,c0]=G(0), [a2,b2,c2]=G(2);
 const K=sum(w.flatMap((u,i)=>w.map((v,j)=>u*v*(E[i]-E[j])**2n*(f[i]*g[j]-f[j]*g[i])**2n)));
 if(K!==2n*(c0*a2+a0*c2-2n*b0*b2)-4n*det(G(1)))throw Error('Gram');
 n++;
}
console.log(n);

```
