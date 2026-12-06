# C15: exact local activity cumulants of the mixed-Weyl scalar

Keep the actual gauge data, physical noise and charge-compatible retained frame from the 13:12 packet. Only as an auxiliary probe attach nonnegative pair-specific strengths \(\tau_i\) in that same frame; the literal noise evaluation is the point with every \(\tau_i=(bc_b)^{-1}\). Write \(a_i=\tau_i/(1+\tau_i)\) and denote the activity matrices on the two chiralities by \(A=\sum_{i+}a_iP_i,\ B=\sum_{j-}b_jQ_j\), for whole charge-pair projectors. Normalize by the known positive contact scalar \(\prod_i(1+\tau_i)\); common noise factors cancel as before. No mass is added to the gauge law.

## Regular fixed-field signed responses

On an invertible fine field, the normalized scalar in vacuum units has logarithm
\[
 L(A,B)=\tfrac12\log\det(I+A^{1/2}M B M^\dagger A^{1/2}),\qquad M=P_+D^{-1}P_- .
\]
This follows from the oriented block determinant using the exact identity chiral contact. Zero activities or rank-deficient \(M\) cause no problem. Put \(N=MBM^\dagger\), \(F=N(I+AN)^{-1}=(I+NA)^{-1}N\), \(G=(I+NA)^{-1}M\). \(F\) is Hermitian positive. Differentiation of the actual determinant gives
\[
 \partial_{a_i}L=\tfrac12\operatorname{tr}(P_iF),\quad
 \partial_{a_i}\partial_{a_k}L=-\tfrac12\|P_iFP_k\|_{\rm HS}^2,\quad
 \partial_{a_i}\partial_{b_j}L=\tfrac12\|P_iGQ_j\|_{\rm HS}^2.
\]
Indeed \(\mathrm d_AF=-F(\mathrm dA)F\) and \(\mathrm d_BF=(I+NA)^{-1}M(\mathrm dB)M^\dagger(I+AN)^{-1}\). The analogous minus derivatives follow by symmetry. Integrate these exact Hessians over an activity rectangle to obtain submodular same-chirality increments and supermodular opposite-chirality increments at each regular field with no perturbative truncation. The integral for disjoint opposite increments is half the integral of \(\|(\Delta A)^{1/2}G(\Delta B)^{1/2}\|_{\rm HS}^2\).

For \(X=A^{1/2}MB^{1/2}\), \(A^{1/2} G B^{1/2}=(I+XX^\dagger)^{-1}X\) has singular values \(\sigma/(1+\sigma^2)\le1/2\), whereas \(A^{1/2}FA^{1/2}=XX^\dagger(I+XX^\dagger)^{-1}\) is a contraction. Hence each plus pair has
\[
 \sum_j a_i b_j\,\partial_{a_i}\partial_{b_j}L\le \operatorname{rank}(P_i)/8,\qquad
 \sum_k a_i a_k\,|\partial_{a_i}\partial_{a_k}L|\le\operatorname{rank}(P_i)/2.
\]
At strictly positive activities the first expression is the summed opposite log-coordinate mixed derivative; for the second note the chain-rule diagonal term if using log coordinates. These are cutoff- and pair-count-uniform total influence estimates on an individual regular field, not spatial decay or gauge-averaged sign estimates.

## Positive pressure coefficients through singular fields

Work temporarily at \(0<m\le1\) in the fermion algebra, \(D_m=m+(1-m)D\), leaving the gauge fiber unchanged. With \(P=P_++P_-\), let \(B_m=PD_m^{-1}P|_{\mathrm{ran}P}\), and combine all pair activities in \(A_{\rm all}\). The normalized raw scalar (no division by \(p_0\)) is
\[
 F_m(a)=p_m\,
 \frac{\mathrm{Pf}\,[C_P(I+A_{\rm all}^{1/2}(B_m-I)A_{\rm all}^{1/2})]}{\mathrm{Pf}(C_P)} .
\]
Here \(C_P\) is the unitary charge matrix of the retained frame and \(p_m\) is the original-mass-shifted vacuum Pfaffian. To see the identity for \(a_i\in[0,1)\), the determinant lemma yields \(I+\tau^{1/2}B_m\tau^{1/2}\); conjugate by \((I+\tau)^{-1/2}\) and let \(a_i=\tau_i/(1+\tau_i)\). The Pf square-root sign follows along the positive terminal path. The displayed Pf polynomial extends to all \(a_i\ge0\), because in the expansion of its alternating form each chosen free charge label must occur in an entire pair: any label not coming from an activity factor must be supplied by its own identity-contact partner. Thus each selected pair contributes exactly \(a_i\), and the polynomial is multi-affine.

By the scalar overlap spectrum,
\[
 \Re D_m^{-1}-I=
 m(1-m)(I-D^\dagger D)\,[m^2 I+(1-m^2)D^\dagger D]^{-1}\succeq0 .
\]
So \(B_m-I\) is accretive and gamma-five Hermitian, and adding its positive activity congruence to the identity gives a determinant real positive by continuity on nonnegative activities. Its oriented Pf ratio is positive, by the same path from the identity. Thus \(F_m(a)\ge0\) even for the auxiliary polynomial evaluation \(a_i>1\). For any subset \(S\), setting precisely its \(a_i=t\) and others zero gives a polynomial nonnegative for all \(t\ge0\), whose \(t^{|S|}\) coefficient is exactly the multiaffine coefficient of \(S\). That coefficient is nonnegative (whether it vanishes or not). Values at fixed \(a_i\in(0,1)\) are the original raw finite Pfaffian entries with a fixed positive terminal, divided only by known Gaussian constants; they converge as \(m\downarrow0\) through every singular configuration. Evaluating at a finite multiaffine interpolation grid in this open cube gives coefficientwise convergence. The massless actual scalar therefore has nonnegative activity coefficients on the literal regular and singular gauge histories. Integration over the original pre-Pf gauge fiber preserves this positivity.

Consequently the original gauge-integrated unmarked scalar has a positive polynomial expansion \(\mathcal Z(a)=\sum_S w_S\prod_{i\in S}a_i\). Dividing by the unchanged original vacuum normalization does not affect its log derivatives. For positive activities, normalize the summands as a probability on subsets; \(\partial_{\log a_i}\log\mathcal Z=\Pr(i\in S)\) and \(\partial_{\log a_i}\partial_{\log a_j}\log\mathcal Z=\operatorname{Cov}(1_{i\in S},1_{j\in S})\). This supplies true connected coefficients for the integrated scalar but does not preserve the regular fixed-field signs after gauge mixing, and does not supply the needed physical spatial decay or pressure magnitude. The charge-pair occupancy is a mathematical representation, not a changed gauge measure.

The standalone modular fixture differentiates the independently expanded two-by-two determinant using two commuting nilpotent derivative tags; both spin partners are included as two identical real copies, so the half-log equals the logarithm of one copy. It checks the signed HS and first derivative formulas for every pair and both identical/distinct tags. 57,536 exact assertions on 1,798 nonexceptional fixtures. Algebra test only; no main gate or score change.

```js
const p=1009, mod=x=>(x%p+p)%p;
function inv(x){x=mod(x); if(!x) throw Error('zero');let a=1,n=p-2;while(n){if(n&1)a=mod(a*x);x=mod(x*x);n>>=1;}return a}
function dmul(a,b){let c=[0,0,0,0];for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(!(i&j))c[i|j]=mod(c[i|j]+a[i]*b[j]);return c}
const ds=(a,s)=>a.map(x=>mod(x*s)), da=(a,b)=>a.map((x,i)=>mod(x+b[i])), v=(x)=>[mod(x),0,0,0];
const mm=(a,b)=>a.map(r=>b[0].map((_,j)=>mod(r.reduce((z,x,k)=>z+x*b[k][j],0))));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j])), I=[[1,0],[0,1]], ad=(a,b)=>a.map((r,i)=>r.map((x,j)=>mod(x+b[i][j])));
const diag=a=>[[a[0],0],[0,a[1]]];
const det=a=>mod(a[0][0]*a[1][1]-a[0][1]*a[1][0]);
const mi=a=>det(a)?[[a[1][1],-a[0][1]],[-a[1][0],a[0][0]]].map(r=>r.map(x=>mod(x*inv(det(a))))):null;
let count=0, cases=0;
for(let s=0;s<1800;s++){
 const M=[[3+s*s,8+19*s],[7+23*s,1+11*s*s]].map(r=>r.map(mod)), x=[1+(11*s)%31,2+(17*s)%41,4+(23*s)%71,7+(29*s)%73];
 const N=mm(mm(M,diag(x.slice(2))),tr(M)), U=mi(ad(I,mm(N,diag(x.slice(0,2))))), NT=mm(mm(tr(M),diag(x.slice(0,2))),M), V=mi(ad(I,mm(NT,diag(x.slice(2)))));
 if(!U||!V)continue;
 const F=mm(U,N), FT=mm(V,NT), G=mm(U,M); cases++;
 for(let i=0;i<4;i++)for(let j=0;j<4;j++){
  let a=x.map(v);a[i][1]=1;a[j][2]=1;
  let D=v(1);
  for(let k=0;k<2;k++)for(let l=0;l<2;l++) D=da(D,ds(dmul(a[k],a[2+l]),M[k][l]**2));
  D=da(D,ds(a.reduce(dmul,v(1)),det(M)**2));
  const l1=mod(D[1]*inv(D[0])), l2=mod(D[3]*inv(D[0])-D[1]*D[2]*inv(D[0])**2);
  const ref1=i<2?F[i][i]:FT[i-2][i-2];
  const ref2=i<2&&j<2?-(F[i][j]**2):i>=2&&j>=2?-(FT[i-2][j-2]**2):i<2?G[i][j-2]**2:G[j][i-2]**2;
  if(l1!==ref1||l2!==mod(ref2))throw Error([s,i,j,l1,l2,ref1,ref2]);
  count+=2;
 }
}
console.log({count,cases});
```

## Exact index grading of the local scalar coefficients

At fixed \(U\) the coefficient on a selected subset \(S\) is, before the mass limit, \(p_m\) times the Pfaffian of the restriction of \(C_P(B_m-I)\) to the charge pairs in \(S\), divided by the retained charge Pfaffian on these pairs. This follows by filling the other pairs with their contact term. Let \(h_\pm\) be the complex dimensions of the respective chiral kernels and \(\Pi\) the fine zero projector. In the finite-field expansion
\[
 B_m-I=(m^{-1}-1)P\Pi P+P[D^+-(I-\Pi)]P+o_U(1),
\]
only order \(m^{-h/2}\), \(h=h_++h_-\), can contribute after multiplication by \(p_m\sim m^{h/2}|p_\perp|\); higher pole coefficients vanish because the projected zero form has rank at most \(h\). The full kernel wedge uses exactly \(h_+\) plus and \(h_-\) minus labels, as the charge convention preserves the eigenspaces. The remaining skew form is opposite-chirality by gamma-five Hermiticity and the exact contact identity; it supplies equal numbers of each. Thus a nonzero \(S\)-coefficient has
\[
 2|S_\pm|\ge h_\pm,\qquad |S_+|-|S_-|=(h_+-h_-)/2.
\]
A deficient projected chirality rank forces zero. In particular on regular fields only balanced subsets occur; the usual determinant is invariant under \(A\mapsto tA,\ B\mapsto t^{-1}B\). Integrated polynomial coefficients are still positive sector contributions, but estimating the sector masses/native spatial cumulants is a separate task.

## Exact total intrinsic covariance, including saturated singular fields

Let \(\sigma_i=+1\) or \(-1\) be the chirality of pair \(i\) in the whole frame, and use one symbol \(a_i\) for its activity. At \(m>0\), set \(K_m=B_m-I\) and \(F=K_m(I+A_{\rm all}K_m)^{-1}\). The resolvent identity and \(\Gamma A_{\rm all}\Gamma=A_{\rm all}\) show \(\Gamma F\Gamma=F^\dagger\), even when \(F\) is not Hermitian. Hence, directly differentiating the common oriented half-log determinant, for all \(i,j\),
\[
 \partial_{a_i}\partial_{a_j}\log F_m(a)
 =-\tfrac12\operatorname{tr}(P_i F P_j F)
 =-\tfrac12\sigma_i\sigma_j\|P_i F P_j\|_{\rm HS}^2
\]
at positive activities. The \(\log p_m\) term has no activity derivative. Coefficientwise convergence gives these signs for the massless fixed-field scalar wherever it is positive, including genuinely saturated singular fields. Fields with an identically zero scalar do not participate in its integrated tilt. For \(i\ne j\), the mixed \(\log a\) derivative is this derivative times \(a_i a_j\), so it has the announced sign also as an occupancy covariance.

Crucially, at **any** fixed field with nonzero weight, \(\sum_j\sigma_j I_j=(h_+-h_-)/2\) almost surely in the weighted coefficient distribution, by exact index grading. Therefore \(\sum_j\sigma_i\sigma_j\operatorname{Cov}_U(I_i,I_j)=0\). Every distinct-pair term on this sum is nonpositive, with absolute value equal to the magnitude of the corresponding unweighted covariance. The diagonal is \(\operatorname{Var}_U(I_i)\), and we obtain the stronger identity
\[
 \sum_j|\operatorname{Cov}_U(I_i,I_j)|
 =2\operatorname{Var}_U(I_i)\le\tfrac12 .
\]
Thus the intrinsic fermionic scalar covariance is uniformly row-summable in the full retained rank, including exact zero-mode strata. Its gauge-integrated analogue is the law of total covariance, with scalar-tilted **original** gauge histories:
\[
 \operatorname{Cov}(I_i,I_j)
 =\mathbb E_{\rm tilt}\operatorname{Cov}_U(I_i,I_j)
   +\operatorname{Cov}_{\rm tilt}(\Pr_U(i\in S),\Pr_U(j\in S)).
\]
The first term has absolute row sum at most \(1/2\) by Jensen. The second term is the precise native connected gauge supplier still needed. In particular this does not assert a row-summable full gauge-integrated scalar log, decay in distance, or a new score.

Another 800 exact BigInt comparisons verify the intrinsic row identity and the probability-scaled variance bound on positive rational activity-weighted fixtures.

```js
// Positive real coefficient fixture for the absolute covariance row sum.
let checks=0;
for(let s=1n;s<=100n;s++){
 const m=[[1n+s,2n+s*s],[3n+5n*s,7n+s*s]],a=[2n+s,3n+s%7n,4n+s%13n,6n+s%11n];
 const terms=[[0,1n],[5,a[0]*a[2]*m[0][0]**2n],[9,a[0]*a[3]*m[0][1]**2n],[6,a[1]*a[2]*m[1][0]**2n],[10,a[1]*a[3]*m[1][1]**2n],[15,a.reduce((v,w)=>v*w,1n)*(m[0][0]*m[1][1]-m[0][1]*m[1][0])**2n]];
 const z=terms.reduce((v,[_,w])=>v+w,0n), sub=(i,j=i)=>terms.reduce((v,[S,w])=>v+((S&(1<<i))&&(S&(1<<j))?w:0n),0n), abs=x=>x<0n?-x:x;
 for(let i=0;i<4;i++){
  const row=Array.from({length:4},(_,j)=>sub(i,j)*z-sub(i)*sub(j));
  if(row.reduce((v,x)=>v+abs(x),0n)!==2n*row[i]||8n*row[i]>2n*z*z)throw Error('covariance');
  checks+=2;
 }
}
console.log(checks);
```
