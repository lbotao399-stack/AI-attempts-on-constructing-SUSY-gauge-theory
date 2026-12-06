# C15: native gauge covariance as occupancy-conditioned reader transport

Use the original gauge fiber with its original pre-Pf measure \(d\nu\), actual retained pair projector \(P=\sum_iP_i\), and common noise terminal \(\tau=(bc_b)^{-1}\), with \(\alpha=\tau/(1+\tau)\). Let \(F(U)\) be the raw normalized terminal scalar and \(\pi(dU)=F(U)d\nu/\int Fd\nu\) its exact scalar tilt. Exclude no gauge histories by hand: \(F=0\) has zero \(\pi\)-mass. For \(F>0\), \(A_U=D_U+\tau P\) is invertible even if \(D_U\) is singular, since its Pfaffian is nonzero. All quantities below are defined directly on the actual tilt support.

By the positive pair-activity expansion, the conditional probability \(p_i(U)\) that pair \(i\) is occupied is \(\alpha_i\partial_{\alpha_i}\log F\), evaluated at all \(\alpha_i=\alpha\). Allow a separate strength \(\tau_i\) before differentiation so that its matching Gaussian factor is \((1+\tau_i)^{-1}\). Since \(d\tau_i/d\alpha_i=(1-\alpha_i)^{-2}\), the determinant derivative gives exactly
\[
 p_i(U)=\tfrac12\tau(1+\tau)\operatorname{tr}(P_iA_U^{-1})-\tau .
\]
The trace is real by gamma-five Hermiticity on \(P_i\). No massless inverse or division by the uncontacted vacuum occurs. An oriented charge-compatible transport to a common paired frame can be used to compare different histories with the same outer retained dictionary: replace \(D_V\) by its conjugate under that transport, which includes any genuine frame change. No assertion that an arbitrary such transport is local.

For two histories read in a common paired frame, the resolvent identity and trace duality give
\[
 d_{\rm occ}(U,V):=\sum_j|p_j(U)-p_j(V)|
 \le \tfrac12\tau(1+\tau)
 \left\|P A_U^{-1}(D_V-D_U)A_V^{-1}P\right\|_1 .
\]
Indeed signs of the real traces define a test operator \(\sum_j \operatorname{sgn}(p_j(U)-p_j(V))P_j\), of operator norm at most 1 independent of frame rank. This is a two-endpoint estimate for actual terminal readers; it does not require a nonsingular interpolating path. If \(D_V-D_U=\sum_{\ell}s_\ell x_\ell y_\ell^*\) is any summable rank-one decomposition (the coefficients may be complex, in which case use \(|s_\ell|\)), the trace-norm right side is at most \(\sum_\ell |s_\ell|\|PA_U^{-1}x_\ell\|\|PA_V^{-*}y_\ell\|\) times the same prefactor. Thus an actual single-link kernel variation can be priced by both original terminal readers instead of multiplying a worst-case inverse norm by the entire frame rank.

Set \(m_i=\int p_i d\pi\). For \(0<m_i<1\) the occupancy-conditioned gauge laws are exactly
\[
 d\pi_i^1=\frac{p_i}{m_i}d\pi,\qquad
 d\pi_i^0=\frac{1-p_i}{1-m_i}d\pi,\qquad
 \operatorname{Cov}_\pi(p_i,p_j)=m_i(1-m_i)(\pi_i^1p_j-\pi_i^0p_j).
\]
If \(m_i=0\) or 1 the row is zero. For any coupling \(\Gamma_i\) of these two actual tilted conditionals, the absolute gauge covariance row obeys
\[
 \sum_j|\operatorname{Cov}_\pi(p_i,p_j)|
 \le m_i(1-m_i)\int d_{\rm occ}(U,V)\,d\Gamma_i .
\]
A useful exact refinement is to split their common measure by the smaller density and couple that component identically; only unmatched mass \( {\rm TV}(\pi_i^1,\pi_i^0)=\mathbb E_\pi|p_i-m_i|/[2m_i(1-m_i)] \) then incurs a reader cost. This preserves the actual original tilt, without independent gauge replicas posing as a matching coupling.

Combining with 13:42's intrinsic fermionic row sum at most \(1/2\), a cutoff-uniform terminal reader transport budget in the exact occupancy coupling would suffice for a full connected activity row bound. Positive bulk terminal pressure alone, or controlling only the massless uncontacted gauge law, does not supply such a coupling. The source weighted covariance and cutoff comparison remain open; no score credit.

Replay: 81,588 exact modular checks, including 11,604 Bayes covariance identities. These fixtures use genuine rational finite GW blocks but synthetic history weights, not a gauge simulation.

```js
// Exact modular replay of occupancy derivative, resolvent and Bayes covariance.
const P=1009,md=x=>((x%P)+P)%P;
const inv=x=>{if(!md(x))throw Error('zero');let r=1,e=P-2;while(e){if(e&1)r=md(r*x);x=md(x*x);e>>=1;}return r};
const ids=[0,1,2,3],I=ids.map(i=>ids.map(j=>+(i===j)));
const mul=(X,Y)=>ids.map(i=>ids.map(j=>md(ids.reduce((s,k)=>s+X[i][k]*Y[k][j],0))));
const dif=(X,Y)=>X.map((r,i)=>r.map((a,j)=>md(a-Y[i][j])));
function inverse(A){
 const B=A.map((r,i)=>[...r,...I[i]]);
 for(let j=0;j<4;j++){let k=B.findIndex((r,i)=>i>=j&&r[j]);if(k<0)return null;[B[j],B[k]]=[B[k],B[j]];B[j]=B[j].map(v=>md(v*inv(B[j][j])));
 for(let i=0;i<4;i++)if(i!==j){const f=B[i][j];B[i]=B[i].map((z,l)=>md(z-f*B[j][l]));}
 }return B.map(r=>r.slice(4));
}
function D(t){
 if(t<0)return ids.map(i=>ids.map(j=>+(i===j&&(t===-3||t===-2&&i<2||t===-1&&i>=2))));
 const a=md(t*t*inv(1+t*t)),b=md(t*inv(1+t*t));return [[a,0,b,0],[0,a,0,md(-b)],[md(-b),0,a,0],[0,b,0,a]];
}
const pf=B=>{let C=[B[1],B[0].map(x=>md(-x)),B[3],B[2].map(x=>md(-x))];return md(C[0][1]*C[2][3]-C[0][2]*C[1][3]+C[0][3]*C[1][2]);};
const term=(B,ts)=>B.map((r,i)=>r.map((x,j)=>md(x+(i===j?ts[i>>1]:0))));
let tests=0,n=0;
function ck(x){if(!x)throw Error({tests,x});tests++}
for(let t=-3;t<15;t++)for(let u=-3;u<15;u++)for(let r=1;r<=9;r++){
 const tau=r, a=md(r*inv(1+r)), F=(B,aa)=>{let A=term(B,aa.map(x=>md(x*inv(1-x))));return md((1-aa[0])*(1-aa[1])*pf(A));};
 const cand=[t,u,t+1,u+1].map(x=>{
  const B=D(x),R=inverse(term(B,[tau,tau])),f=F(B,[a,a]);if(!R||!f)return null;
  const p=ids.slice(0,2).map(i=>md((R[2*i][2*i]+R[2*i+1][2*i+1])*inv(2)*tau*(1+tau)-tau));
  for(let j=0;j<2;j++){let z=[a,a];z[j]=0;ck(md((f-F(B,z))*inv(f))===p[j]);}
  return {B,R,f,p};
 }).filter(Boolean);
 if(cand.length<2)continue;
 const U=cand[0],V=cand[1],Y=mul(U.R,mul(dif(V.B,U.B),V.R));const X=dif(U.R,V.R);
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)ck(Y[i][j]===X[i][j]);
 const W=cand.map((e,i)=>md((i+1)*e.f)),z=md(W.reduce((a,v)=>a+v,0));if(!z)continue;
 const avg=f=>md(cand.reduce((s,e,i)=>s+W[i]*f(e),0)*inv(z));
 for(let i=0;i<2;i++)for(let j=0;j<2;j++){
  const m=avg(e=>e.p[i]),b=avg(e=>e.p[j]),a=avg(e=>e.p[i]*e.p[j]);if(!m||m===1)continue;
  const c1=md(a*inv(m)), c0=md((b-a)*inv(1-m));
  ck(md(a-m*b)===md(m*(1-m)*(c1-c0)));n++;
 }
}
console.log({tests,covariance:n});
```


## Coercive reader bound for a genuine hard–hard endpoint component

One part of the reader cost has a uniform bound on the actual overlap operator, not a hypothetical terminal inverse gap. On the scalar tilt support \(\Re A_U=D_U^\dagger D_U+\tau P\) exactly. Set \(v=A_U^{-1}D_U^\dagger z\). Taking real quadratic forms gives
\[
 \|D_Uv\|^2+\tau\|Pv\|^2=\Re\langle D_Uv,z\rangle
 \le \|D_Uv\|\|z\|.
\]
Maximizing the right side minus the squared norm yields \(\|PA_U^{-1}D_U^\dagger\|\le(2\sqrt\tau)^{-1}\). Apply the same argument to \(A_V^*\) and \(D_V^*\), using normality of \(D_V\), then adjoint it to get \(\|D_VA_V^{-1}P\|\le(2\sqrt\tau)^{-1}\). Therefore a true variation term \(D_V-D_U\) of form \(D_U^\dagger K D_V\) costs at most \((1+\tau)\|K\|_1/8\) in the preceding bound. This holds through zeros because the terminal, rather than the fine massless operator, is the invertible matrix. For hard projections of the two actual operators at positive singular thresholds \(\lambda_U,\lambda_V\), write their hard–hard component in this form with \(K=(D_U^\dagger)^+P_{\mathrm{hard},U}(D_V-D_U)P_{\mathrm{hard},V}D_V^+\), hence \(\|K\|_1\le(\lambda_U\lambda_V)^{-1}\|D_V-D_U\|_1\). The remaining two low/disagreement components are not assumed small. This estimates a sufficient native observable, not existence of the transport coupling or its full budget.
