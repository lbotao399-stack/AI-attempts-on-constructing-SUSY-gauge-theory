# X3/C14: native coercive-core spectral leverage and localized pressure insertions

Work with the actual AP overlap \(D\), \(H=D^\dagger D\), and a gauge-dependent native coercive cell \(\Omega\) with singular bound \(\nu=s_{\min}(D\Pi_\Omega)>0\). Write \(C_r=\Pi_{\{d(\cdot,\Omega^c)\ge r\}}\), \(E_s=\mathbf1_{[0,s]}(\sqrt H)\), and \(\epsilon=C\nu^{-1}\exp(-c\nu r)\). The actual normalized overlap has \(\nu\le1\). Then the hybrid Dirichlet inequality at 13:12 gives the fixed-history operator bound
\[
 \|C_r E_s\|=\|E_s C_r\|
 \le \min(1,Cs/\nu+\epsilon).
\]
Indeed substitute \(v\in\operatorname{ran}E_s\) into that inequality. The full original Dirac source \(Dv\) costs at most \(s\|v\|\); the exponential exterior weight is bounded by one. No assertion of coercive cell existence or random cell measure has been used. For every unit row \(g\) in the core, its probability spectral measure \(\sigma_g\) for \(\sqrt H\) has \(F_g(t)=\sigma_g([0,t])\le\min(1,A t^2+B)\), \(A=C'/\nu^2\), \(B=2\epsilon^2\), including its atom at zero.

For any decreasing nonnegative differentiable \(f\) with \(f(\infty)=0\),
\[
 \langle g,f(\sqrt H)g\rangle=\int_0^\infty F_g(t)(-f'(t))\,dt .
\]
This is Tonelli applied to \(f(s)=\int_s^\infty-f'(t)dt\), including \(s=0\). Consequently the **native filtered soft moment**, on the same gauge history and original source geometry, satisfies
\[
 \big\| C_r\,\mu^{2k}(H^k+\mu^{2k})^{-1} C_r\big\|
 \le \min(1,\,B+2A\mu^2),\qquad k\ge2 .
\]
The second term follows from \(\int t^2(-f')=2\int t f(t)dt\le \mu^2(1+1/(k-1))\): below \(\mu\) use \(f\le1\), above use \(f\le(\mu/t)^{2k}\). For a finite-rank native source frame \(P\le C_r\) the corresponding trace is bounded by \(\operatorname{rank}(P)\) times that number. It remains a source-local moment, not an upper bound on the whole-lattice soft occupation. For \(\Omega,\nu\) measurable in the actual gauge history this inequality can be integrated against *any of the original positive tilts*, including an undivided source pressure. A certified-good subset retains the displayed bound; on its complement one must pay the full actual tilted bad-event mass. For variable \(\nu,\Omega\), use the true source overlap and integrate the resulting number rather than changing the gauge law.

Two other choices of \(f\) give a native core upper bound for first and second inverse powers:
\[
 \begin{split}
 \|C_r(H+\mu^2)^{-1/2}C_r\|&\le C'/\nu+B/\mu,\\
 \|C_r(H+\mu^2)^{-1}C_r\|&\le C'\nu^{-2}[1+\log(1+\nu^2/\mu^2)]+B/\mu^2 .
 \end{split}
\]
Split the integral at \(\nu\), taking the trivial CDF bound above it. Below \(\nu\), the first derivative weighted by \(t^2\) is bounded by one, and for the second by \(2t/(t^2+\mu^2)\). Constants above do not depend on the gauge volume/cutoff apart from the actual local \(\nu,r\). These estimates retain the truly-soft compensation \(B\); dropping it would incorrectly assert suppression independent of the distance to the boundary.

For the regular part of the C15 scalar one may apply this to the actual compressed hard contact-subtracted resolvent. Let \(P\le C_r\) be the true retained frame and \(K_{\ge\delta}=P \mathbf1_{[\delta,\infty)}(\sqrt H)(D^{-1}-I)P\) on invertible histories, with \(D^+\) used on the same high spectral window through zeros. This is skew-Hermitian, since \(\Re D^{-1}=I\) on the regular spectrum. Its magnitude is \(1_{s\ge\delta}\sqrt{s^{-2}-1}\le\sqrt2(s^2+\delta^2)^{-1/2}\). Polar Cauchy–Schwarz sandwiches its compression norm by the compressed absolute-value norm. Thus
\[
 \|K_{\ge\delta}\|\le \sqrt2(C'/\nu+B/\delta),
 \quad
 \tfrac12\log\det(I+\alpha K_{\ge\delta})
 \le C\,\alpha^2\operatorname{rank}(P)(\nu^{-1}+B/\delta)^2 .
\]
For a fixed physical frame this supplies a genuine same-history bound on its native hard determinant factor; it does not declare it to be the full scalar. If \(D\) is invertible the absolute change from adding the remaining compressed skew soft part is at most \((\alpha/2)\|K_{<\delta}\|_1\), by integrating the logarithm along the straight skew-Hermitian path (all resolvents contract). In singular histories apply the hard bound to the post-saturation subframe from 13:12, with the exact radical volume and separate soft transition retained. No pressure estimate or cutoff abundance is inferred unless the soft and bad-event contributions are bounded in the actual law.

The following exact fixture checks Stieltjes summation and the native-envelope soft estimate in synthetic finite spectral data, not native gauge histories. 63,600 exact rational assertions.
```js
// Synthetic finite spectral measures; all comparisons exact.
const abs=x=>x<0n?-x:x,gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
const Q=(n,d=1n)=>{let g=gcd(n,d);return [n/g,d/g]};
const add=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
const neg=x=>[-x[0],x[1]], sub=(x,y)=>add(x,neg(y));
const mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]);
const le=(x,y)=>x[0]*y[1]<=y[0]*x[1];
const pw=(x,n)=>Q(x[0]**n,x[1]**n);
const inv=x=>Q(x[1],x[0]);
const min=(x,y)=>le(x,y)?x:y, O=Q(0n), I=Q(1n);
let checks=0;
const ck=x=>{if(!x)throw Error(checks);checks++};
for(let d=4n;d<=13n;d++)for(let n=1n;n<=d;n++)for(let e=0n;e<5n;e++)for(let m=1n;m<5n;m++)for(let k=2n;k<=4n;k++){
 const nu=Q(n,d), eps=Q(e,13n), mu=Q(1n,m*d), a=pw(inv(nu),2n);
 const s=Array.from({length:Number(d)+1},(_,i)=>Q(BigInt(i),d));
 const B=s.map((x,i)=>i===s.length-1?I:mul(Q(BigInt((i+Number(e))%3+4),6n),min(I,add(eps,mul(a,pw(x,2n))))));
 // Monotonize CDF, preserving upper envelope.
 for(let i=1;i<B.length;i++)if(le(B[i],B[i-1]))B[i]=B[i-1];
 const F=s.map(x=>inv(add(I,pw(mul(x,inv(mu)),2n*k))));
 let direct=O,tel=F.at(-1);
 for(let i=0;i<s.length;i++){
   direct=add(direct,mul(sub(B[i],i===0?O:B[i-1]),F[i]));
   if(i+1<F.length)tel=add(tel,mul(B[i],sub(F[i],F[i+1])));
   ck(le(B[i],add(eps,mul(a,pw(s[i],2n)))));
 }
 ck(le(direct,tel)&&le(tel,direct));
 ck(le(direct,add(eps,mul(Q(2n),mul(a,pw(mu,2n))))));
}
console.log(checks);
```

## Direct above-vacuum core pressure transfer, including singulars

Use the spectral split at a positive \(\delta\), and put \(\kappa=\min(1,C\delta/\nu+\epsilon)\) and \(\widehat\mu=\sqrt2\,\alpha\kappa^2\), with \(\epsilon\) as above (enlarge its fixed constant if needed). Consider the original normalized terminal scalar \(\mathcal T_P\) for a mixed-Weyl charge frame \(P\le C_r\), \(\alpha=(bs_b)^{-1}\), with retained complex rank \(d\); the auxiliary strength does not change gauge history. Let \(s_i\) be the fine full singular list, counting both charge partners. The following upper bound applies on every gauge history satisfying the actual core bound, through spectral zeros:
\[
 \mathcal T_P\le \exp\!\big[C\alpha^2 d(\nu^{-1}+B/\delta)^2\big]
 \prod_{s_i\ge\delta}s_i^{1/2}
 \prod_{0\le s_i<\delta}(s_i^2+\widehat\mu^2)^{1/4}.
\]
If desired only the \(d-h\) smallest nonzero soft factors need doping on a stratum of kernel dimension \(h\le d\); \(h>d\) makes the scalar zero. Exact zero singular values each cost \(\widehat\mu^{1/2}\). Thus no auxiliary cost is paid on the ultraviolet spectrum, and the truly-soft auxiliary mass is reduced to the actual squared core leverage, on a coercive core with \(\delta/\nu+\epsilon\ll1\).

Proof on invertible fields: on the genuine retained range write skew contact-free \(K=K_h+K_s\) for high and low soft (threshold shared with the displayed formula). Since \(F(K)=|\det(I+\alpha K)|^{1/2}=\det(I+\alpha^2 K^*K)^{1/4}\), the inequalities \(K^*K\le2(K_h^*K_h+K_s^*K_s)\) and \(\det(I+A+B)\le\det(I+A)\det(I+B)\) for \(A,B\succeq0\) bound it by the product of the two inflated quadratic determinants. The latter follows by Sylvester's identity and \(B^{1/2}(I+A)^{-1}B^{1/2}\le B\). Price the hard determinant by the estimate above, and the soft determinant by consecutive singular values via \(\sigma_j(K_s)\le\kappa^2\sigma_j(1_{(0,\delta)}(\sqrt H)(D^+-I))\le \kappa^2/s_j\), counting only positive soft values in ascending order. This uses \(K_s=(PE_{(0,\delta)})(D^+-I)(E_{(0,\delta)}P)\), with each outer map norm bounded by \(\kappa\). Multiplying by \(p_0\) restores every unmodified high singular factor. Through zeros use the exact 13:12 saturated formula: after removing projected radical directions, \(K\) is compressed to a subframe still inside the core, rank \(d-h\). The positive radical factor \(\alpha^{h/2}\sqrt{\det(R^*PR)}\le(\alpha\epsilon^2)^{h/2}\le\widehat\mu^{h/2}\) supplies precisely the zero factors, and rank loss gives zero. There is no separate division by a massless Pfaffian. The core-good estimate must still be integrated under the real same-history pressure, with bad events supplied separately; no unconditional bound is proved.

The following checker adds 2,880 exact determinant comparisons for the split inequality (synthetic integer skew data, not the gauge measure).
```js
// Core split determinant inequalities on exact synthetic skew matrices.
function det(a){if(!a.length)return 1n;return a[0].reduce((v,x,j)=>v+(j%2?-1n:1n)*x*det(a.slice(1).map(r=>r.filter((_,k)=>j!==k))),0n);}
const ids=Array.from({length:4},(_,j)=>j);
const A=(X,t)=>ids.map(i=>ids.map(j=>(i===j?1n:0n)+t*ids.reduce((v,k)=>v+X[k][i]*X[k][j],0n)));
const sum=(X,Y)=>X.map((r,i)=>r.map((x,j)=>x+Y[i][j]));
const fill=(s,t)=>ids.map(i=>ids.map(j=>{const u=Math.min(i,j),v=Math.max(i,j);return i===j?0n:BigInt((i<j?1:-1)*(((s+u+3)*(v+t+2)+u*v*(s+t)+3*t*u*u)%9-4));}));
let n=0;
for(let s=0;s<40;s++)for(let t=0;t<24;t++){
 const X=fill(s,t),Y=fill(t+11,s+7),U=A(X,2n),V=A(Y,2n);
 const W=U.map((r,i)=>r.map((x,j)=>x+V[i][j]-(i===j?1n:0n)));
 const d0=det(A(sum(X,Y),1n)),d1=det(W),d2=det(U)*det(V);
 if(!(1n<=d0&&d0<=d1&&d1<=d2))throw Error([s,t]);n+=3;
}
console.log(n);
```
