# Ward: actual-law thermal gradient good patches with explicit collar exception

Work in the original Wilson law with the fixed smooth nonnegative plaquette-product collar and literal small-angle support \(0<\theta_{\rm cap}<\pi/2\). Each link has at most \(J\) incident plaquette factors with bounded derivatives and uniform bounded size. The conclusion concerns the original **unsigned gauge law**, not a normalized signed Ward source law. Let \(\mathcal C_b(e,f)\) be the event that all collar factors incident to either of the neighboring perpendicular links \(e,f\) exceed \(b>0\). The links are chosen to share precisely one plaquette, as for the ordinary perpendicular adjacencies at periodic widths at least three.

## Automatic thermal-chart margins

Freeze the links other than \(e\). The staples may be represented as unit quaternions \(v_1,\dots,v_j\) oriented so that the Wilson action depending on \(U_e=u\) is \(E_{\rm ext}-c\langle u,S\rangle\) for \(S=\sum_i v_i\), with fixed \(c>0\) and \(j\) bounded above and below by geometry. On the native support each staple angle from the actual \(u\) is at most \(\theta_{\rm cap}\). Thus \(\langle u,S\rangle\ge j\cos\theta_{\rm cap}\), \(\|S\|\in[j\cos\theta_{\rm cap},j]\), and \(u\) has north-pole angle \(\theta\le\theta_{\rm cap}\) from \(S/\|S\|\). The one-link gradient magnitude is \(c\|S\|\sin\theta\), hence comparable to \(\theta\) with regulator-only constants.

Between the stated perpendicular links there is only the mixed derivative of the shared plaquette. With separate adjoint rotations of the two left-trivialized tangent vectors \(X,Y\), and the insertion signs accounting for link orientation, it is a fixed nonzero constant times \(\Re(qXY)\), where \(q\) is the shared plaquette. This follows by differentiating the two factors in the cyclic plaquette trace and moving holonomies past the insertions by conjugation; the product of the remaining factors is the original trace basepoint plaquette. The two rotated gradient-orthogonal planes in \(\mathbb R^3\) have a common unit line; choose both rotated tangents \(X=Y\) there. Then \(|\Re(qXY)|=\Re q\ge\cos\theta_{\rm cap}\). This gives the mixed tangential Hessian margin everywhere on the capped support wherever both gradients are nonzero. No fixed exterior probability cost for the Hessian or staple margins is needed.

## True one-link conditional law

At fixed exterior the density on the whole link is \(W(u)e^{\beta\kappa\cos\theta}dH(u)\), with \(\kappa=c\|S\|\) in a fixed positive compact range on nonempty admissible fibers, and \(W\) the original incident-factor product. Assume \(\beta\ge\beta_b\), \(0<a\le1\) and \(A>0\).

*Small gradient.* If the fiber has no point with all its factors \(\ge b\) and \(|g_e|\le a/\sqrt\beta\), this event is empty. Otherwise any such point lies within \(C a/\sqrt\beta\) of the north pole. The original smooth factors are at least \(b/2\) on the full polar ball of radius \(\beta^{-1/2}\) centered at that pole, by uniform smoothness (increase \(\beta_b\)). Therefore the denominator is at least \(c_b e^{\beta\kappa}\beta^{-3/2}\), since \(\sin^2\theta\,d\theta\) is the radial SU(2) Haar density up to normalization and \(\cos\theta\ge1-\theta^2/2\). The small-gradient numerator is at most \(C e^{\beta\kappa}(a/\sqrt\beta)^3\). The resulting actual conditional probability is \(O_b(a^3)\).

*Large gradient.* Put \(x=1-\cos\theta\), so the actual radial Haar density is proportional to \(\sqrt{x(2-x)}dx\). On the event with incident collar margins, map
\[
 x'=x-\tfrac12\min(x,\delta_b),\qquad \omega'=\omega
\]
in the polar angular coordinate. Here \(0<\delta_b\le1\) is fixed sufficiently small. The spherical displacement is at most \(C\sqrt{\delta_b}\) (integrate \(d\theta=dx/\sqrt{x(2-x)}\)), so every incident factor at the image is at least \(b/2\). The map is injective, with \(dx'/dx\ge1/2\) off the one corner and \(x'\ge x/2\); thus radial Haar Jacobian is at least \(1/(2\sqrt2)\) because \(2-x'\ge2-x\). Native support has \(x\le1\), giving \(x-x'\ge \delta_b x/2\). Since \(|g_e|\ge A/\sqrt\beta\) implies \(x\ge c A^2/\beta\), the Wilson weight of each source point is at most \(e^{-c_b A^2}\) times that of its image. The source collar weight divided by its image collar weight is bounded by a constant depending only on \(b\), the uniform factor bounds and \(J\). Integrating via this change of variables gives the true conditional tail probability at most \(C_b e^{-c_b A^2}\), with the original denominator unchanged. No independent-law comparison or external partition bound enters.

Apply to \(e\) and \(f\) separately under the original law by disintegration. Their simultaneous thermal-chart exception is bounded by
\[
 \Pr_{\rm orig}(\mathcal C_b(e,f)^c)
   +C_b\big(a^3+e^{-c_b A^2}\big).
\]
The constants are independent of volume, exterior and \(\beta\ge\beta_b\). On the complement, both gradients are between \(a\beta^{-1/2}\) and \(A\beta^{-1/2}\); the genuine staple and mixed Hessian margins follow above. This supplies the quantitative exceptional set for the 13:42 thermal-scaled six-move local comparison, **except for the probability of a small incident collar factor**. The remaining margin probability and the original signed Ward current numerator are not inferred. Large unnormalized source norms on a small set are possible, so conversion to the signed mismatch still requires the actual source moment/normalization. No score credit.

The exact executable replay checks the common tangent quaternion identity and radial change-of-variable inequalities on synthetic integer fixtures. It does not sample the native gauge law. 92,256 exact quaternion checks and 178,880 exact radial inequality checks.

```js
let hess=0,radial=0;
const dot=(u,v)=>u.reduce((s,x,i)=>s+x*v[i],0n);
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const v=n=>[BigInt(n%5-2),BigInt(Math.floor(n/5)%5-2),BigInt(Math.floor(n/25)%5-2)];
for(let i=0;i<125;i++)for(let j=0;j<125;j++){
 let a=v(i),b=v(j); if(dot(a,a)===0n||dot(b,b)===0n)continue;
 let x=cross(a,b);
 if(dot(x,x)===0n)for(let k=0;k<3;k++){x=cross(a,[0,1,2].map(l=>BigInt(k===l)));if(dot(x,x))break}
 if(dot(a,x)||dot(b,x)||!dot(x,x))throw Error('common tangent');
 for(let t=0n;t<=5n;t++){
  const q0=100n-t*t;const q=[20n*t,0n,0n];
  if(-q0*dot(x,x)-dot(q,cross(x,x))!==-q0*dot(x,x))throw Error('Hessian');
  hess++;
 }
}
for(let d=1n;d<=64n;d++)for(let a=1n;a<=d;a++)for(let b=1n;b<=d;b++){
 const x=2n*a,X=x-(a<b?a:b),D=2n*d,der=a<=b?1n:2n;
 if(X<x/2n||8n*der*der*X*(2n*D-X)<4n*x*(2n*D-x))throw Error('Jacobian');
 if(2n*d*(x-X)<b*x)throw Error('action gain');
 radial+=2;
}
console.log({hess,radial});
```


## Closing the incident collar exception in the unsigned gauge law

For the native translation-invariant plaquette collar, each fixed factor is positive on a neighborhood of the identity. Normalize its maximum to at most one, which multiplies \(Z_\beta\) by a field-independent constant and does not change the law. Write \(V\) for the number of sites and \(n_\ell=dV\) for the number of links. In the original integral, restrict each link to the quaternion Haar ball of radius \(c/\sqrt{\beta}\) about identity, for a fixed sufficiently small \(c>0\) and \(\beta\ge1\). Each ball has mass at least \(c_1\beta^{-3/2}\). Multiplication and inversion are isometries for the bi-invariant metric, so every plaquette angle is at most \(4c/\sqrt{\beta}\). The collar product is at least \(c_2^{n_p}\) and \(E\le C n_p/\beta\) on the restricted domain. As \(n_p/n_\ell\) is bounded in fixed dimension, this proves \(-\log Z_\beta\le C n_\ell\log(2+\beta)\). Haar is normalized and \(E\ge0\), so \(Z_{\beta/2}\le1\). Under the literal original unsigned law,
\[
 \frac{\beta}{2}\,\mathbb E_\beta E\le
 \log\mathbb E_\beta e^{\beta E/2}=\log(Z_{\beta/2}/Z_\beta)
 \le C n_\ell\log(2+\beta).
\]
By translation invariance, all plaquettes of each fixed orientation have the same mean nonnegative action, at most \(\mathbb E_\beta E/V\); isotropy is unnecessary. Choose \(b>0\) smaller than the minimum of the uniform near-identity values of the finitely many collar factors. In a fixed collar-factor event \(w_p<b\), the plaquette is separated from identity by a fixed angle and hence has action at least \(c_b>0\). Markov's inequality and the bounded number of incident plaquettes give \(\Pr_\beta(\mathcal C_b(e,f)^c)\le C_b\log(2+\beta)/\beta\). Together with the exact conditional radial proof this yields
\[
 \Pr_\beta(\text{outside the actual two-link thermal chart margins})
 \le C_b\left[\frac{\log(2+\beta)}{\beta}+a^3+e^{-c_b A^2}\right].
\]
For any desired small constant choose the fixed chart parameters \(a\) small and \(A\) large, then \(\beta\) sufficiently large. This proves abundance in the actual **unsigned** gauge law at \(\beta=4\log N\). It neither estimates the signed ambiguity on this exceptional set at the physical current scale nor transfers the probability automatically to a fermionic/Pfaffian or source tilt. Such a transfer would require, for example, a native \(L^{1+\delta}\) relative bound of the absolute reader density on the exception, at its actual normalization. No score.
