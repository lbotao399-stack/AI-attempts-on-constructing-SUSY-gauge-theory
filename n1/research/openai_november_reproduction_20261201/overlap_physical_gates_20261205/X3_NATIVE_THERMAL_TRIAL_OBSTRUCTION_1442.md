# X3/C14: native thermal trial-state upper bound obstructs flat-core extrapolation

Let \(X\) be the literal adjoint overlap Wilson kernel (at its prescribed overlap height), \(H_X=X^\dagger X\), \(D=(I+XH_X^{-1/2})/2\). The native collar gives a uniform positive lower bound on \(H_X\) and finite-range \(X\) has a uniform upper operator norm. This lemma concerns the true AP operator, not a substitute local Dirac matrix. At the actual donor height \(X_{\rm flat}+I\) is the ordinary first/Wilson-difference combination.

## Local trial on the actual field without a localization halo

For any vector \(v\), uniformly in volume, boundary signs and the admitted gauge field,
\[
 \|Dv\|\le C\big(\|(X+I)v\|+\|(X^\dagger+I)v\|\big).
\]
Indeed \(2Dv=(X+I)v+X(H_X^{-1/2}-I)v\). Write \(H_X^{-1/2}-I=f(H_X)(H_X-I)\) with \(f(z)=(z^{-1/2}-1)/(z-1)\), bounded on the true positive spectral interval by continuous extension at \(z=1\). The exact operator equality \(H_X-I=X^\dagger(X+I)-(X^\dagger+I)\) gives the claim. In particular no inverse soft mode, conditional Pfaffian, or removal of the true AP sector is needed.

Take a non-wrapping lattice cube of radius order \(R\ge2\) contained in a candidate cell \(\Omega\), with a one-link padding for the trial. In its AP-lifted chart fix the lexicographic path gauge from one corner. A nearest neighbor edge in the trial's support, plus that layer, differs from the identity in its transported frame by a word of at most \(3C R\) conjugated original adjoint plaquettes. To see this for a positive edge, append its direction to the canonical lexicographic path to the basepoint and commute it left through the later-coordinate steps; each interchange inserts the corresponding plaquette, conjugated by the prefix. Negative edges follow by inversion. AP signs are trivial in the lifted contractible chart and can only alter the common gauge/trivialization, not any plaquette. Every conjugated factor is unitary, so the chord norm of the product minus identity is at most the sum of the original plaquette chord norms.

Use the normalized tensor product discrete tent \(\prod_\mu (R-|x_\mu-x_\mu^0|)_+\) times a fixed unit spin-color vector in this transported frame, zero outside its support. The squared nearest-neighbor gradient relative to its norm is at most \(3/R^2\) per coordinate: the one-dimensional sums are \(\sum f^2=R(2R^2+1)/3\) and \(\sum(f(k+1)-f(k))^2=2R\). Thus the flat \(\| (X_{\rm flat}+I)v\|\) and its adjoint version cost \(C/R\). For the actual operator, the squared extra cost is bounded by the sum of squared transported-link chords weighted by the two endpoint tent densities and a fixed dimension constant; this follows by the triangle/Cauchy inequalities on the finitely many Wilson hops at each site. If every chord of the relevant original plaquettes is at most \(\delta\), obtain the *upper* bound
\[
 \nu(\Omega):=s_{\min}(D \Pi_\Omega\!\mid_{\operatorname{ran}\Pi_\Omega})
 \le C(R^{-1}+R\delta).
\]
The Dirichlet output here includes all sites, as required by the genuine AP core definition.

## True unsigned gauge-law consequence

Under the native translation-invariant **unsigned** collar times Wilson law, the 14:12 entropy estimate gives \(\sup_p \mathbb E\|U_p^{\rm adj}-I\|^2\le C \log(2+\beta)/\beta\) through the elementary comparison of small chord with Wilson action. No joint plaquette independence is needed. The Cauchy inequality along the lexicographic path then gives \(\mathbb E\|U_{x,x+e}^{\rm transported}-I\|^2\le C R^2\log(2+\beta)/\beta\) at every trial edge, preserving the exact gauge law. Normalize the tent before gauge transport (its norm is unchanged), test \(\nu(\Omega)\) against it and obtain
\[
 \mathbb E\nu(\Omega)^2\le C\left(R^{-2}+R^2\frac{\log(2+\beta)}{\beta}\right),
 \qquad
 \mathbb P(\nu(\Omega)R>M)\le \frac{C}{M^2}
 \quad\left(R^4\,\frac{\log(2+\beta)}{\beta}\le1\right).
\]
Here the chosen spatial-temporal cube is deterministic and genuinely contained in \(\Omega\), or one tests the Dirichlet cell equal to that cube. The claim does not allow retrospectively selecting a rare cube after gauge sampling with the same probability bound. It also does not transfer to a changed Pfaffian/source weight.

It follows that local thermal near-flatness is not by itself an abundance mechanism for gap-depth cores at this mesoscopic scale. For cells of diameter comparable to \(R\), such that true core depth is at most \(C R\), a regime that requires \(\nu R\ge c\log R\) has probability at most \(C/(\log R)^2\) in this argument, not high probability. In particular using only small-plaquette transfer to certify the earlier gap-depth bound with exponentially small boundary leverage (which contains the \(\nu^{-1}\) prefactor) cannot work generically at these scales. This does **not** rule out a sharper leverage proof, rare-core adaptive strategies with their correct costs, or larger genuinely interacting cells.

As a deterministic check against stronger pointwise assumptions, on the admitted flat AP field the global zero-spatial-momentum wave with temporal momentum \(\pi/L_t\) satisfies \(|D|v=\sin(\pi/(2L_t))\,v\) and has constant pointwise norm. For a macroscopic core \(K\) with positive volume fraction, the spectral leverage at that scale is at least \(\sqrt{|K|/|\Lambda|}\): test the adjoint \(P_K E_s\) on \(v\). Flat Dirichlet cells with a side and depth of order \(R\) still have \(\nu\asymp R^{-1}\), by the previous one-coordinate flat comparator lower bound and this trial upper bound. Thus small exact plaquettes plus a local flat gap do not imply vanishing reader leverage deterministically.

Exact replay: 16,783 checks. Quaternionic fixtures validate the signed local plaquette path rearrangements and their length bound in commuting and noncommuting directions; integer fixtures check the full one-dimensional tent gradients. Neither fixture constitutes gauge integration. No score.

```js
const p=1009,mod=x=>((x%p)+p)%p;
function inv(x){for(let y=1;y<p;y++)if(mod(x*y)===1)return y;throw Error('nonunit');}
const one=[1,0,0,0], cj=([a,b,c,d])=>[a,mod(-b),mod(-c),mod(-d)];
function mul(q,r){const [a,b,c,d]=q,[x,y,z,w]=r;return [a*x-b*y-c*z-d*w,a*y+b*x+c*w-d*z,a*z-b*w+c*x+d*y,a*w+b*z-c*y+d*x].map(mod);}
const eq=(a,b)=>a.every((x,i)=>x===b[i]);
let count=0;const ok=b=>{if(!b)throw Error(count);count++;};
const zero=()=>Array(4).fill(0);
function link(x,j,t){
 let n=1+mod((t+7)*(j+5)+x.reduce((s,y,i)=>s+ (i+3)*y*(j+2+t+i*y),0))%29;
 let d=inv(1+n*n),q=[mod((1-n*n)*d),0,0,0];q[1+(x.reduce((v,y)=>v+y,0)+j+t)%3]=mod(2*n*d);return q;
}
function tr(path,t,x=zero()){
 let q=one;x=x.slice();for(const i of path){q=mul(q,link(x,i,t));x[i]++;}return q;
}
for(let t=0;t<50;t++)for(let n=2;n<=9;n++)for(let j=0;j<4;j++){
 let x=Array.from({length:4},(_,k)=>(t*(k+1)+j+k*k)%n);
 let a=x.flatMap((u,k)=>Array(u).fill(k));a.push(j);
 let current=tr(a,t), initial=current, total=one, sw=0;
 for(let at=a.length-1;at>0&&a[at-1]>a[at];at--){
  let i=a[at-1],k=a[at],here=zero();for(const r of a.slice(0,at-1))here[r]++;
  const pre=tr(a.slice(0,at-1),t), pal=mul(tr([i,k],t,here),cj(tr([k,i],t,here)));
  const c=mul(pre,mul(pal,cj(pre)));[a[at-1],a[at]]=[a[at],a[at-1]];
  const next=tr(a,t);ok(eq(current,mul(c,next)));total=mul(total,c);current=next;sw++;
 }
 ok(eq(a.slice().sort((x,y)=>x-y),a));ok(sw<=3*(n-1));ok(eq(initial,mul(total,current)));
}
for(let n=2n;n<=2048n;n++){
 let norm=0n,grad=0n,f=0n;
 for(let k=-n;k<=n+1n;k++){let x=k<0n?-k:k;let t=x<n?n-x:0n;norm+=t*t;grad+=(t-f)*(t-f);f=t;}
 ok(3n*norm===n*(2n*n*n+1n));ok(grad===2n*n);ok(n*n*grad<=3n*norm);
}
console.log(count);
```
