# X3/C14: native conditional localization of the radical contribution

Let \(D\) denote the actual massless AP overlap, \(\Pi_0\) its orthogonal kernel projector, and \(h=\dim\ker D\). For a coercive set \(\Omega\) let \(\nu=s_{\min}(D\Pi_\Omega:\mathrm{im}\Pi_\Omega\to\mathrm{all})>0\). The hybrid Dirichlet reader estimate of the 13:12 packet, with genuine source \(f=Dv=0\), proves
\[
 \|\Pi_{\Omega_r}\Pi_0\| \le
 \epsilon_{\Omega,r}:=\min\{1,C\nu^{-1}e^{-c\min(\nu,1)r}\},\qquad
 \Omega_r=\{x:d(x,\Omega^c)\ge r\}.
\]
Indeed one keeps the original reader \(v\in\ker D\), and bounds the logarithmically expanded exterior collar weighted norm by \(\|v\|\). In particular a bare fine source row \(g_i\) supported on such a core has \(\|g_i\Pi_0\|\le \epsilon_i\|g_i\|\) with \(\epsilon_i=\epsilon_{\Omega,r}\), or with a different verified cell for each row. Row orientations may use their actual complex charge transpose; the bound is unchanged under conjugating the row convention.

Take a fixed even number \(d\) of ordinary linear fine rows and assume \(h>0\). At a fixed native history their raw Berezin coefficient (not divided by \(p_0(U)\)) is a signed finite sum over subsets \(I\) of \(h\) rows saturating the zero-mode volume. Each term contains the determinant of the projected \(h\) rows in an orthonormal radical basis and a raw coefficient involving the \(d-h\) remaining rows on the regular complement. This follows by splitting the ordered Berezin top form, or by the Pfaffian expansion of the augmented ordinary-source matrix in that orthonormal congruence. If \(d<h\), the coefficient vanishes. Hadamard bounds the radical volume by \(\prod_{i\in I}\epsilon_i\|g_i\|\) (take \(\epsilon_i=1\) without certified core support). The regular complement coefficient is bounded by the full regular filtered Pfaffian times \(\mu^{-(d-h)/2}\prod_{i\notin I}\|g_i\|\), using the same exterior-product deletion inequality as in the 11:42 pressure packet. The original full filtered pressure \(P_{\mu,k}=\det[(D^\dagger D)^k+\mu^{2k}]^{1/(4k)}\) is \(\mu^{h/2}\) times that regular filter. Hence the entire raw coefficient is bounded by
\[
 \mu^{-d/2}P_{\mu,k}(U)\,
 \left(\prod_{i=1}^d\|g_i\|\right)\!
 \sum_{|I|=h}\prod_{i\in I}\epsilon_i .
\]
If at most \(q\) rows lack a shared core suppression \(\epsilon\), the last factor is at most \(\binom dh\epsilon^{(h-q)_+}\). This controls singular strata rather than discarding them as vacuum-null; it uses the original pre-Pf gauge histories. C15's same-Weyl scalar is even simpler: if the entire raw retained frame lies in the core, its operator compression from the radical has norm \(\epsilon\); therefore its exact projected radical volume is at most \(\epsilon^h\), without a coordinate count. Native \(h\ge4\) on singular histories then gives a fourth-power suppression wherever the core criterion applies.

## Low singular-value count from a certified set of cores

The same weighted Dirichlet proof works with clamped depth \(\phi_i=\min(d(x,\Omega_i^c),r_i)\): its Lipschitz and exterior leakage estimates only improve. For each disjoint core \(\Omega_{i,r_i}\), choose \(\nu_i\ge g>0,\alpha=c\min(g,1)\) and let \(w_i^{(s)}=e^{-\alpha(r_i-\phi_i)}\) on the full lattice and \(w_i^{(b)}=1_{\Omega_i^c}e^{-c(d(x,\Omega_i)-L_g)_+}\) with \(L_g=C(1+\log_+(1/g))\). With \(B_s=\sup_x\sum_i(w_i^{(s)}(x))^2\), \(B_b=\sup_x\sum_i(w_i^{(b)}(x))^2\), and \(r_*=\min_i r_i\), summing the actual per-cell hybrid estimate gives, for \(D^\dagger D\le\Delta^2\) spectral subspace,
\[
 \|\Pi_{\mathrm{good}}v\|^2
 \le (2C^2/g^2)(B_s\Delta^2+B_b e^{-2\alpha r_*})\|v\|^2.
\]
If the coefficient is strictly below one, \(\Pi_{\mathrm{bad}}\) is injective on the low-mode subspace, so the number of low singular values, with multiplicity, is at most the actual dimension of bad sites. Both weighted overlaps are explicit and may be large for an arbitrary cover. Plain flat Dirichlet gaps of order the inverse radius do not give this sufficient condition automatically. No assertion of a native gap abundance, physical cutoff-uniform pressure, or score credit follows without control on these events in the original law.

Exact checker below: signed radical expansion of the augmented skew matrix on rational modular fixtures. 1,512 coefficient equalities, 468 forced-zero checks on insufficient radical support, and 897 nonzero coefficients. This verifies algebra/contact ordering only, not a physical gauge integration or the spectral estimate.

```js
const p=1009,m=x=>((x%p)+p)%p, ids=n=>Array.from({length:n},(_,i)=>i);
const inv=x=>{let y=1,e=p-2;while(e){if(e&1)y=m(y*x);e>>=1;x=m(x*x);}return y;};
function pf(a,I=ids(a.length)){
 const A=I.map(i=>I.map(j=>m(a[i][j])));
 let r=1;for(let i=0;i<A.length;i+=2){let j=i+1;while(j<A.length&&!A[i][j])j++;
 if(j===A.length)return 0;
 if(j!==i+1){[A[j],A[i+1]]=[A[i+1],A[j]];for(const row of A)[row[j],row[i+1]]=[row[i+1],row[j]];r=m(-r);}
 const t=A[i][i+1], it=inv(t);r=m(r*t);
 for(let k=i+2;k<A.length;k++)for(let l=k+1;l<A.length;l++){
  A[k][l]=m(A[k][l]-m(A[i][k]*A[i+1][l]-A[i][l]*A[i+1][k])*it);A[l][k]=m(-A[k][l]);
 }
 }return r;
}
function det(a){
 if(!a.length)return 1;
 return m(a[0].reduce((x,y,j)=>x+(y?(-1)**j*y*det(a.slice(1).map(r=>r.filter((_,k)=>k!==j))):0),0));
}
let count=0, enforced=0, nonzero=0;
for(const n of [4,6,8])for(let h=0;h<=n;h+=2)for(let d=0;d<=n;d+=2)for(let q=0;q<=d;q++)for(let t=0;t<7;t++){
 const raw=Array.from({length:n+d},()=>Array(n+d).fill(0));
 const G=Array.from({length:d},(_,i)=>Array.from({length:n},(_,j)=>j<h&&i>=q&&t%2===0?0:m((1+(i+17)*(j+1)**2)*((j+t+3)*(i+2)**2+7*(i+1)*(j+3)*(t+1))+(i===j?13:0))));
 for(let j=h;j<n;j+=2){raw[j][j+1]=j+t+1;raw[j+1][j]=-raw[j][j+1];}
 for(let i=0;i<d;i++)for(let j=0;j<n;j++){raw[j][n+i]=G[i][j];raw[n+i][j]=-G[i][j];}
 let v=0;
 for(let mask=0;mask<(1<<d);mask++){
  const J=ids(d).filter(i=>mask&(1<<i));if(J.length!==h)continue;
  const K=ids(n+d).filter(i=>i>=h&&(i<n||!(mask&(1<<(i-n)))));
  const e=h*(h-1)/2+J.reduce((u,j,i)=>u+j-i,0);
  v=m(v+(-1)**e*det(ids(h).map(j=>J.map(i=>G[i][j])))*pf(raw,K));
 }
 const actual=pf(raw);
 if(actual!==v)throw Error([n,h,d,q,t,actual,v]);count++;
 if(t%2===0&&q<h){if(actual)throw Error('rank');enforced++;}
 if(actual)nonzero++;
}
console.log({count,enforced,nonzero});
```
