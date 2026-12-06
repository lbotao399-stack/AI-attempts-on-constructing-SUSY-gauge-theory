# C15: positive noise terminal for a mixed-Weyl retained frame

Continue the 12:12 positive terminal proof, keeping the original gauge-conditioned ternary block, physical valence legs, noise variance \(c_b=(1-1/b)/2\), and fine means \(b^{-1/2}\) times the actual real orthonormal pullback. One may choose **both** Weyl chiralities at once, with independently chosen orthonormal real site-color frames in each and both charge partners of each frame row. A pair in either space is oriented by \(C_{12}=1\); the number \(p\) is the total number of retained pairs. The associated projector \(P=P_++P_-\) commutes with \(\gamma_5\) and preserves the charge form. This means the actual added \(CP\) is charge-skew; projectors selecting an arbitrary non-pair spin row are not asserted to satisfy it.

At zero retained field, multiplying the positive original pair noise factors gives the original fine Majorana action with terminal \(\tau P\), \(\tau=(bc_b)^{-1}\), and a scalar \(c_b^p\), exactly as in the 12:12 proof. Work first at \(D_m=m+(1-m)D\), \(0<m\le1/2\), then pass to the finite-polynomial \(m\downarrow0\) limit in undivided coefficients. Put \(B_m=PD_m^{-1}P|_{\mathrm{im}P}\). For any allowed mixed frame \(B_m\) need not be Hermitian, but
\[
 \Re B_m\succeq0,\qquad \Gamma B_m\Gamma=B_m^\dagger,\qquad
 \Gamma=\gamma_5|_{\mathrm{im}P}.
\]
Indeed \(D_m\) is accretive, inversion preserves accretivity by congruence, compression preserves it, and gamma-five Hermiticity survives compression because \(P\) commutes with \(\gamma_5\). For all \(x\), 
\[
 \|(I+\tau B_m)x\|^2=\|x\|^2+2\tau\Re\langle x,B_mx\rangle+\tau^2\|B_mx\|^2.
\]
Consequently \(\|(I+\tau B_m)^{-1}\|\le1\) and \(\|\tau B_m(I+\tau B_m)^{-1}\|\le1\). These are the two compression estimates previously obtained by positivity of the same-Weyl block. No spectral normality of \(B_m\) is needed. The determinant \(\det(I+\tau B_m)\) is real by \(\Gamma\)-Hermiticity and nonzero by accretivity, so it stays positive along \(\tau\ge0\) from its value at zero. The corresponding physical Pfaffian ratio is its positive square root, not a choice of modulus at a zero: the charge-skew determinant lemma squares the ratio, and continuous continuation of the fixed orientation from \(\tau=0\) cannot change sign. The original \(D_m\) vacuum orientation itself is positive by continuation from \(m=1\).

On invertible massless fields, \(\Re D^{-1}=I\) and \(B_0=I+K\) with \(K^\dagger=-K\). Thus every singular value of \(I+\tau B_0\) is at least \(1+\tau\), and the unmarked raw scalar satisfies
\[
 A_b(0;U)\ \ge\ c_b^p(1+\tau)^p\,p_0(U)=s_b^p p_0(U).
\]
This inequality also holds on singular fields: there \(p_0=0\) and the left side is nonnegative by the regulated limit. Normalizing on the same coarse gauge fiber gives \(a_0\ge1\) with no pressure hypothesis, where only fibers with nonzero original massless vacuum are claimed.

The sharper fixed-regular-field statement is
\[
 \frac{A_b(0;U)}{s_b^p p_0(U)}
 =\det(I+\alpha^2 M^\dagger M)^{1/2},\qquad
 M=P_+D^{-1}P_-,\quad \alpha=\frac{\tau}{1+\tau}.
\]
In fact the \(\Gamma\)-Hermiticity of \(K\) forces zero diagonal chirality blocks and \(K=\left(\begin{smallmatrix}0&M\\-M^\dagger&0\end{smallmatrix}\right)\). Taking the block determinant proves the identity even for unequal chiral ranks, and yields the pointwise upper log estimate \(\tfrac12\alpha^2\|M\|_{\rm HS}^2\). This is not a bound on \(\log\) of the original conditional integral; in particular a mean bound for that Hilbert–Schmidt norm alone would not give one. To control that logarithm one would need a suitable exponential moment or sharper determinant estimate on regular histories, together with the original raw singular sector.

Finally Woodbury yields \(P(D_m+\tau P)^{-1}P=B_m(I+\tau B_m)^{-1}\) on the range, and \(P(D_m+\tau P)^{-1}=(I+\tau B_m)^{-1}PD_m^{-1}\). Exactly the 12:12 physical row estimates follow for all chiralities and both cross directions: field-field norm at most \(2/c_b\); mixed valence-field norm \(C/(\mu_*\sqrt{\ell})\); valence-valence \(C(\mu_*^{-1}+\ell^{-1}\mu_*^{-2})\). The positive terminal bounds undivided moments by their own scalar weight at positive \(m\); taking the finite-field limit and integrating on the actual conditional gauge law preserves those inequalities even when the terminal vanishes. The tested joint connected field/valence polynomial in both chirality blocks therefore has the same cutoff-uniform domain relative to its own scalar at a fixed total row budget, and the absolute inverse scalar on that domain is bounded. The upper bound on the source-free scalar log and a genuine extensive local analytic domain are not obtained. No full C15 closure or score credit.

The replay passes 46,656 exact modular checks of the oriented regular and singular Pfaffian formulas and charge-skewness. It uses two distinct rational GW form blocks, independently rotated real retained rows in both chiralities, and fixtures with 2 or 4 chiral zero coordinates. It is an algebra/sign check, not a physical gauge integral.

```js
const p=1009,m=x=>((x%p)+p)%p, inv=x=>{for(let t=1;t<p;t++)if(m(x*t)===1)return t;throw Error('zero');};
const n=8,is=Array.from({length:n},(_,i)=>i), zero=()=>is.map(()=>is.map(()=>0));
const C=zero();for(let i=0;i<n;i+=2){C[i][i+1]=1;C[i+1][i]=-1;}
const mat=(A,B)=>A.map(r=>B[0].map((_,j)=>m(r.reduce((s,x,k)=>s+x*B[k][j],0))));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const pf=(A,idx=is)=>!idx.length?1:m(idx.slice(1).reduce((s,j,k)=>s+(-1)**k*A[idx[0]][j]*pf(A,idx.slice(1).filter(i=>i!==j)),0));
function block(D,i,t){
 const a=m(t*t*inv(1+t*t)), b=m(t*inv(1+t*t));
 for(let j=0;j<4;j++)D[i+j][i+j]=a;
 for(let j=0;j<2;j++){const sign=1-2*j;D[i+j][i+2+j]=sign*b;D[i+2+j][i+j]=-sign*b;}
 return a;
}
let ncheck=0;
const assert=(ok)=>{if(!ok)throw Error('at '+ncheck);ncheck++;};
for(let t=1;t<=9;t++)for(let u=1;u<=9;u++)for(let r=0;r<=5;r++)for(let s=0;s<=5;s++)for(let a=1;a<=4;a++){
 // Orthonormal real combinations (v,w) of two full Weyl color-site pairs.
 const f=m((1-r*r)*inv(1+r*r)),g=m(2*r*inv(1+r*r));
 const h=m((1-s*s)*inv(1+s*s)),j=m(2*s*inv(1+s*s));
 const F=is.map(()=>[0,0,0,0]);
 for(let k=0;k<2;k++){F[k][k]=f;F[4+k][k]=g;F[2+k][2+k]=h;F[6+k][2+k]=j;}
 const P=mat(F,tr(F)), D=zero(),x=block(D,0,t),y=block(D,4,u);
 const A=mat(C,D.map((row,i)=>row.map((v,k)=>m(v+a*P[i][k]))));
 assert(is.every(i=>is.every(k=>m(A[i][k]+A[k][i])===0)));
 const cross=m(f*h*inv(t)+g*j*inv(u));
 assert(pf(A)===m(x*y*m((1+a)**2+a*a*cross*cross)));
 for(const hneg of [0,2]){
  const E=zero(), z=block(E,4,u);
  if(!hneg){E[2][2]=1;E[3][3]=1;}
  const A0=mat(C,E.map((row,i)=>row.map((v,k)=>m(v+a*P[i][k]))));
  const expect=hneg?m(z*m(a*a*m(f*f)*m(h*h))):m(z*a*m(f*f)*(1+a));
  assert(pf(A0)===expect);
 }
}
console.log(ncheck);
```
