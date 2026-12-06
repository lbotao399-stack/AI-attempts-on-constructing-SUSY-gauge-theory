# Native B02 positivity of a gauge-invariant quadratic charge-pair probe

Use the original finite periodic spatial adjoint SU(2) overlap lattice with AP even temporal length at least four, actual positive plaquette collar and Wilson measure, and literal order-reversing link-plane reflection \(\Theta\). The one-particle charge \(C\) has unit oriented real blocks \(J=\left[\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right]\). The native reflection \(S=C\gamma_4r_\theta\) maps each Weyl chirality to the other and \(SC^{-1}S^T=-C^{-1}\) on the reflected frames (see 12:42 contact-subtraction packet). Real adjoint parallel transport commutes with \(C\); AP seam signs multiply both partner rows equally. Choose one strict-positive time slice disjoint from its reflection.

For a real unit site-color row on this slice let \(F_g\) be the product of its two plus-Weyl charge partners with the native same-Weyl identity contact removed. Allow gauge-dependent rows entirely within the positive half. At fixed gauge history the raw expectation of \(\Theta F_g F_{g'}\) is nonnegative for every pair \(g,g'\) of such probe rows. Indeed take the four-row dictionary from the reflected row of \(g\) and the positive row of \(g'\). Each charge pair has orthonormal partners and the halves are disjoint. The reflected pair before reversing slots is anti-symplectic, so reversing its two slots restores its charge orientation. Consequently the concatenated reflected and unreflected ordered frame has \(J\oplus J\) as its charge matrix. Reflection takes the local subtraction along, and the reference contact between opposite halves is zero. In this frame write temporarily \(X_m=P(D_m^{-1}-I)P\), \(D_m=m+(1-m)D\). The raw coefficient is \(p_m\) times the Pfaffian of \(X_mJ\) or its negative, depending on the single-covariance convention (\(p_m=\operatorname{Pf}(CD_m)\)). The sign does not matter for four rows. Congruence by \(J\oplus J\) has determinant one and turns \(X_mJ\) into \(JX_m\). Therefore this is exactly the highest, joint two-pair activity coefficient of
\[
 p_m\, \frac{\operatorname{Pf}\big(J[I+\sqrt A X_m\sqrt A]\big)}{\operatorname{Pf}(J)},\qquad
 A=\operatorname{diag}(a_1,a_1,a_2,a_2).
\]
Each monomial is squarefree in the pairs. Since \(\Re X_m\succeq0\) and \(X_m\) is gamma-five Hermitian (13:42), the charge-oriented Pfaffian ratio is positive on the entire continuation \(a_1=a_2=t\ge0\); thus its top coefficient is nonnegative. Taking the polynomial limit \(m\downarrow0\) proves the claim for the original undivided source, even on singular configurations. No vacuum ratio or terminal-weight integration is involved.

Construct a genuine gauge-invariant probe \(F=\sum_{a=1}^3 F_{g_a}\) by spatially parallel transporting the three adjoint unit directions from one anchor along a spatial tree on this same time slice, and multiplying the sampled rows by the inverse square root of the slice's site count. The directions transform by an orthogonal change at the anchor, so the summed ordered quadratic and its contact subtraction are invariant. All cross terms of \(\Theta F F\) are nonnegative pointwise by the preceding argument. The cross with the vacuum is exactly zero: at a regular field the contact-free covariance of two ordinary rows in the same Weyl space is zero, and at an admitted singular field the known native \(h\ge4\) prevents two tags from saturating the radical. The same holds for the reflected vacuum cross.

Strictness: on the flat gauge field the spatial row is constant, so use the zero spatial momentum block of the literal Wilson kernel \(X=W-1+i\gamma\cdot\sin p\). In the two \(\gamma_4\) eigenspaces the normalized overlap is \((I-T^{\pm1})/2\), up to the immaterial exchange of those eigenspaces; here \(T\) is the true AP temporal shift. The inverse exists since \(T^L=-I\). Its contact-free part for the \(T\) branch is
\[
 2(I-T)^{-1}-I=\sum_{j=1}^{L-1}T^j ,
\]
and the other branch has the negative by replacing \(T\) by \(T^{-1}\). In the Weyl representation this gives the same temporal kernel times \(\pm\gamma_4\), whose cross-Weyl spin block is unitary. For the distinct slice and reflected slice the AP temporal matrix entry is \(\pm1\). Hence the off-chiral block for any matching color pair is invertible, and its oriented pressure coefficient is strictly positive (its Pfaffian equals, up to the already fixed positive sign, the determinant of this two-spin cross block; its modulus is one). On the full flat lattice \(p_0>0\) since zero overlap momentum would require spatial and temporal zero momentum, forbidden by AP time. Continuity, the positivity of the collar near the flat field, finite \(\beta\), and strictly positive Haar measure of open neighborhoods imply strictly positive integral for the matching term. Therefore the native Gram on the complex span of \(1,F\) is positive definite, with zero off-diagonal entries. No quantitative lower bound uniform in cutoff or positivity of the linear span of *arbitrary* quadratic probes is claimed. This establishes a genuine positive subspace with gauge-dependent test coefficients on the full native measure; it is not ambient graded RP.

Replay: 8,502 exact modular checks, including 3,522 nonzero reflected pair cases with rational rotated Weyl frames and 1,428 AP off-time entries. The finite fixtures test the reflection/pressure coefficient orientation and the AP inverse identity, not physical quadrature. 

```js
const p=1009,M=x=>((x%p)+p)%p;
function inv(x){let r=1,e=p-2;x=M(x);if(!x)throw Error("zero");while(e){if(e&1)r=M(r*x);x=M(x*x);e>>=1;}return r;}
const ls=n=>Array.from({length:n},(_,i)=>i),I=n=>ls(n).map(i=>ls(n).map(j=>+(i===j)));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j])),mul=(A,B)=>A.map(r=>B[0].map((_,j)=>M(r.reduce((s,a,k)=>s+a*B[k][j],0))));
const sc=(A,t)=>A.map(r=>r.map(x=>M(t*x))),add=(A,B)=>A.map((r,i)=>r.map((x,j)=>M(x+B[i][j])));
const J=n=>ls(n).map(i=>ls(n).map(j=>i%2?M(-(j===i-1)):+(j===i+1)));
function pf(A,L=ls(A.length)){return L.length?M(L.slice(1).reduce((s,j,k)=>s+(-1)**k*A[L[0]][j]*pf(A,L.slice(1).filter(x=>x!==j)),0)):1;}
function inverse(A){
 const n=A.length,E=I(n),B=A.map((r,i)=>[...r,...E[i]]);
 for(let i=0;i<n;i++){let j=B.findIndex((r,k)=>k>=i&&r[i]);if(j<0)return null;[B[i],B[j]]=[B[j],B[i]];
 let q=inv(B[i][i]);B[i]=B[i].map(x=>M(q*x));for(let k=0;k<n;k++)if(k!==i){q=B[k][i];B[k]=B[k].map((x,l)=>M(x-q*B[i][l]));}}
 return B.map(r=>r.slice(n));
}
function gw(D,j,t){const a=M(t*t*inv(1+t*t)),b=M(t*inv(1+t*t));for(let i=0;i<4;i++)D[j+i][j+i]=a;for(let i=0;i<2;i++){const c=M((-1)**i*b);D[j+i][j+2+i]=c;D[j+2+i][j+i]=M(-c);}}
let checked=0, nonzero=0;
function ck(x){if(!x)throw Error(checked);checked++}
for(let t=0;t<=8;t++)for(let u=1;u<=8;u++)for(let v=0;v<=6;v++)for(let w=0;w<=6;w++){
 const D=sc(I(8),0);gw(D,0,t);gw(D,4,u);
 // Rational orthonormal frame: independently rotate the original + and − site-color row.
 const va=M((1-v*v)*inv(1+v*v)),vb=M(2*v*inv(1+v*v)),wa=M((1-w*w)*inv(1+w*w)),wb=M(2*w*inv(1+w*w));
 const E=[[0,0,wa,0,0,0,wb,0],[0,0,0,wa,0,0,0,wb],[va,0,0,0,vb,0,0,0],[0,va,0,0,0,vb,0,0]];
 const reflectionRows=[E[1].map(x=>M(-x)),E[0],E[2],E[3]];
 const Pminus=mul(tr(E.slice(0,2)),E.slice(0,2)),Pplus=mul(tr(E.slice(2)),E.slice(2));
 const m=inv(3),Dm=add(sc(I(8),m),sc(D,1-m)),Dmi=inverse(Dm);
 if(!Dmi)continue;
 const Kv=mul(add(Dmi,sc(I(8),-1)),J(8)), p0=pf(mul(J(8),Dm));
 const raw=M(p0*pf(mul(mul(reflectionRows,Kv),tr(reflectionRows))));
 const evalAct=(a,b)=>{let A=add(Dm,add(sc(Pminus,a),sc(Pplus,b)));return M(pf(mul(J(8),A))*inv((1+a)*(1+b)));};
 const coeff=M(4*(evalAct(1,1)-evalAct(1,0)-evalAct(0,1)+evalAct(0,0)));
 ck(raw===coeff); if(raw)nonzero++;
 // Reflection reverses order and flips the charge form before reversal.
 ck(JSON.stringify(mul(mul(reflectionRows,J(8)),tr(reflectionRows)))===JSON.stringify(J(4)));
}
let ap=0;
for(let n=4;n<=20;n+=2){
 const T=sc(I(n),0);for(let j=0;j<n;j++)T[(j+1)%n][j]=j===n-1?p-1:1;
 let X=I(n),sum=sc(I(n),0);for(let j=1;j<n;j++){X=mul(X,T);sum=add(sum,X);}
 ck(JSON.stringify(mul(X,T))===JSON.stringify(sc(I(n),-1)));
 const Ti=inverse(add(I(n),sc(T,-1))),K=add(sc(Ti,2),sc(I(n),-1));
 ck(JSON.stringify(sum)===JSON.stringify(K));
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j){ck(K[i][j]===1||K[i][j]===p-1);ap++;}
}
console.log({checks:checked,nonzero,ap});
```
