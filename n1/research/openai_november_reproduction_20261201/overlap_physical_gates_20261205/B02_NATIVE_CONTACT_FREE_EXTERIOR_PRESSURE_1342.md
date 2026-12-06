# B02: sharp contact-subtracted exterior norm from local positive-terminal pressure

Use the literal massless fine overlap \(D\), strict opposite time-half supports, original AP reflection and the 12:42 triangular same-chirality contact subtraction. Complete the actual source rows into an orthonormal finite dictionary in the support-preserving direct sum of their half, chirality and charge partner spans. Write \(P\) for this rank-\(2p\) projector, \(C_P\) for its restricted unitary Majorana charge form in an oriented frame, and \(p_0=\mathrm{Pf}(CD)\) in the nonnegative action orientation. No determinant or Pfaffian enters the gauge measure differently from the original problem. This argument concerns the undivided ordinary source coefficients required for the B02 mixed-equation null theorem.

Use temporarily \(D_m=m+(1-m)D\), \(0<m<1\), and \(p_m=\mathrm{Pf}(CD_m)\). Because the restriction of \(C^{-1}\) pairs same Weyl chirality and acts on one site, the strict-half contact subtraction subtracts its whole compression on this dictionary; its opposite-half blocks are exactly zero. In particular at the auxiliary \(m>0\) stage the contact-free Wick covariance is, up to the global Berezin sign convention,
\[
 A_m=X_m C_P^{-1},\qquad X_m=P(D_m^{-1}-I)P|_{\mathrm{ran}P}.
\]
This is skew, since the frame is charge-compatible. For every eigenvalue of the original normal overlap put \(s=|\lambda|\); \(\Re\lambda=s^2\). An exact stronger accretivity identity on this normalized circle is
\[
 \Re (m+(1-m)\lambda)^{-1}-1
 =\frac{m(1-m)(1-s^2)}{m^2+(1-m^2)s^2}\ge0 .
\]
Thus \(X_m\) itself is accretive despite the contact subtraction. It retains gamma-five Hermiticity: \(\Gamma X_m\Gamma=X_m^\dagger\) for \(\Gamma=\gamma_5|_{\mathrm{ran}P}\). For \(\alpha\ge0\), \(I+\alpha X_m\) has least singular value at least one and positive real determinant by continuation and gamma-five symmetry. Its Pfaffian square-root branch is the positive one starting from \(\alpha=0\).

Let \(F_m(I)\) denote the original contact-subtracted raw coefficient on an ordered even coordinate subset \(I\); ordered signs may depend on insertion convention but do not change the norm. For every \(\alpha\ge0\) the exterior Gaussian identity gives
\[
 \sum_{I\ {\rm even}}\alpha^{|I|}|F_m(I)|^2
 =p_m^2\,\det(I+\alpha^2 X_m^\dagger X_m)^{1/2}.
\]
Indeed unitary skew canonical form for \(A_m\) gives a product \(\prod_j(1+\alpha\sigma_j e_{2j-1}\wedge e_{2j})\) in exterior Fock space and squared norm \(\prod_j(1+\alpha^2\sigma_j^2)\), where each skew-pair singular value occurs twice in the full list. The equality does not assert that the coefficient signs are all positive in the raw convention. Now \((I+\alpha X_m)^\dagger(I+\alpha X_m)\succeq I+\alpha^2 X_m^\dagger X_m\) from genuine accretivity, so the exterior norm is at most \(p_m\det(I+\alpha X_m)^{1/2}\). For \(0<\alpha<1\), set \(\tau=\alpha/(1-\alpha)\). The latter equals the positive localized terminal pressure in its **fixed massless contact units**:
\[
 p_m\det(I+\alpha X_m)^{1/2}
 =\frac{\mathrm{Pf}(C(D_m+\tau P))}{(1+\tau)^p}
 =:\mathcal T_{P,m}.
\]
Here the determinant lemma gives the identity with positive Pfaffian branch; the contact units are essential.

All raw coefficients converge as \(m\downarrow0\) because Gaussian coefficients are undivided Berezin polynomials after subtracting a fixed nilpotent contact polynomial. The right side also converges polynomially in the action, so through **every** zero stratum,
\[
 \left(\sum_{I\ {\rm even}}\alpha^{|I|}|F_0(I)|^2\right)^{1/2}
 \le \mathcal T_{P,0}.
\]
For a decomposable word on arbitrary nonorthogonal rows of degree \(2q\), Cauchy-Schwarz in its exterior grading then gives \(|F_0(g_1,\ldots,g_{2q})|\le \alpha^{-q}\sqrt{\det((g_i,g_j))}\,\mathcal T_{P,0}\). This replaces the \(2^p\) and contact-expansion constants of the 13:12 argument by one, upgrading coefficientwise domination to simultaneous **all-grade** domination. No size of the fine lattice or of the measured dictionary multiplies this norm. For an original conditional gauge fiber the triangle inequality for Bochner integration bounds the unnormalized integrated exterior coefficients by the mean of \(\mathcal T_{P,0}\); the index-zero indicator may be inserted before integration for the balanced chiral subspace by the exact 12:42 index rule. This does not prove that the localized pressure-to-original-vacuum ratio is bounded, nor any sign for the ordinary reflection kernel.

## Inhomogeneous positive pressure coefficient check

For diagonal pair strengths \(Y=\oplus_j y_j I_2\) in a charge-compatible chiral frame and \(y_j\ge0\), the oriented polynomial \(p_m\,\mathrm{Pf}(C_P[I+\sqrt Y X_m\sqrt Y])/\mathrm{Pf}(C_P)\) is nonnegative by the same accretive, gamma-five-Hermitian continuation. It is multi-affine in pair strengths: expanding the Pfaffian against the reference charge form, any correction subset consists of complete pairs; each selected pair contributes precisely \(y_j\). Individual oriented pair coefficients are nonnegative: set all strengths outside \(J\) to zero and take a common strength \(t\to+\infty\) inside \(J\), so the coefficient at \(J\) is the leading possible coefficient of a nonnegative polynomial there. This also passes to the raw \(m\downarrow0\) limit coefficientwise. This is a property of pressure pair orientations, not of the signed AP reflection convention. It allows one to vary spatial pair strengths independently without relying on a combinatorial loss; the needed physical pressure comparison is still on the original gauge law.

The replay gives 3,024 exact modular checks over 252 rational rotated fine-GW fields, including regular and singular \(D\) before the auxiliary \(m\). It verifies the exterior square norm identity, charge-skewness, branch polynomial square determinant, and heterogeneous multi-affine expansion, not real positivity or a gauge integral.

```js
// Exact contact-free exterior norm, normalization and pair-poly replay.
const p=1009, n=8, ls=Array.from({length:n},(_,i)=>i);
const M=x=>((x%p)+p)%p;
function inv(x){let a=M(x),b=p-2,r=1;if(!a)throw Error('zero');while(b){if(b&1)r=M(r*a);a=M(a*a);b>>=1}return r;}
const I=ls.map(i=>ls.map(j=>+(i===j))), z=()=>ls.map(()=>ls.map(()=>0));
const J=z();for(let i=0;i<n;i+=2){J[i][i+1]=1;J[i+1][i]=p-1;}
const T=A=>A[0].map((_,i)=>A.map(x=>x[i]));
const mm=(A,B)=>A.map(a=>B[0].map((_,j)=>M(a.reduce((q,x,i)=>q+x*B[i][j],0))));
const sc=(A,a)=>A.map(x=>x.map(y=>M(a*y)));
const plus=(A,B)=>A.map((x,i)=>x.map((y,j)=>M(y+B[i][j])));
function reduced(A,V=false){let B=A.map((x,i)=>V?[...x,...I[i]]:x.slice()),d=1;
 for(let i=0;i<A.length;i++){let j=i;while(j<A.length&&!B[j][i])j++;
 if(j===A.length)return V?null:0;
 if(i!==j){[B[i],B[j]]=[B[j],B[i]];d=M(-d)}
 const a=B[i][i],b=inv(a);d=M(d*a);B[i]=B[i].map(x=>M(x*b));
 for(let k=0;k<A.length;k++)if(k!==i){const t=B[k][i];B[k]=B[k].map((x,l)=>M(x-t*B[i][l]));}}
 return V?B.map(x=>x.slice(A.length)):d;
}
function pf(A,S=ls){if(!S.length)return 1;let r=0;for(let j=1;j<S.length;j++)r+=(-1)**(j+1)*A[S[0]][S[j]]*pf(A,S.filter((_,i)=>i!==0&&i!==j));return M(r);}
function gw(A,j,t){const a=M(t*t*inv(1+t*t)),b=M(t*inv(1+t*t));
 for(let i=0;i<4;i++)A[i+j][i+j]=a;
 for(let i=0;i<2;i++){A[i+j][i+j+2]=M((-1)**i*b);A[i+j+2][i+j]=M((-1)**(i+1)*b);}}
function frame(t, at){const R=I.map(x=>x.slice()), c=M((1-t*t)*inv(1+t*t)),s=M(2*t*inv(1+t*t));
 for(let j=0;j<2;j++){R[at+j][at+j]=R[at+j+4][at+j+4]=c;
 R[at+j][at+j+4]=s;R[at+j+4][at+j]=M(-s);}return R;}
let count=0, fields=0;const ck=b=>{if(!b)throw Error([count,fields]);count++};
const subsets=Array.from({length:1<<n},(_,s)=>ls.filter(i=>s&(1<<i))).filter(x=>x.length%2===0);
const pairs=Array.from({length:1<<(n/2)},(_,s)=>ls.filter(i=>s&(1<<(i>>1))));
for(let i=1;i<=9;i++)for(let j=1;j<=7;j++)for(let a=0;a<4;a++){
 let D=z();if(a===0)gw(D,0,i);else for(let k=0;k<4;k++)D[k][k]=+(k>=2 ? !(a&2) : !(a&1));
 gw(D,4,j);
 let R=mm(frame(i+1,0),frame(j+2,2));D=mm(T(R),mm(D,R));
 const m=inv(i+j+13),Dm=plus(sc(I,m),sc(D,1-m)),Bi=reduced(Dm,true);
 if(!Bi)continue;fields++;
 const X=plus(Bi,sc(I,-1)),A=mm(J,X);
 ck(A.every((r,i)=>r.every((v,j)=>M(v+A[j][i])===0)));
 const all=subsets.map(S=>[S,pf(A,S)]);
 const pp=pairs.map(S=>[S,pf(A,S)]);
 for(const alpha of [0,1,2,9,15]){
  let sum=0;
  for(const [S,v] of all)sum=M(sum+M(alpha**S.length%p)*v*v);
  const G=plus(I,sc(mm(T(A),A),alpha*alpha));
  ck(M(sum*sum)===reduced(G));
  ck(M(pf(plus(J,sc(A,alpha)))**2)===reduced(plus(I,sc(X,alpha))));
 }
 const weights=ls.map(i=>1+((i>>1)+2*i*i+j)%9);for(let i=0;i<n;i+=2)weights[i+1]=weights[i];
 const Z=I.map((r,i)=>r.map(x=>M(x*weights[i])));
 const lhs=pf(plus(J,mm(Z,mm(A,Z))));
 const rhs=pp.reduce((s,[S,v])=>M(s+M(S.reduce((a,i)=>M(a*weights[i]),1)*v)),0);
 ck(lhs===rhs);
}
console.log({count,fields});
```
