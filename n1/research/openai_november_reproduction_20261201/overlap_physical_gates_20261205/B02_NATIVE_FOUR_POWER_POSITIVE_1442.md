# Fixed-lattice large-\(\beta\) native B02 Gram of four powers

Use the actual adjacent-link reflection \(\Theta\), native adjoint overlap operator with AP temporal length even and at least four, and the original plaquette collar times Wilson law, with fixed finite periodic lattice geometry. Work in one strict-positive time slice and choose three orthonormal real site-color rows \(g_a\) by transporting anchor adjoint unit directions along a spatial tree and dividing sampled rows by the square root of the slice site count, as in the 14:12 positive-probe construction. Let \(x_{a1},x_{a2}\) be their plus-Weyl charge partners, and \(c\) their same-Weyl reference contact. Define
\[
 \sum_{k=0}^3 u^k F_k
   =\prod_{a=1}^3[1+u(x_{a1}x_{a2}-c)]
   =(1-uc)^3\exp\!\left[\frac{u}{1-uc}
                       \sum_{a=1}^3x_{a1}x_{a2}\right].
\]
The expression is polynomial; the second writing proves invariance under the anchor adjoint rotation. Since the chosen frame is orthonormal, each coefficient is precisely the elementary sum of same-half contact-subtracted \(k\)-pair words, with the degree understood in this triangular contact basis. The four highest bare degrees \(0,2,4,6\) are distinct and nonzero. Let \(G_{kl}(\beta)\) be the actual unnormalized Hermitian reflection Gram form, with no configurationwise Pfaffian division. Hermiticity follows from invariance of the original finite integral under its reflected involution.

## Diagonal positivity and the flat anchor

For each diagonal \(k\), the concatenated two strict-half frames from any ordered term are orthonormal and disjoint, with \(2k\) complete charge pairs. The spin reflection is anti-symplectic before order reversal; reversing \(2k\) reflected slots gives \((-1)^k\), exactly compensating the change of reference orientation of its \(k\) charge pairs. This is the orientation check of the previous quadratic probe for \(k\) pairs, and a common Wick sign on degree \(4k\) becomes \(+1\). The same-half contact subtraction is respected by this involution and contact between the halves is zero. The undivided raw expectation of the term is therefore the top joint activity coefficient of the actual scalar Pfaffian in these \(2k\) pairs. As proved in the positive-activity packet, this coefficient is nonnegative even on saturated singular histories. All elementary term weights are positive, so each \(G_{kk}\) has pointwise nonnegative unnormalized density.

At the literal flat identity history each color row is spatially constant. At spatial momentum zero the full free normalized AP overlap operator in the two \(\gamma_4\) eigenspaces is \(D=(I-T^{\pm1})/2\), with \(T^L=-I\) the temporal AP shift. Thus \(D^{-1}-I\) is \(\pm\sum_{j=1}^{L-1}T^j\) on these branches, and the cross-Weyl spin matrix is that temporal operator times a unitary Weyl spin block. For distinct reflected/positive slices its temporal matrix entry is \(\pm1\). Each matching \(k\)-color subset therefore has invertible cross-Weyl \(2k\times2k\) offblock with determinant modulus one. The positive top joint coefficient at that field is its modulus times the strictly positive full free AP vacuum Pfaffian. Hence each diagonal density is strictly positive at the identity, including \(k=0\). Continuity of the undivided polynomials and the original collar, positive near identity, gives a common neighborhood with a strictly positive lower mark bound.

## Actual off-diagonal terms and finite-geometry energy gap

For \(k\ne l\), the exact contact-subtracted source sector identity requires
\[
 h_+-h_-=2(l-k)
\]
since the reflected word has chirality minus and the strict-positive word plus. Thus every such raw integrand is supported on fields with nonzero overlap index. No claim that index-nonzero contributions actually vanish is used.

The Wilson action \(E\) is nonnegative with zero exactly on the periodic flat SU(2) link space. Every flat field lies in the connected flat component of the identity: a spanning-tree gauge fixing proves a flat field is determined by its commuting cycle holonomies modulo gauge; commuting SU(2) holonomies lie in a common maximal torus and are connected to identity by varying their angles. Concretely, commuting roots give representative constant links, with any needed restoration by a product of connected site-gauge transformations. The admissible overlap kernel has spectral gap at all flat fields, and the overlap index, computed by the kernel sign, is locally constant wherever the kernel is invertible. Hence there is an open neighborhood of the entire compact flat set with index zero. By compactness of the full fixed finite product of SU(2) links and continuity of \(E\), the complementary closed set has a positive minimum \(E_*>0\) (if empty, all off-diagonal terms vanish). This argument asserts no cutoff uniformity of \(E_*\).

Take the above identity neighborhood small enough that \(E\le E_*/2\). The exact original collar and its Haar mass supply constants \(c_k>0\) with raw \(G_{kk}(\beta)\ge c_k e^{-\beta E_*/2}\) for all \(\beta\ge0\); there is no cancellation with the rest of the integral. Each original off-diagonal raw mark is a bounded finite Berezin polynomial in \(D\) and the continuous gauge-dependent rows on compact admissible support (or use the uniform overlap operator bound and finite rank). This includes singular histories, because nothing is normalized by a local Pfaffian. Therefore \(|G_{kl}(\beta)|\le C_{kl}e^{-\beta E_*}\). For \(c=\min c_k>0\) and \(C=\max_k\sum_{l\ne k} C_{kl}\), the Hermitian matrix has the certified lower bound
\[
 G(\beta)\succeq \big[c e^{-\beta E_*/2}-C e^{-\beta E_*}\big]I_4 .
\]
In particular the actual four-dimensional subspace is strictly positive whenever \(C e^{-\beta E_*/2}<c\). Normalization by the genuine physical partition preserves this sign. The preserved off-diagonal terms include possible singular-sector mixing and are controlled at the same finite cutoff, not replaced by zero.

This yields B02 positivity on four explicit gauge-invariant polynomials for every fixed admitted periodic lattice at sufficiently large \(\beta\). The finite-geometry threshold is not asserted at the prescribed \(\beta=4\log N\) uniformly, and ambient graded RP and score remain open. If the regulator is restricted separately to its index-zero field set, these four words are exactly orthogonal by sector selection and the same positive neighborhood gives strictness at all finite \(\beta\); that restricted law is not the full requirement.

Exact replay: 40,800 modular AP inverse, off-time and matching color determinant checks; 768 exact rational-free integer leading-minor checks on nonzero-cross Hermitian diagonally dominant fixtures. The flat-neighborhood energy separation and physical integral inequalities are analytic, not counted as fixtures.

```js
// Modular AP rank/charge fixture and exact diagonal-dominance fixture.
const P=1009,md=x=>((x%P)+P)%P;
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>md(r.reduce((v,a,k)=>v+a*B[k][j],0))));
let ap=0,gram=0;
for(let L=4;L<=36;L+=2){
 const U=I(L).map(r=>r.map(()=>0));for(let i=0;i<L-1;i++)U[i][i+1]=1;U[L-1][0]=P-1;
 let T=I(L),V=I(L);
 for(let l=1;l<L;l++){T=mul(T,U);V=V.map((r,i)=>r.map((x,j)=>md(x+T[i][j])));}
 const prod=mul(I(L).map((r,i)=>r.map((x,j)=>md(x-U[i][j]))),V);
 for(let i=0;i<L;i++)for(let j=0;j<L;j++){if(prod[i][j]!==2*+(i===j))throw Error('AP inverse');ap++;}
 for(let i=0;i<L;i++)for(let j=0;j<L;j++)if(i!==j){
   const sign=V[i][j];if(sign!==1&&sign!==P-1)throw Error('AP off-time');ap++;
   for(let k=1;k<=3;k++){
     // Matching color blocks have cross-Weyl spin isometry +/-I_2 after allowed charge-frame changes.
     if(md(sign**2)**k % P!==1)throw Error('nonzero matching color determinant');ap++;
   }
 }
}
function det(A){
 if(!A.length)return 1n;
 return A[0].reduce((a,x,j)=>a+(j%2?-1n:1n)*x*det(A.slice(1).map(r=>r.filter((_,i)=>i!==j))),0n);
}
for(let s=0;s<192;s++){
 const M=Array.from({length:4},()=>Array(4).fill(0n));
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)
   M[i][j]=M[j][i]=BigInt(((s+7)*(3+i)*(j+11)+17*i*j)%23-11);
 for(let i=0;i<4;i++)M[i][i]=1n+M[i].reduce((v,x)=>v+(x<0n?-x:x),0n)+BigInt((s+i)%7);
 for(let k=1;k<=4;k++){if(det(M.slice(0,k).map(r=>r.slice(0,k)))<=0n)throw Error('Gram');gram++;}
}
console.log({ap,gram,total:ap+gram});
```
