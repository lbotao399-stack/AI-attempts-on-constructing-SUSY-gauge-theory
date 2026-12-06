# B02: chirally contact-subtracted reflected blocks select the exact lattice index

Use the literal massless overlap and AP reflection. For every positive-half bare source word define an invertible triangular change of basis: subtract just the same-chirality identity contacts inside that half, by multiplying its ordered Grassmann generating series by the exponential of the negative contact quadratic. In source order the contact kernel is \(C^{-1}\) compressed to a common chirality; the raw-insertion convention in main's force-word note carries the opposite sign. The subtracted terms keep strict half support: the charge contact acts on one site. This change of basis is filtration-triangular with diagonal one, so does not remove any polynomial from the linear span. Bounded gauge-coefficient words and the original AP physical marks are allowed.

The reflection carries the subtraction to the same subtraction on the reflected word: \(\Theta\) reverses the ordered slots, and \(S C^{-1}S^T=-C^{-1}\) supplies the correct reflected contact. In the Weyl convention \(S=C\gamma_4 r_\theta\), \(C\) preserves the Weyl spaces and the spin reflection exchanges them. One can avoid that spin convention altogether by counting chiral labels *after actual reflection*. There is no same-chirality contact across halves because physical row supports are on disjoint fine sites, including the AP link-plane reflection.

At a fixed gauge field let \(h_\pm=\dim_\mathbb C(\ker D\cap \mathrm{Weyl}_\pm)\) and \(h=h_++h_-\). The oriented raw Berezin functional equals the reduced Pfaffian times the top wedge of the \(h\) radical source forms times the regular-complement Grassmann exponential. The compressed pseudoinverse covariance on each Weyl space is the identity contact minus the kernel compression, by \((D^++D^{+\dagger})/2=I-\Pi_0\) and \(\gamma_5D^+\gamma_5=D^{+\dagger}\). The missing kernel term is a two-form supported in the span of those same radical linear forms. Its positive exterior powers annihilate their top wedge, so replace it by the full identity contact before any integral or division. The two half subtractions remove the whole identity contact, without changing the opposite-chirality covariance, because the cross-half contact was zero. What remains is one top radical wedge and the exponential of the purely off-chiral regular kernel. Consequently the full raw coefficient with reflected ordinary counts \(r_+,r_-\) can be nonzero only if
\[
 r_\pm\ge h_\pm,\qquad r_+-h_+=r_--h_-\quad\Longleftrightarrow\quad
 r_+-r_-=h_+-h_-\quad\text{when }r_\pm\ge h_\pm .
\]
After choosing the radical labels it is a complete opposite-chirality mixed determinant, not a sum with residual diagonal contact Pfaffians. Its sign is inherited from the ordered source expression. This rule works through all zero-mode strata, on each actual history before normalization. No axial-anomaly change of variables or small-field truncation is needed.

In particular if the original two words have the same excess of plus rows over minus rows, their reflected pair has \(r_+=r_-\) and **every nonzero-index sector contributes zero**. All diagonal Gram entries of fixed-chirality homogeneous contact-subtracted words are therefore supported on index zero, even if the index-nonzero gauge set has positive Haar measure. Within index zero the cross-Gram splits into equal-chirality-excess blocks. Cross terms between different excesses in the full law can only be supported on the designated nonzero index equal to their excess difference; if no admissible field has that index, the entry is exactly zero. This eliminates every other sector from the exact estimate, but does not assert reflection positivity in the surviving sector or control the cross-sector matrix. A triangular change of basis by itself cannot make the form positive.

The same conclusion inserts into the 11:12 mixed equation half-Wick factorization. Its equation-to-ordinary contacts are independently removed by that normalization. The ordinary same-chiral subtraction commutes at the generating-polynomial level with the equation subtraction, since both multipliers are even. The determinant of reflected equation tags is unchanged; the remaining ordinary factor is precisely the contact-subtracted coefficient just described. Thus in equal-excess blocks its original integrated bound only needs the index-zero mixed pressure, not the entire massive/filtered pressure. The previously established degree-dependent filter comparison can be integrated with the exact sector indicator. The physical pressure ratio and surviving ordinary sign remain open; no full B02 credit.

Replay: 53,928 exact forbidden-coefficient zero assertions modulo 1009, with 5,418 nonzero admissible coefficients and 7,014 coefficients changed by the subtraction. The fixture uses rational GW blocks, two orthogonal time sites and different chiral kernels, and independently expands signed complementary Pfaffians before applying the contact exponential. This verifies signs and selection, not physical RP.

```js
const M=1009,n=8,N=1<<n, idx=Array.from({length:n},(_,j)=>j), b=i=>1<<i;
const mod=x=>((x%M)+M)%M;
const inv=x=>{for(let i=1;i<M;i++)if(mod(i*x)===1)return i;throw Error('inverse')};
const z=()=>idx.map(()=>idx.map(()=>0)), tr=A=>A.map((r,i)=>r.map((x,j)=>A[j][i]));
const mm=(A,B)=>A.map(r=>r.map((_,j)=>mod(r.reduce((s,v,k)=>s+v*B[k][j],0))));
const C=z();for(let i=0;i<n;i+=2){C[i][i+1]=1;C[i+1][i]=-1}
const pf=(A,ls=idx)=>!ls.length?1:ls.length%2?0:mod(ls.slice(1).reduce((r,j,k)=>r+(-1)**k*A[ls[0]][j]*pf(A,ls.slice(1).filter(x=>x!==j)),0));
const sign=(i,j)=>{let k=0;for(const u of idx)if(j&b(u))for(let v=u+1;v<n;v++)if(i&b(v))k++;return (-1)**k};
const mul=(A,B)=>{const v=Array(N).fill(0);for(let i=0;i<N;i++)if(A[i])for(let j=0;j<N;j++)if(B[j]&&!(i&j))v[i|j]=mod(v[i|j]+sign(i,j)*A[i]*B[j]);return v;};
function factMono(m){let k=0;for(const i of idx)if(m&b(i))k++;return k;}
let ncheck=0, diff=0, hits=0;
for(let t=1;t<=7;t++)for(let u=1;u<=4;u++)for(let s=0;s<9;s++){
 const D=z(),O=z(); let h=[0,0];
 // Room order is +, -, +, - in consecutive charge pairs, left = sites 0..3.
 for(let i=0;i<2;i++){
   let at=4*i, a=mod(t*t*inv(1+t*t)),j=mod(t*inv(1+t*t));
   if((s+2*i)%3===0){
     for(let k=0;k<4;k++){let typ=(Math.floor(s/(i+1))+Math.floor(k/2)+i)%3;D[at+k][at+k]=typ===1?0:1;if(typ===1)h[Math.floor(k/2)]++;}
   }else{
     for(let k=0;k<4;k++)D[at+k][at+k]=a;
     for(let k=0;k<2;k++){D[at+k][at+2+k]=(-1)**k*j; D[at+2+k][at+k]=-((-1)**k)*j;}
   }
 }
 for(let k=0;k<4;k++){
   let v=u+k,c=mod((1-v*v)*inv(1+v*v)),d=mod(2*v*inv(1+v*v));
   O[k][k]=O[k+4][k+4]=c; O[k][k+4]=d; O[k+4][k]=-d;
 }
 // Equal rotations on two spin members preserve C and chirality.
 for(const k of [1,3]) {const v=O[k-1][k-1],w=O[k-1][k+3];O[k][k]=O[k+4][k+4]=v;O[k][k+4]=w;O[k+4][k]=-w;}
 const A=mm(C,mm(O,mm(D,tr(O))));
 const W=Array(N).fill(0), U=Array(N).fill(0);
 for(let m=0;m<N;m+=1){
   const q=factMono(m);
   if(q%2===0)W[m]=mod((-1)**(q*(q-1)/2)*sign(m,(N-1)^m)*pf(A,idx.filter(j=>!(m&b(j)))));
 }
 U[0]=1;
 let T=U;
 // Source-generating contact covariance is C^{-1}; subtract it, not the raw insertion sign.
 for(let i=0;i<n;i+=2){const P=U.slice();P[b(i)|b(i+1)]=1;T=mul(T,P);}
 let R=mul(W,T);
 for(let m=0;m<N;m++){
   const zero=idx.filter(x=>(b(x)&m)&&x%4<2).length, one=factMono(m)-zero;
   const forced=(zero-one!==h[0]-h[1]||zero<h[0]||one<h[1]);
   if(forced){if(R[m]!==0)throw Error([t,u,s,m,R[m],h]);ncheck++;}
   else if(R[m]!==0)hits++;
   if(R[m]!==W[m])diff++;
 }
}
if(!diff||!hits)throw Error('vacuous');
console.log({ncheck,diff,hits});
```
