# B02 mixed chirality pairing-sensitive massive supplier

For a fine field, let \(D\) be the original normal overlap matrix with \(D+D^\dagger=2D^\dagger D\) and \(\gamma_5D\gamma_5=D^\dagger\), and let \(C\) be the unitary charge-skew convention preserving both chiralities. Write \(h_\pm\) for chiral zero dimensions, \(h=h_++h_-\), \(n\) for full fine fermion dimension, and \(\Pi\) for the orthogonal kernel projector. Take \(r_\pm\) bare ordinary rows of respective chirality **after reflection**. The finite Berezin generating polynomial is the complement Pfaffian times the exterior product of all \(h\) projected radical one-forms times the exponential of the complement covariance. Since the radical wedge is top degree in those one-forms, its product with the missing radical contact vanishes, and same-chirality covariance can be replaced by the usual identity contact. The off-chirality covariance is \(M=(D^+-(I-\Pi))C^{-1}\), up to the common overall Fourier sign convention. It is skew; hence its singular spectrum, counting with multiplicity, consists of two identical copies of that of the rectangular off-chirality block. On the other hand, before unitary multiplication by \(C^{-1}\), its nonzero singular values are \( (s^{-2}-1)^{1/2}\) for the nonzero fine overlap singular values \(s\), omitting zeros at \(s=1\). The repeated pair convention on \(CD\) therefore matches the \(k\) largest rectangular singular values to \(k\) distinct fine Takagi \(s_i\) factors counted with multiplicity; no factor is used twice.

If some \(h_\chi>r_\chi\), the entire raw coefficient vanishes. Otherwise, after choosing radical labels, terms with \(k\) mixed pairs group into \(k\times k\) determinants of the mixed block between the corresponding row collections (remaining labels form pure contact Pfaffians), for \(0\le k\le\min(r_+-h_+,r_--h_-)\). The radical determinants are bounded by products of their row norms; same-chirality contact Pfaffians cost a constant depending on \(r=r_++r_-\). The mixed determinant is bounded using the norm on the \(k\)-th exterior power of its rectangular block times the product of the two row Gram-volumes, each at most the corresponding product of row norms. This expansion uses a finite number of label choices depending only on \(r\), not the cutoff.

For \(0<m<1\), the true physical mass \(D_m=m+(1-m)D\) makes a fine singular value \(s\) into \(s_m=(m^2+(1-m^2)s^2)^{1/2}\), including \(s_m=m\) on the radical. For each selected mixed \(s\), multiplication by its complement Pfaffian factor \(s\) turns the inverse-type factor into \(\sqrt{1-s^2}\le1\le s_m/m\). Every untouched \(s\) is at most \(s_m/\sqrt{1-m^2}\). Hence, uniformly on all fields for which \(h_\pm\le r_\pm\),
\[
 |\mathrm{raw\ ordinary}|
 \le C_r\Big(\prod_i\|g_i\|\Big) m^{-h/2-\min(r_+-h_+,r_--h_-)}
       (1-m^2)^{-(n-h)/4}\,|\mathrm{Pf}(CD_m)| .
\]
On index-zero fields the power of \(m^{-1}\) is exactly \(\min(r_+,r_-)\) in this bound. At \(m=n^{-1/2}\) the dimension factor outside the massive Pfaffian is therefore \(O_r(n^{\min(r_+,r_-)/2})\). In particular an arbitrarily long ordinary word in one chirality plus one row of opposite chirality costs at most \(O_r(\sqrt n)\), whereas the unrefined pressure bound scales with total degree. For a fully same-chirality word at index zero, use the 11:42 conclusion with no massive pressure, since either no kernel is present or the opposite-chirality radical is unsaturated. On nonzero-index fields the displayed h-dependent support and power can be retained sector by sector. Normalization still requires the actual original gauge average of the massive Pfaffian in the contributing sectors relative to the massless partition, or another genuine ambient estimate. No full RP or score implied.

Exact fixtures: 56,574 assertions modulo 1009 with 6 different \((h_+,h_-)\), two nonzero rational Ginsparg-Wilson blocks, and 7 parameter seeds. All ordinary coordinate subsets of even degree were replayed through complementary principal Pfaffian signs, neutral contact restrictions, and the skew inverse on the full regular complement. Tests check finite algebra, not physical positive-mass pressure.

```js

const P=1009, F=x=>((x%P)+P)%P;
const inv=x=>{for(let k=1;k<P;k++)if(F(k*x)===1)return k; throw Error('nonunit '+x);};
function pf(A,ix){
 if(!ix.length)return 1; if(ix.length&1)return 0;
 let r=0;for(let k=1;k<ix.length;k++)if(A[ix[0]][ix[k]]) r+=(-1)**(k+1)*A[ix[0]][ix[k]]*pf(A,ix.slice(1,k).concat(ix.slice(k+1)));
 return F(r);
}
let count=0;
for(const [hp,hm] of [[0,0],[2,0],[0,2],[2,2],[4,0],[0,4]])for(let seed=1;seed<=7;seed++){
 const h=hp+hm,n=h+8,N=Array.from({length:n},(_,i)=>i);
 const alloc=()=>N.map(()=>N.map(()=>0)),A=alloc(),B=alloc(),K=alloc(),C=alloc(),ch=N.map(i=>+(hp<=i&&i<h));
 const fill=(R,i,j,x)=>{R[i][j]=F(x);R[j][i]=F(-x);};
 for(let i=0;i<h;i+=2) fill(C,i,i+1,1);
 for(let j=0;j<2;j++){
  const i=h+4*j,t=seed+j,g=inv(1+t*t),a=F(t*t*g),b=F(t*g);
  ch[i+2]=ch[i+3]=1;
  fill(C,i,i+1,1);fill(C,i+2,i+3,-1);
  fill(A,i,i+1,a);fill(A,i+2,i+3,-a);fill(A,i,i+3,b);fill(A,i+1,i+2,-b);
  fill(B,i,i+1,-1);fill(B,i+2,i+3,1);fill(B,i,i+3,-inv(t));fill(B,i+1,i+2,inv(t));
  fill(K,i,i+1,-1);fill(K,i+2,i+3,1);
 }
 for(const i of N)for(const j of N){
  const ab=F(N.reduce((s,k)=>s+A[i][k]*B[k][j],0));
  if(ab!==+(i===j&&i>=h)) throw Error('inverse');count++;
 }
 const pv=pf(A,N.slice(h));
 for(let mask=0;mask<(1<<n);mask++){
  const I=N.filter(i=>(mask>>>i)&1),J=N.filter(i=>!((mask>>>i)&1)),r=I.length;if(r&1)continue;
  const crossings=J.reduce((s,j)=>s+I.filter(i=>i<j).length,0);
  const exact=F((-1)**(r*(r-1)/2+crossings)*pf(A,J));
  const allK=J.every(j=>j>=h),Q=I.filter(i=>i>=h);
  const rhs=allK?F((-1)**(h*(h-1)/2)*pv*pf(B,Q)):0;
  if(exact!==rhs)throw Error([r,h,seed,I,exact,rhs]);count++;
  if(allK&&Q.every(i=>ch[i]===ch[Q[0]])){
    if(pf(B,Q)!==pf(K,Q))throw Error('contact');count++;
  }
 }
}
console.log(count);

```

## Native octave filter variant

The same pairing-sensitive exponent multiplies the actual filtered product. Replace each surviving unconsumed s by qμ(s) = (s^(2k) + μ^(2k))^(1/(2k)); each of the h/2 omitted zero pairs and each selected mixed pair is recovered using qμ(s) ≥ μ. The raw coefficient is thus at most C_r times the row norms times μ^(−h/2−min(r+−h+,r−−h−)) Pμ(D), without the (1−m²) dimension factor. This is directly compatible with μ of order b^−1 and the fixed-history positive-scale octave criterion. The unmarked vacuum octave margin is still open.
