# Specific above-minimum physical incoming directions: r=21, j=78, h=19

Research-only conditional consequence of the exact #1103 Hamiltonian H2 at head 3b919e867dbf1de65e9f7151e56543223b0f7da8 and the independently accepted actual J-only product incoming method. No full first-δ character or physical vanishing at this index, no grade.

For r≥9 and c(r)≤j<c(r+1)−3, H2 gives surjectivity of ∂ from scalar odd length r−1, derivative cost j−2 onto the entire scalar-axis length r cost j. Fix h≥r−2 and r+h even. For a scalar source exterior word G=x_{A_1}…x_{A_{r−1}}, lift each x_A by Z_A of Pencil (R0Z_A=t x_A) and append B^{(h−r+2)/2}. Its source even count is h+1, odd count r−1 and cost j−2, so N=j+2h preserved. H6 exact on these formal closed seed products gives R0(E D source)=t^h ∂G. The target formal polynomial is δ-closed. Thus R0 on the first cohomology hits every axis target word (and every scalar by equivariant projection), even without injectivity at this above-minimum order. By the actual relative seed calibration these explicit formal variations lie in limiting actual physical incoming; if h=r−2 the source contains no B and the already independent J-only argument is enough. Since δ preserves h, independent nonzero restrictions certify independent new incoming classes modulo the first image. No result on the kernel of R0 or other h sectors.

Concrete r=21, j=78: c(21)=76, c(22)−c(21)=6, so 76≤78<79 as required (excess two). h=19 yields N=116, n=(116−21)/2=47.5, w=116+21/2=126.5, β=174, physical charge 3 mod4. The source h+1=20,r−1=20 allows all factors J with B power zero; the exact physical q a_i=p_iΦ and one common normalized coefficient already proved suffice. Scalar axis weight multiplicity is exactly four, both by exact integer exterior weight dynamic programming (Cartan 0:107, Cartan 2:103) and the following independent closed finite count.

The cheapest 20 scalar jets fill orders 1,...,5 with cost70, and one order6 jet gives c(21)=76. At total cost78 four degree patterns exhaust all possibilities (each omitted lower letter must be replaced by one more top, costing at least one; a third omission would cost at least three):
- All lower degrees filled, one degree8: W_8, no scalar.
- One degree5 hole, one degree6 and one degree7: W_5⊗W_6⊗W_7, one scalar.
- One degree4 hole, two degree6: W_4⊗Λ²W_6 = W_4⊗(W_10⊕W_6⊕W_2), no scalar.
- Two degree5 holes, three degree6: Λ²W_5⊗Λ³W_6 = (W_8⊕W_4⊕W_0)⊗(W_12⊕W_8⊕W_6⊕W_4⊕W_0), three scalars.
The determinant lines of the filled layers are trivial, hole representations dual to the omitted factors and self-dual. The wedge decompositions follow by counting all weight sums of distinct weights in steps of two; alternatively direct exact generating polynomial ∏_{m=1}^8∏_{k=0}^m(1+u t^m z^{2k−m}) and coefficient u^21 t^78 gives m_0=107,m_2=103. The degree cap is j−c(20)=8. Total scalar multiplicity 4.

Therefore there exist at least four independent first-δ scalar classes in this h=19 target, detected by R0, that are in the actual physical limiting incoming space under the original physical hypotheses. This subtracts at least four from the unknown full first-differential scalar upper bound at (N116,r21); it does not claim the bound itself is four, and undetected scalar classes/other h′ still require their own computation. No assertion that above-minimum R0 is injective. The original finite H2 theorem is unchanged. All physical claims conditional on existing First/Ring/Curl/Expansion inputs, no measured/coincident source or gate claim.
Exact integer DP receipt (JavaScript BigInt; each letter is processed once; encode weight using |w|≤cost≤j):
```js
function cost(r) { let n=0,d=1; while(r){let k=Math.min(r,d+1);n+=d*k;r-=k;d++} return n; }
function axis(r,j){
  const cap=j-cost(r-1), W=2*j+1;
  const enc=(n,c,w)=>((n*(j+1)+c)*W+w+j);
  let a=new Map([[enc(0,0,0),1n]]);
  for(let m=1;m<=cap;m++) for(let k=0;k<=m;k++){
    let b=new Map(a);
    for(const [key,v] of a){
      const w=key%W-j, t=Math.floor(key/W), c=t%(j+1), n=Math.floor(t/(j+1));
      if(n===r || c+m>j) continue;
      const e=enc(n+1,c+m,w+2*k-m); b.set(e,(b.get(e)||0n)+v);
    }
    a=b;
  }
  const m0=a.get(enc(r,j,0))||0n, m2=a.get(enc(r,j,2))||0n;
  return [r,j,cost(r),cost(r+1)-cost(r),cap,m0.toString(),m2.toString(),(m0-m2).toString()];
}
```
Actual outputs: axis(21,78)=[21,78,76,6,8,"107","103","4"]; axis(20,72)=[20,72,70,6,7,"46","46","0"]; axis(26,109)=[26,109,106,6,9,"0","0","0"]. The r21 output has independent representation-theoretic count above. These are scalar axis exterior dimensions, NOT first-δ total dimensions.