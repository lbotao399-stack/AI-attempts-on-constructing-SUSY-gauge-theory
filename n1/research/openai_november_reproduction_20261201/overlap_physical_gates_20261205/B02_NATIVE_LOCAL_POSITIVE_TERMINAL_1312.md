# B02: localized positive-terminal pressure for exact index sectors

Keep the original bare strict-half rows and the contact-subtracted basis of the 12:42 packet. For each fixed gauge history choose an orthogonal projector \(P\) of dimension \(2p\) containing the ordinary rows (in dual conventions), preserving \(\gamma_5\) and the Majorana charge structure. One may complete the finitely many actual reflected/site-color rows by adjoining their chirality projections and their charge partners, retaining dimension bounded in terms of their number and keeping the same two half supports. A measurable basis choice is enough. This auxiliary projector makes no substitution in the physical gauge weight and is not part of the target reflected form.

Define \(p_{\tau,P}(U)=\mathrm{Pf}(C(D+\tau P))\) in the positive action orientation. It is nonnegative on all histories, including when \(D\) is singular. At regulating mass \(D_m=m+(1-m)D,\;m>0\), use \(B_m=PD_m^{-1}P|_{\operatorname{ran}P}\). It has nonnegative Hermitian part, and its determinant compression and Pfaffian ratio along real \(\tau\ge0\) are positive because \(B_m\) is chirality-Hermitian and \(I+\tau B_m\) has least singular value at least one. Also
\[
 \|\tau P(D_m+\tau P)^{-1}P\|
 =\|\tau B_m(I+\tau B_m)^{-1}\|\le 1.
\]
The last inequality follows by expanding \(\|(I+\tau B_m)v\|^2\).

Let \(g_1,\dots,g_r\) be an even ordinary word. To evaluate it in the **uncontacted** action, first add the auxiliary terminal, then multiply the integrand by its inverse nilpotent exponential. The latter is \(\prod_{j=1}^{p}(1-\tau\vartheta_{2j-1}\vartheta_{2j})\) in an ordered orthonormal charge frame of \(P\), with the pair orientation of the action. The term of extra degree \(2k\) is handled by the auxiliary Gaussian at \(m>0\), whose covariance compression on \(P\) has skew operator norm at most \(1/\tau\). The Gram Pfaffian bound gives \(\tau^{-(r+2k)/2}\prod_i\|g_i\|\) for each ordered choice of \(k\) added pairs: compress to their joint orthonormal span and factor the row volume, which is at most the product of the row norms. The inverse-terminal coefficient \(\tau^k\) cancels the extra scale exactly. Summing absolute values gives
\[
 |\mathrm{raw}_{D_m}(g_1,\ldots,g_r)|
 \le 2^p\,\tau^{-r/2}\,p_{\tau,P,m}(U)\prod_i\|g_i\|.
\]
Passing \(m\downarrow0\) in raw polynomial coefficients gives the same estimate through every singular stratum, without division by \(p_0\). For \(0<\tau\le1\) the contact-subtracted word satisfies the same bound up to a constant depending only on \(r\), since every removed same-chirality contact is bounded by the product of the corresponding two row norms and lowers degree. Use the exact index indicator for the fully subtracted pairing; equality need not hold after replacing its individual terms by positive majorants. In particular, each equal-excess block needs only the \(\mathrm{index}=0\) portion of the localized pressure, integrated in the original pre-Pfaffian gauge law and measured relative to the original vacuum \(Z_0\). Inserting this supplier in the mixed-equation null comparison retains the original crossed-equation damping. It is sufficient to bound this localized positive ratio for actual finite selected frames, not the whole-volume massive/filter pressure. No such uniform momentum- or position-dependent bound is established here. No sign claim follows for the remaining all-ordinary form.

## Exact singular decomposition of the localized pressure

Let \(\Pi\) be the kernel projector, \(R\) its orthonormal frame, \(h=\operatorname{rank}\Pi\), \(L=P\Pi P\), \(g=\operatorname{rank}L\), and \(Q\) the projection onto \(\ker L\) **within** \(\operatorname{ran}P\). Then \(Q\Pi=0\) and \(Q\) preserves chirality and charge. At every fixed field,
\[
 B_m=m^{-1}L+P D^+P+o_U(1).
\]
For \(g<h\), \(p_{\tau,P}=0\): the compressed determinant has pole order at most \(g\), while the original Pfaffian carries \(m^{h/2}\). When \(g=h\), splitting the determinant into positive range and null space of \(L\) and taking its Schur complement gives the exact pointwise ratio in the fixed scalar reference units:
\[
 \frac{p_{\tau,P}}{(1+\tau)^p}
 = |p_\perp|\alpha^{h/2}\sqrt{\det(R^*PR)}
   \,\det(I+\alpha^2 M_Q^\dagger M_Q)^{1/2},\quad
 \alpha=\frac{\tau}{1+\tau},\qquad M_Q=Q_+D^+Q_-.
\]
In fact on the positive range the leading determinant is \((\tau/m)^h\det' L\) with \(\det' L=\det(R^*PR)\), the Schur correction vanishes, and on \(Q\) the Hermitian part of \(QD^+Q\) is \(I_Q\). Its skew part is off chiral by chirality-Hermiticity, giving the displayed remaining cross determinant after factoring \(1+\tau\). The formula includes regular \(h=0\) with the empty radical determinant one. The orientation uses the nonnegative auxiliary Pfaffian; the formula only needs \(|p_\perp|\). In particular one-chirality empty cross and definite rank saturation recover the 12:42 scalar excess. On a contributing singular index-zero sector this explicitly requires projecting each half of the radical to its own retained chirality. This yields two finite-frame pressure suppliers: the original regular folded inverse and the raw weighted projected-radical factor multiplied by its remaining cross inverse. Positivity of the auxiliary pressure does not prove a positive original Ward/RP margin.

The fixture checks the squared determinant identity and charge-skewness for 9,216 exact comparisons on rational GW blocks with regular, two-dimensional, four-dimensional and projection-deficient kernels. Rational fixture computations do not test the physical gauge integral or the positivity argument, which is analytic.

```js
// Exact local positive-terminal Pf determinant replay (fixtures, not native gauge integrations).
const p=1009,N=12,I=Array.from({length:N},(_,i)=>i);
const mod=x=>((x%p)+p)%p;
const inv=x=>{for(let i=1;i<p;i++)if(mod(i*x)===1)return i;throw Error('zero inverse')};
const z=n=>Array.from({length:n},()=>Array(n).fill(0));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>mod(r.reduce((s,x,i)=>s+x*B[i][j],0))));
function det(A){A=A.map(r=>r.slice());let d=1;
 for(let i=0;i<A.length;i++){let j=i;while(j<A.length&&!mod(A[j][i]))j++;if(j===A.length)return 0;
 if(i!==j){[A[i],A[j]]=[A[j],A[i]];d=mod(-d);}
 const q=mod(A[i][i]);d=mod(d*q);const v=inv(q);
 for(let k=i+1;k<A.length;k++){const a=mod(A[k][i]*v);for(let l=i;l<A.length;l++)A[k][l]=mod(A[k][l]-a*A[i][l]);}}
 return d;}
const C=z(N);for(let j=0;j<N;j+=2){C[j][j+1]=1;C[j+1][j]=-1;}
const id=n=>Array.from({length:n},(_,k)=>Array.from({length:n},(_,j)=>Number(k===j)));
function add(A,B,t=1){return A.map((r,i)=>r.map((a,j)=>mod(a+t*B[i][j])));}
function frame(spec){const V=I.map(()=>Array(2*spec.length).fill(0));spec.forEach((es,j)=>es.forEach(([i,x])=>{V[i][2*j]=x;V[i+1][2*j+1]=x;}));return V;}
const pair=(t)=>[mod((1-t*t)*inv(1+t*t)),mod(2*t*inv(1+t*t))];
function gw(D,G,i,t){const a=mod(t*t*inv(1+t*t)),b=mod(t*inv(1+t*t)),q=mod(inv(t));
 for(let j=0;j<4;j++){D[i+j][i+j]=a;G[i+j][i+j]=1;}for(let j=0;j<2;j++){
 const e=(-1)**j;D[i+j][i+2+j]=mod(e*b);D[i+2+j][i+j]=mod(-e*b);
 G[i+j][i+2+j]=mod(-e*q);G[i+2+j][i+j]=mod(e*q);}
 return a;}
let checks=0;
const ck=x=>{if(!x)throw Error(checks);checks++;};
for(let seed=1;seed<=12;seed++)for(let i=1;i<=12;i++)for(let sector=0;sector<=3;sector++)for(let sample=0;sample<2;sample++){
 const D=z(N),G=z(N),R=[];
 let pp=1;
 if(sector===0)pp=gw(D,G,0,seed);
 else for(let j=0;j<4;j++){const isZero=(j<2&&((sector&1)!==0))||(j>=2&&((sector&2)!==0));D[j][j]=G[j][j]=Number(!isZero);if(isZero)R.push(j);}
 pp=mod(pp*gw(D,G,4,i)*gw(D,G,8,seed+i));
 const [f,g]=pair(seed),[x,y]=pair(i);
 const pSpec=[[[0,1]],[[4,f],[8,g]]],mSpec=sample?[[[2,1]],[[6,x],[10,y]]]:[[[6,x],[10,y]]];
 const S=pSpec.concat(mSpec);
 const V=frame(S),P=mm(V,tr(V));
 const Qspec=S.filter(es=>!es.some(([j])=>R.includes(j))),Q=frame(Qspec);
 for(const tau of [1,3,5,7]){
 const A=add(D,P,tau),CA=mm(C,A);ck(CA.every((r,a)=>r.every((v,b)=>mod(v+CA[b][a])===0)));
 const actual=det(CA);
 const rr=R.map(a=>R.map(b=>P[a][b])),l=det(rr);
 const q=Qspec.length;
 const comp=mm(mm(tr(Q),G),Q),delta=det(add(id(2*q),comp,tau));
 ck(actual===mod(mod(pp*pp)*mod(tau**R.length%p)*l*delta));
 }}
console.log({checks});
```
