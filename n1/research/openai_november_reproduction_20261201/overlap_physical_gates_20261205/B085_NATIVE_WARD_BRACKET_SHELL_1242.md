# Ward: fixed-action link twirl spans the native action shell locally

Let \(\Omega\) be the open region where the original collar density is positive, inside the product of SU(2) links, with native gauge law \(\chi e^{-\beta E}dH\). Work at finite periodic extents at least three in dimension at least two. \(E\) is the actual Wilson plaquette action. Write \(g_e=\nabla_e E\) using left unit quaternion frames. For each link the fixed-action conditional projection \(P_e\) was defined in the 12:12 packet, keeping the other links and total \(E\) fixed. At \(g_e\ne0\) its local accessible directions are exactly \(g_e^\perp\), not a direction measured with an approximate collar.

**Native bracket theorem.** At a point where all \(g_e\ne0\), let a graph on links have edge \(e,f\) if the mixed Wilson Hessian \(H_{ef}\) has nonzero restriction to \(g_e^\perp\times g_f^\perp\). If this graph is connected, the single-link fixed-action tangent fields and their first pairwise Lie brackets span the whole tangent of the total action level.

Indeed define \(L:T_U\to\mathbb R^{n_{\rm links}}\) by \(L(v)_e=(g_e,v_e)\). The kernel is exactly the span of single-link tangent directions, the map is onto, and the action tangent maps onto the zero-sum hyperplane. Extend at an edge tangent test vectors having mixed pairing \(h\ne0\) to smooth local fields \(X_e,Y_f\) supported in their respective link directions and tangent to the actual \(E\) everywhere near the point. The \(e\)-component of their bracket is \(-D_fX_e[Y_f]\), which contracted with \(g_e\) equals \(h\) by differentiating \((g_e,X_e)=0\) along \(Y_f\). The \(f\)-component gives \(-h\) by the corresponding identity for \(Y_f\), and all other components vanish. Connected graph incidence spans the zero-sum hyperplane. This proves the tangent assertion without a quantitative lower bound on \(h\).

**The hypothesis is generic on the actual Wilson lattice.** On product SU(2) the gradients, mixed Hessian and projected tangent block are real analytic. At the all-unit field the Hessian is a positive normalization times the linearized plaquette incidence form, separately on each of the three color coordinates. Its link-diagonal block is a positive scalar identity. For perpendicular links that are consecutive edges of some plaquette there is a unique shared plaquette at extents at least three; their mixed block is a nonzero scalar multiple of \(I_3\) in the flat frames. Near the flat field all \(g_e\ne0\) on a common dense open set, since none of the analytic gradients is identically zero. For sufficiently near flat fields, compressing this mixed block between any two tangent planes does not annihilate it: the planes share a unit vector and its quadratic pairing with the perturbation differs from the flat nonzero scalar by at most the operator-norm error. Hence \((|g_e|^2I-g_eg_e^\mathsf{T})H_{ef}(|g_f|^2I-g_fg_f^\mathsf{T})\) is not identically zero. The zero locus of a nontrivial analytic scalar sum of its squares has Haar measure zero in the connected product manifold. There are finitely many edges and links. The consecutive perpendicular adjacency graph is connected: a link can translate by a perpendicular unit step through a two-edge turn in a plaquette; it can translate along its own direction through a perpendicular link at its head; different axes meet at a site. Thus the bracket condition holds at almost every original field and on an open full-measure subset of \(\Omega\). This local statement does not need the small-angle cap to concentrate near the all-unit field; analyticity propagates the null-set statement.

**Common angular invariants and original-law limit.** On a small regular open chart where the condition holds, a common invariant \(P_e f=f\) for all links is locally a measurable function of \(E\), almost everywhere. At positive collar density the native gauge measure is locally equivalent to Haar in Lebesgue coordinates. Disintegrating in submersion coordinates (other links, \(E\), fixed-link two angles) shows the weak derivative of \(f\) in every smooth single-link action-tangent field vanishes. The distributional commutator kills \(f\) as well. Applying the spanning result on a smaller chart in coordinates \(E,y\) yields \(\partial_{y_j} f=0\), proving the local assertion. On each path component of a regular open level the local values agree along chart chains wherever this disintegration is defined. No identification across distinct regular components or across exceptional fields is used.

For example the random-scan averaging operator \(P=n_{\rm links}^{-1}\sum_e P_e\) is an actual self-adjoint positive contraction. The sequence \(P^n\) converges strongly in native \(L^2\) to the conditional expectation \(P_\infty\) onto the common invariant sigma algebra: the spectral theorem gives projection onto the eigenvalue 1, and its space is the common fixed space because \(\langle f,(I-P)f\rangle\) is the average of the squares \(\|(I-P_e)f\|_2^2\). Each step retains all signed action pushforwards and contracts the gap-weighted two-history wedge \(L^1\) cost from the 12:12 packet. This remains true for random scan since \(P\otimes P\) is a mixture of conditional expectations that preserve each of the two action values, including distinct links sampled in the two histories; Jensen applies term by term. Bounded \(E\) and \(L^2\) convergence justify passage to the exact invariant-limit wedge cost. If an additional physical result identifies common invariants globally with total action, this canonical limit is the wedge built from \(\mathbb E(\tau_t\mid E),\mathbb E(\tau_u\mid E)\). Neither global connectedness nor mixing rate nor smallness of this **remaining** paired signed cost follows from bracket spanning. This is an original-law structural step, not a physical Ward sign or score.

Finite exact fixture: 38,797 integer assertions over widths 3/4 and dimensions 2/3/4. It verifies connected adjacency, the correct oriented incidence-Hessian coefficients, positive link diagonal, and nonzero restrictions using common tangent vectors. It is not a numerical simulation of original interacting law.

```js

let checks=0;
function ck(x){if(!x)throw Error("fixture "+checks);checks++;}
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const dot=(a,b)=>a.reduce((r,v,i)=>r+v*b[i],0);
for(const d of [2,3,4])for(const L of [3,4]){
 const V=L**d,N=d*V;
 const shift=(x,i)=>x+(Math.floor(x/L**i)%L===L-1?1-L:1)*L**i;
 const A=Array.from({length:N},()=>new Map());
 const adj=Array.from({length:N},()=>new Set());
 for(let x=0;x<V;x++)for(let i=0;i<d;i++)for(let j=i+1;j<d;j++){
  const e=[x*d+i,shift(x,i)*d+j,shift(x,j)*d+i,x*d+j], s=[1,1,-1,-1];
  for(let k=0;k<4;k++){
   const f=e[(k+1)%4];adj[e[k]].add(f);adj[f].add(e[k]);
   for(let l=0;l<4;l++)A[e[k]].set(e[l],(A[e[k]].get(e[l])??0)+s[k]*s[l]);
  }
 }
 const seen=new Set([0]),q=[0];
 for(let k=0;k<q.length;k++)for(const f of adj[q[k]])if(!seen.has(f)){seen.add(f);q.push(f);}
 ck(seen.size===N);
 for(let e=0;e<N;e++){
 ck(A[e].get(e)===2*(d-1));
 for(const f of adj[e]){
  const H=A[e].get(f);ck(Math.abs(H)===1);
  const g=[1+(17*e)%23,2+(13*e)%19,3+(11*e)%17], h=[1+(17*f)%23,2+(13*f)%19,3+(11*f)%17];
  let u=cross(g,h);if(!dot(u,u))u=cross(g,[1,0,0]);
  ck(dot(g,u)===0&&dot(h,u)===0&&H*dot(u,u)!==0);
 }}
}
console.log(checks);

```
