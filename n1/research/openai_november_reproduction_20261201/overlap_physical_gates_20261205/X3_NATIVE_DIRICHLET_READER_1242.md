# X3/C14 transition-free weighted reader penetration in a native coercive cell

Fix any original gauge history and its exact AP overlap \(D\). Put \(H=D^\dagger D\). Both operator kernels obey uniform exponential bounds on the original finite metric graph. Let \(\Omega\) be any cell with nonempty complement and \(H_\Omega=\Pi_\Omega H\Pi_\Omega\ge \nu^2I\) as a form on its input support. This is the all-output singular gap of the original \(D\) on the cell, not a gap for a truncated first-order operator. Write \(\phi(x)=d(x,\Omega^c)\), \(W=e^{\alpha\phi}\) on the full graph, and take \(0<\alpha\le c\min(1,\nu)\) for a cutoff-independent sufficiently small \(c\).

For \(u\) supported on \(\Omega\), hermiticity of \(H_\Omega\) gives the exact real quadratic identity
\[
 \operatorname{Re}(u,W H_\Omega W^{-1} u)-(u,H_\Omega u)
 =\sum_{x,y\in\Omega}(u_x,H_{xy}u_y)
       \big[\cosh(\alpha(\phi_x-\phi_y))-1\big].
\]
The right side is real. Since \(\phi\) is 1-Lipschitz and \(|\cosh z-1|\le C z^2e^{|z|}\), Schur summation and exponential locality bound the error by \(C\alpha^2\|u\|^2\), uniformly on the lattice and in the gauges. Thus the weighted form is bounded below by \(\tfrac12\|D u\|^2\). Also \(\|W^{-1} D W-D\|\le C\alpha\) by the same argument with the first-order exponential difference and uniform locality of \(D\).

Take now the literal reader \(v\), allowing a Pfaffian-saturated column, and let its true source be \(f=Dv\). The exact boundary/source split is
\[
 H_\Omega v_\Omega=\Pi_\Omega D^\dagger f-\Pi_\Omega H\Pi_{\Omega^c}v .
\]
Test the weighted equation against \(u=Wv_\Omega\). The first source obeys
\[
 |(u,W\Pi_\Omega D^\dagger f)|=|(W^{-1}DWu,W f)|
 \le C\|D u\|\|W f\|.
\]
For a graph path from \(x\in\Omega\) to \(y\notin\Omega\), \(\phi(x)+d(y,\Omega)\le d(x,y)+1\); hence, reserving a small positive fixed exponential rate \(c_0\) for the exterior depth, a Schur bound gives
\[
 \|W\Pi_\Omega H\Pi_{\Omega^c} v\|\le C\|e^{-c_0d(\cdot,\Omega)}v_{\Omega^c}\| .
\]
With the true gap \(\nu\), the two source bounds and the real form yield
\[
 \|1_{\{\phi\ge r\}}v\| \le
   C\nu^{-1}\|e^{-\alpha(r-\phi)}f\|
   + C\nu^{-2}e^{-\alpha r}\|e^{-c_0d(\cdot,\Omega)}v_{\Omega^c}\|.
\]
If \(f\) is supported at depth at most \(r_0<r\), the first term picks up \(e^{-\alpha(r-r_0)}\) rather than merely using the norm of the whole \(f\). In general the displayed exponential profile keeps original source and boundary terms separately; it does not assert that either is small. There is no taper-gradient absorption or replacement of the full reader by a flat proxy. For a gauge-measurable random cell on an event \(\nu\ge g\), take deterministic \(\alpha=c\min(1,g)\), then square and integrate against the same original positive weight (or the total variation for an upper bound on an original signed mark). The actual sufficient supplier is the resulting original weighted source/boundary moment, not the event probability alone.

The true physical uncontacted \(D_m=m+(1-m)D\) obeys \(H_m=m^2I+(1-m^2)H\) by the overlap identities. It gives the same estimate with true source \(D_m v\), \(\nu_m^2=m^2+(1-m^2)\nu^2\), and boundary factor \(1-m^2\) in front of the second term. If \(v\) is an actual contacted reader satisfying \((D_m+\tau P)v=j\), keep \(D_m v=j-\tau Pv\) with the true terminal; this uses no locality of \(P\). The remaining required estimates are useful coercive cell gaps and native conditional boundary/source moments; this does not certify X3/C14 or alter the score.

Exact algebra replay verified 25,032 modular identities on 2,256 signed AP finite-range operator fixtures. It checks the symmetric weighted kernel and literal source/boundary split but not physical gauge abundance.

```js
let ncheck=0, fixtures=0;
const p=1009, mod=x=>((x%p)+p)%p;
function pow(x,k){let z=1;for(let j=0;j<k;j++)z=mod(z*x);return z}
const inv=x=>pow(x,p-2), dot=(x,y)=>mod(x.reduce((r,a,i)=>r+a*y[i],0));
function ck(x){if(!x)throw Error('failure at '+ncheck);ncheck++;}
for(let n=8;n<=24;n+=2) for(let L=2;L<n;L++) for(let start=0;start<n;start++) {
 const dist=(x,y)=>Math.min(modN(x-y),modN(y-x)),modN=x=>((x%n)+n)%n;
 const X=Array.from({length:n},(_,i)=>i), inside=X.map(x=>modN(x-start)<L);
 const W=X.map(x=>pow(2,Math.min(...X.filter(y=>!inside[y]).map(y=>dist(x,y))))), Wi=W.map(inv);
 const D=Array.from({length:n},()=>Array(n).fill(0));
 for(const x of X)for(const [k,a] of [[0,3],[1,-2],[3,-1]])D[x][(x+k)%n]+=x+k<n?a:-a;
 const H=X.map(x=>X.map(y=>D.reduce((s,r)=>s+r[x]*r[y],0)));
 const mat=(A,z)=>A.map(x=>dot(x,z));
 const v=X.map(x=>mod(17*x*x+13*L*x+3*start*x+start+1));
 const g=X.map(x=>inside[x]?v[x]:0);
 const C=mat(H,g.map((a,i)=>mod(a*Wi[i]))).map((a,i)=>mod(a*W[i]));
 const lhs=mod(2*(dot(g,C)-dot(g,mat(H,g))));
 const rhs=mod(X.reduce((acc,x)=>acc+X.reduce((sum,y)=>sum+g[x]*H[x][y]*g[y]*mod(W[x]*Wi[y]+W[y]*Wi[x]-2),0),0));
 ck(lhs===rhs);
 const f=mat(D,v), out=v.map((a,i)=>inside[i]?0:a), DT=X.map(x=>X.map(y=>D[y][x])), rhs2=mat(DT,f).map((a,i)=>mod(a-mat(H,out)[i]));
 const Hg=mat(H,g);X.forEach(i=>{if(inside[i])ck(Hg[i]===rhs2[i])});
 fixtures++;
}
console.log({ncheck,fixtures});
```
