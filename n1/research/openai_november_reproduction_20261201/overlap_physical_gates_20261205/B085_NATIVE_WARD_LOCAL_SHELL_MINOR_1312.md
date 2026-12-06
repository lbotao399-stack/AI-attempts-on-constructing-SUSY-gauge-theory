# Ward: finite local minorization on the original Wilson action shell

Let \(d\mu\propto\chi e^{-\beta E}dH\) be the actual finite-lattice collar law, \(P_e\) the fixed-\(E\) conditional expectation over link \(e\) (all other links fixed), and \(P=L^{-1}\sum_e P_e\) the random scan, where \(L\) is the number of links. At a point \(U_*\) in the positive open collar, assume all one-link gradients \(g_e\ne0\) and the projected mixed-Hessian link graph of the 12:42 result has a spanning tree \(T\). The old theorem gives these hypotheses almost everywhere for periodic widths at least three. There is a smooth local shell chart \((E,u)\), an open interval \(I\) around \(E(U_*)\), a ball \(B\subset\mathbb R^{3L-1}\), and \(\eta>0\) such that for \(K=5L-4\)
\[
 P^K(U,dV)\ \ge\ \eta\,\delta_{E(U)}(dE(V))\,\lambda_B(du(V)),
 \qquad U\in\mathcal T=\{E\in I,\ u\in B\}.
\]
Here \(\lambda_B\) is normalized Lebesgue in the chart (not a substitute for the collar law). This is a kernel minorization only on the local tube. The patch, constants, number of moves and per-step random-scan cost are cutoff dependent.

**Endpoint construction.** Use one one-link move on each link with both regular local endpoint coordinates varied, furnishing all \(2L\) individual tangent directions. For every tree edge \(ef\), choose smooth one-link tangent fields \(X_e,Y_f\) with nonzero mixed-Hessian bracket pairing at \(U_*\), as in the 12:42 theorem. Append the four legal moves in a commutator loop
\[
 \Phi_{X_e}^{\varepsilon}\circ
 \Phi_{Y_f}^{s}\circ
 \Phi_{X_e}^{-\varepsilon}\circ
 \Phi_{Y_f}^{-s},
\]
where \(s\) varies near zero and \(\varepsilon>0\) is fixed and sufficiently small. At \(s=0\) the loop is the identity at every nearby start. Its endpoint derivative in \(s\), divided by \(\varepsilon\), tends to a signed \([X_e,Y_f]\) at \(U_*\). Modulo the \(2L\) individual tangent directions, the mixed-Hessian proof sends these bracket directions to nonzero-weighted tree incidence columns in the zero-sum hyperplane of link energy velocities. They are independent. The active \(3L-1\) endpoint Jacobian therefore has nonzero determinant for small \(\varepsilon\), with leading determinant proportional to \(\varepsilon^{L-1}\) times the corresponding tree bracket determinant in any fixed regular shell chart. This determinant statement is about a chosen local parameterization, not a uniform chart size.

To turn flows into actual random moves, use smooth two-angle sphere coordinates near each intended one-link endpoint, centered along the smooth deterministic target where needed. Every move fixes the same \(E\) exactly; the center endpoints remain inside the positive open collar after shrinking the neighborhoods. Because \(g_e\ne0\), these are ordinary nondegenerate conditional spheres. The native angular conditional in each small patch has positive smooth density with a uniform positive local lower bound: on a one-link fixed-action sphere the Wilson factor is constant, the Haar coarea factor is independent of angular direction and cancels in normalization, and the positive collar is uniformly bounded below on the chosen patches and globally bounded above at the fixed cutoff. Parameterize all \(2K\) randomized coordinates; the deterministic chart above is a smooth subfamily through the central trajectory. The full endpoint derivative thus has rank \(3L-1\). Pick a nonsingular minor, freeze unused coordinates in a sufficiently small positive-volume box, and apply the inverse function theorem with parameters (initial point, energy, unused coordinates). After shrinking, the image always includes the same local ball in \(u\), the active Jacobian is bounded above, and integration over unused coordinates gives a uniform lower density on this ball. The random-scan probability \(L^{-K}\) of the prescribed order is then absorbed in \(\eta\). This proves the minorization with no replacement of the collar density or of a signed Ward mark.

## Finite-rate local residual of the true fixed-action twirl

For any \(f\in L^2(d\mu)\) let \(f_B(E)=\int_B f(E,u)\,d\lambda_B(u)\) and write \(\mathcal D(f)=\langle f,(I-P)f\rangle\). Jensen and minorization give
\[
 \int_{\mathcal T}|f-f_B(E)|^2d\mu
 \le \frac{1}{\eta}\iint |f(U)-f(V)|^2P^K(U,dV)d\mu(U)
 \le \frac{2K}{\eta}\mathcal D(f).
\]
The first inequality uses the tube for \(U\); integrating all \(U\) only increases the right side. The second follows from reversibility and \(1-x^K\le K(1-x)\) on the spectrum \([0,1]\) of \(P\), an average of orthogonal projections. Since \(x^{2m}(1-x)\le1/(2m+1)\) on \([0,1]\),
\[
 \|P^m\tau_i-(P^m\tau_i)_B(E)\|_{L^2(\mathcal T,d\mu)}
 \le \Big[\frac{2K}{\eta(2m+1)}\Big]^{1/2}\|\tau_i\|_{L^2(d\mu)}.
\]
No global spectral gap or uniform finite-cutoff comparability beyond this patch is assumed.

For the native paired Ward gap cost on \(\mathcal T\times\mathcal T\), put \(f_i=P^m\tau_i\), \(g_i=(P^m\tau_i)_B\circ E\), \(r_i=f_i-g_i\). The exact signed wedge difference is \(f_t\wedge f_u-g_t\wedge g_u=r_t\wedge f_u+g_t\wedge r_u\). Its gap-weighted \(L^1\) seminorm (with the usual factor \(1/2\)) is at most \(\mathrm{diam}(I)(\|r_t\|_{1,\mathcal T}\|f_u\|_{1,\mathcal T}+\|g_t\|_{1,\mathcal T}\|r_u\|_{1,\mathcal T})\). Hence the angular residual on this patch can be reduced to explicit \(m^{-1/2}\) error in the original positive reference law; the projected radial mismatch and the pairs outside the patch still have to be measured. This does not prove global shell connectivity, cutoff-uniform rates, or a nonzero signed Ward margin. No score credit.

The endpoint rank/sign mechanism was replayed in 72,320 exact integer assertions on synthetic local charts with \(E=\sum z_e+\sum_{ef\in T}x_ex_f\). Every move preserves total energy and moves only one block, the commutator produces the signed tree incidence direction exactly, and the resulting determinant is \(\varepsilon^{L-1}\). The fixture does not simulate a physical Wilson angular conditional.

```js
const ck=(ok)=>{if(!ok)throw Error('check '+checks);checks++};let checks=0;
for(let L=2;L<=16;L++)for(let seed=1;seed<=32;seed++){
 const T=Array.from({length:L-1},(_,j)=>[(seed*(j+3)+j*j)%(j+1),j+1]);
 const nb=Array.from({length:L},(_,i)=>T.flatMap(([e,f])=>e===i?[f]:f===i?[e]:[]));
 const x=Array.from({length:L},(_,i)=>BigInt((i*37+19*seed)%29-14)),
 y=x.map((q,i)=>q+BigInt(i)), z=y.map(q=>q*q-6n);
 const E=()=>z.reduce((a,b)=>a+b,0n)+T.reduce((a,[u,v])=>a+x[u]*x[v],0n);
 const initial=E();
 function move(i,s){z[i]-=s*nb[i].reduce((a,j)=>a+x[j],0n);x[i]+=s;ck(E()===initial);}
 for(let e=0;e<L;e++){move(e,BigInt(e-2));y[e]+=BigInt(5*e-seed);ck(E()===initial);}
 const eps=BigInt(seed+1);
 for(const [e,f] of T){
  const z0=[...z], x0=[...x], s=BigInt(7*e-3*f+seed);
  move(f,-s);move(e,-eps);move(f,s);move(e,eps);
  ck(x.every((q,i)=>q===x0[i]));
  for(let i=0;i<L;i++)ck(z[i]-z0[i]===eps*s*(i===f?1n:i===e?-1n:0n));
 }
 const B=Array.from({length:L-1},(_,i)=>T.map(([e,f])=>BigInt((i+1===f?1:0)-(i+1===e?1:0))));
 ck(B.every((row,i)=>row[i]===1n&&row.slice(0,i).every(q=>q===0n)));
 ck(B.reduce((a,row,i)=>a*eps*row[i],1n)===eps**BigInt(L-1));
}
console.log(checks);
```

### Compact regular-component gluing

At a fixed reference energy, any compact set in a single path-connected component of the regular bracket-spanning shell can be covered by finitely many of these patches together with finitely many connecting regular paths to one base patch. Choose positive open transition sub-balls in the successive overlaps along those paths. After shrinking the common energy interval, each chosen transition region has uniformly positive measure in each of its two shell charts, by smooth coordinate transitions near the central overlap point. Iterate the K-step lower kernels along each of the finitely many chains, integrating over the intermediate transition sub-balls. The resulting lower densities to a common sub-ball of the base patch are strictly positive. Padding at the base patch with repeated K-step returns to that same sub-ball brings every chain to the same finite length. Thus a uniform minorization from the finite compact cover to one base chart follows in a neighborhood of that reference energy, and the same Dirichlet/residual inequalities hold with the resulting finite constants. This says nothing about passage through exceptional critical points, other collar components, or a uniform cutoff-independent cost.
