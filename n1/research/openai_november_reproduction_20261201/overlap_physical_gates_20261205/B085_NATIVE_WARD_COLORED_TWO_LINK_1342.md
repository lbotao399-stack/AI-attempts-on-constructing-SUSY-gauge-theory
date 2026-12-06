# Ward: cutoff-uniform local angular relaxation via bounded-color physical sweeps

Assume the native collar has its fixed smooth nonnegative plaquette factors (products of such factors); for any other collar the proof requires the stated uniform local conditional lower and upper bounds separately. On a periodic hypercubic lattice of fixed dimension and widths at least three, write \(d\mu\propto\chi e^{-\beta E}dH\), \(P_e\) for the actual one-link conditional given all other links and \(E\). These are the 12:42/13:12 projections, not a new angular law. The cutoff-uniform result here is on a **two-link** shell; it is deliberately not a global fixed-action mixing theorem.

## Two-link shell with fixed quantitative margins

Fix consecutive perpendicular links \(e,f\) of a plaquette. Freeze all exterior links \(\xi\). The relevant action is the part \(E_{\rm loc}(x,y;\xi)\) from incident plaquettes only; the outside-only contribution is constant and may be discarded when specifying energy. On pairs where
\[
 |g_e|,|g_f|\ge a,\qquad
 \|\Pi_{g_e^\perp}H_{ef}\Pi_{g_f^\perp}\|\ge a,
\]
and all original incident collar factors are at least \(b>0\), there is a finite template cover of good parameters by tubes in the pair shell. It has size bounded by the margins \(a,b\), dimension and collar functions only, not \(\beta\) or volume. More precisely, the template selects an open set of exterior *local* parameters, an interval of local energies and a small ball \(B\) in a five-dimensional shell chart; it may be chosen as a finite cover, and any exterior sample can use its valid templates. With \(Q_{ef}=(P_e+P_f)/2\), on such a tube the sixth power obeys
\[
 Q_{ef}^{6}((x,y),d(x',y'))\ge \eta\,\delta_{E_{\rm loc}(x,y;\xi)}(dE_{\rm loc}')
  \lambda_B(du')
\]
for an \(\eta>0\) depending only on the same margins and dimension. No original collar probabilities outside the two-link neighborhood are divided out.

Proof: the 13:12 construction specializes to one move per link with two independent local endpoint parameters each, plus a four-move \(e,f,e,f\) commutator loop with one varying parameter and one nonzero fixed small displacement. The four angular columns span \(g_e^\perp\oplus g_f^\perp\); the last derivative divided by the displacement approaches a bracket with nonzero pair-energy exchange, bounded below in a suitable unit tangent choice by the stipulated mixed-Hessian margin. The inverse function theorem with exterior parameters yields a positive common lower pushforward density on a pair-shell chart. Only a number (depending on dimension) of neighboring link variables enters the Wilson/collar dependence, and they range in a compact SU(2) product; there are finitely many incident-plaquette types. All prescribed centers obey the positive lower-margin conditions and the derivatives and collar factors have the stated fixed regularity. Cover their compact set by finitely many parameter neighborhoods where the charts and positive lower densities persist, and take the smallest lower constant. In each one-link conditional the Wilson term is constant, the Haar coarea factor is constant across the angular sphere, the outside-only collar cancels, and the original incident product has a uniform positive lower bound in the used charts and a fixed upper bound in its normalization. Hence no factor \(e^{-\beta E}\), system-wide normalization, or global random-scan weight \(L^{-K}\) enters this constant; only the prescribed six steps of the two-link random scan, paid by \(2^{-6}\).

If \(f_B(\xi,E_{\rm loc})\) denotes the shell chart mean on \(B\), Jensen and the six-step Dirichlet comparison, then integration over the actual native exterior \(\xi\), give
\[
 \|1_{\mathcal T}(f-f_B)\|_{2,\mu}^2
 \le \frac{6}{\eta}\left(\|(I-P_e)f\|_{2,\mu}^2+\|(I-P_f)f\|_{2,\mu}^2\right).
\]
This follows from \(1-x^6\le6(1-x)\) on \([0,1]\) and \(\mathcal D_{Q_{ef}}=(\|(I-P_e)f\|^2+\|(I-P_f)f\|^2)/2\). The auxiliary Lebesgue chart mean is a local comparison; \(P_e\) and its density and all norms remain the original ones.

## Cutoff-uniform per-edge decay in colored sweeps

Color the graph of links that share a plaquette with \(C\) colors; a greedy coloring needs at most the maximum degree plus one, independent of the full lattice. For distinct links in the same color, the two \(P_e\) commute exactly. Condition on their exterior. No plaquette contains both; the local action separates as \(E_e(x)+E_f(y)+\text{constant}\), and the collar as the product of the two incident local factors times an exterior factor. An \(e\)-move fixes its local value \(E_e(x)\) and changes neither the \(f\)-staple nor its local collar nor its own angular conditional upon swapping the order (conversely for \(f\)); disintegration factors over the two independently sampled angle families. This argument never replaces conditionalization on the global energy \(E\): the projected move already holds the other link fixed and hence fixes its own local action. Let \(P_i\) be the product over one color, an orthogonal Markov projection; each piece preserves \(E\) and \(\mu\).

Put \(R=P_C\cdots P_1\), \(S=R^*R\), \(R_0=I\) and \(R_i=P_iR_{i-1}\). Thus \(S\) is an actual reversible palindromic sweep, preserving the original action marginal. With \(\mathcal D_S(f)=\|f\|^2-\|Rf\|^2\), orthogonality gives
\[
 \mathcal D_S(f)=\sum_i\|(I-P_i)R_{i-1}f\|^2,\quad
 \|(I-P_e)f\|\le\|(I-P_{c(e)})f\|\le\sqrt C\,\mathcal D_S(f)^{1/2}.
\]
The final inequality telescopes the increments of \(R_i f\) up to \(c(e)\), using the contraction of \(I-P_{c(e)}\) and Cauchy–Schwarz. The first inequality is nested projection range. Since \(S\) is positive, \(x^{2m}(1-x)\le(2m+1)^{-1}\) on its spectrum. Inserting \(S^mf\) into the preceding local comparison yields the per-good-edge estimate
\[
 \|1_{\mathcal T}(S^m f-(S^m f)_B(\xi,E_{\rm loc}))\|_{2,\mu}^2
 \le \frac{12 C}{\eta(2m+1)}\|f\|_{2,\mu}^2 .
\]
All constants here are cutoff-independent at fixed margins, for fixed dimension and collar. Color projections are carried out on the same native histories, preserve action pushforwards of each signed Ward mark, and by Jensen contract the weighted wedge from 12:12 for each sweep. This reduces the local angular mismatch at a uniformly controlled edge without the exponentially small global Doeblin constant. Uniform native good-cell abundance (or quantitative vanishing-margin adaptation), global shell component identification, and the radial signed margin are still open. In particular no assumption is made that the thermal weak-coupling histories enjoy fixed nonvanishing bracket margins; no score credit.

Replay: 9,120 exact checks. Discrete involutive projections verify commuting independent colors, exact energy preservation, squared telescoping and individual edge Dirichlet control for two colors. An independent polynomial shell fixture verifies exact one-link energy conservation and four-move bracket sign. These are arithmetic fixtures, not full Wilson integrations.

```js
let checks=0;const ck=x=>{if(!x)throw Error(checks);checks++;};
const N=256,ids=Array.from({length:N},(_,i)=>i),energy=x=>x>>6;
const flip=(i,x)=>((x>>((i+1)%6))&1)?x^(1<<i):x;
const Pe=(i,v)=>ids.map(x=>v[x]+v[flip(i,x)]); // actual P_e = Pe / 2
const cs=[[0,2,4],[1,3,5]],C=BigInt(cs.length);
const color=(g,v)=>g.reduce((h,i)=>Pe(i,h),v);
const dot=(v,w)=>v.reduce((a,x,i)=>a+x*w[i],0n),sq=v=>dot(v,v),sub=(v,w)=>v.map((x,i)=>x-w[i]),scale=(v,s)=>v.map(x=>x*s);
for(let i=0;i<6;i++)for(const x of ids){ck(flip(i,flip(i,x))===x);ck(energy(flip(i,x))===energy(x));}
for(const g of cs)for(const i of g)for(const j of g)for(const x of ids)ck(flip(i,flip(j,x))===flip(j,flip(i,x)));
for(let s=0;s<72;s++){
 const f=ids.map(x=>BigInt(((x+11)*(s+3)* (x%19+5)+23*x*x+49*s)%127-63));
 const R=cs.reduce((v,g)=>color(g,v),f), den=1n<<6n;
 const S=[...cs].reverse().reduce((v,g)=>color(g,v),R);
 const D=den*den*sq(f)-sq(R);ck(D>=0n);ck(dot(f,S)===sq(R));
 let u=scale(f,den),sum=0n;
 for(const g of cs){const n=color(g,u).map(x=>x/8n);sum+=sq(sub(u,n));u=n;}
 ck(sum===D);
 for(let i=0;i<6;i++)ck(sq(sub(scale(f,2n),Pe(i,f)))*den*den<=4n*C*D);
}
for(let s=1n;s<100n;s++){
 let x=[s,3n*s-11n],y=[4n*s,7n*s],z=[5n*s+1n,17n-s];
 const E=()=>z[0]+z[1]+x[0]*x[1], initial=E();
 const move=(i,q)=>{z[i]-=q*x[1-i];x[i]+=q;ck(E()===initial);};
 move(0,4n*s);move(1,11n-s);y[0]+=2n*s;y[1]-=7n*s;
 const eps=s+1n,h=6n*s-23n,old=[...z];move(1,-h);move(0,-eps);move(1,h);move(0,eps);
 ck(z[0]-old[0]===-eps*h);ck(z[1]-old[1]===eps*h);
}
console.log(checks);
```


## Thermal-scale version: constants need not deteriorate with the absolute gradient

The same bound holds uniformly on a scaled family of good tubes at centers with \(a\epsilon\le |g_e|,|g_f|\le A\epsilon\), \(0<\epsilon\le\epsilon_0\), fixed lower tangential mixed-Hessian margin, original incident collar margin \(b\), and both original staple magnitudes bounded below by \(a_0>0\). Here \(a,A,a_0\) are fixed. Center the links at \(U_e,U_f\) and use local coordinates \((X,Y)\) by \(U_e\exp(\epsilon X),U_f\exp(\epsilon Y)\), and normalized energy \((E_{\rm loc}(X,Y)-E_{\rm loc}(0,0))/\epsilon^2\). In a fixed small coordinate ball the scaled first derivatives are bounded by the gradient hypothesis and bounded Wilson Hessian; its scaled Hessian is the original Hessian at the center (using the fixed Lie coordinates for the two link tangent planes), and all scaled derivatives of order \(k\ge2\) have uniform bounds, since the \(k\)-th derivative brings \(\epsilon^k\). The first derivative and its chosen tangent restriction are bounded below at the center after scaling. Shrink the scaled ball each time by a uniform constant so these margins hold on the finite prescribed path. The rescaled actions have compact limits there, allowing \(\epsilon=0\) as a quadratic Taylor limit with the scaled gradients retained as compact auxiliary data.

For a fixed neighboring link position in that ball, the conditional one-link fixed-action sphere lies about its own true staple center. The Haar slice is parametrized by a unit direction on \(S^2\) at radius \(r=\sin\theta\), where \(|g_e|=\text{(fixed Wilson factor)}\ |\mathrm{staple}|\ r\) in the normalized link metric. The radius is between fixed multiples of \(\epsilon\), since staple magnitude also has a fixed upper bound in fixed dimension. The staple orientation varies smoothly because its magnitude is bounded below. In the scaled coordinates the local two-angle map on this sphere has uniformly bounded, uniformly nondegenerate derivatives, with spatial scale \(r/\epsilon\); call this map near the actual angular direction, on a fixed sufficiently small chart on the unit sphere. The coarea normalization is the same as before, so the lower native probability of such an angular chart does not shrink with \(r\). Either pole can be handled by its own original coordinate patch. Uniform \(C^k\) bounds, positive endpoint rank by the same scaled commutator construction, and compactness in scaled coordinates supply the same uniform lower density \(\eta\), now relative to a scaled five-dimensional chart. Additive exterior energies and the Jacobian for the positive reference shell measure do not enter the earlier Markov minorization/Jensen proof.

One may in particular take \(\epsilon=\beta^{-1/2}\): the local colored-sweep comparison is valid on the good patches with gradients of that thermal order and need not pay inverse powers of \(\beta\) merely from degenerating absolute sphere radii. This does not establish that the original signed observables are supported on these patches, or give a bound on anomalously small or large gradients or flat-staple neighborhoods. It is a local transfer estimate in the actual law, not a physical sign or change in score.
