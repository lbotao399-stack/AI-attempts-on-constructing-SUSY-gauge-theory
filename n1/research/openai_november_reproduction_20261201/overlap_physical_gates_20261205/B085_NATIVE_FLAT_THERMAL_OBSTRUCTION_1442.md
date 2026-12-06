# B08.5: a deterministic flat-holonomy pressure supplier is thermally negligible

Use the canonical SU(2) adjoint overlap normal Wilson kernel with AP temporal seam, fixed four-dimensional aspect ratios \(L_i\asymp N\), nearest-neighbor donor Wilson parameter and genuine plaquette collar times Wilson action. The physical mass scale is \(\mu\asymp N^{-1}\); fix \(k>2\) and \(P_{\mu,k}(U)=\prod_{j=1}^{n}(s_j(D)^{2k}+\mu^{2k})^{1/(4k)}\) over the full complex singular list. There are \(n=12\prod_i L_i=O(N^4)\) singular values including charge-pair multiplicity. The result below concerns the original **unmarked** nonnegative law \(d\mu_g\propto \chi e^{-\beta E}\,dH\), or its same-field filtered tilt \(d\nu_\mu=P_{\mu,k}\,d\mu_g/\mathbb E_{\mu_g}P_{\mu,k}\); no signed mark or independently tilted ensemble is substituted.

## Deterministic supplier near any commuting flat holonomy

In a flat gauge class with commuting torus holonomies, shift Fourier grids in each color by the corresponding adjoint holonomy phase; AP shifts the temporal grid by half a step. In each color remove the single momentum minimizing all four distances to zero separately (fix any ties), which removes four spin values per color, at most 12 total. Any remaining momentum has at least one component at distance \(\ge\pi/L_i\) from zero. For the native flat overlap symbol \(s(p)^2\ge W(p)/24\), \(W(p)=\sum_i(1-\cos p_i)\); the bound was proved directly in the earlier native Dirichlet symbol comparison. Since \(1-\cos t\ge2t^2/\pi^2\) on the shortest angle \(|t|\le\pi\), the hard singular values have floor \(c/N\). At singular threshold \(s\le t\), momentum in every coordinate lies in an interval of length \(O(t)\), containing at most \(1+C L_i t\) points on any shifted grid. Thus the count with the removed modes excluded is \(\le C(Nt)^4\), uniformly over holonomies for all \(t\) above the floor. Removing the 12 smallest singular values instead can only decrease this residual count at each threshold, even if the removed nearest momenta are not ordered in the full list.

If a genuine gauge history is at gauge-aligned sup-link distance at most \(\epsilon/N\) from this flat class, then the finite row-neighborhood Wilson bound gives \(\|X_U-X_\mathrm{flat}\|\le C\epsilon/N\). The uniform positive gap of \(X^\dagger X\) on the canonical collar and the positive polar functional calculus (resolvent integral) give \(\|D_U-D_\mathrm{flat}\|\le C'\epsilon/N\) with constants independent of cutoff. For a fixed sufficiently small \(\epsilon\), singular-value Weyl comparison preserves the hard \(c/(2N)\) floor and the \(C(Nt)^4\) count. Dyadic bins from \(c/(2N)\) to \(1\) then show
\[
 \frac1{4k}\sum_{j>12}\log(1+(\mu/s_j)^{2k})\le C_k(N\mu)^{2k},
\]
because each bin's occupancy grows no faster than \(2^{4l}\) and the contribution of any single mode decreases like \(2^{-2kl}\). Hence only the 12 actual smallest singular values can obstruct polynomial pressure on this event; a genuine \(s_{\min}\ge N^{-M}\) there would cost only \(O_M(\log N)\) in the full pressure log. The argument does not exclude exact zero fields.

## Proof the sufficient flat-aligned event is too rare at physical coupling

Take \(\beta=4\log N\) and normalize each actual smooth plaquette collar factor to be \(\le1\), which changes none of the probabilities. It is bounded below by one fixed \(c>0\) on a fixed neighborhood of plaquette identity. Let \(T_N\) be the event that every plaquette angle is \(\le C_0/N\); any of the flat-aligned fields above belong to \(T_N\) by the plaquette product and gauge invariance, independent of the chosen holonomy or aligning gauge transformation.

Color the link incidence graph whose edges join links in a common plaquette. Its degree is bounded by dimension, so a single independent color has at least \(c_0N^4\) links. Conditional on the true outside links, densities of those chosen links factor exactly in the original gauge law, since each plaquette mentions at most one chosen link. If the local event of small angles on all its incident plaquettes is nonempty, one such link position has every incident plaquette within \(C_0/N\) of identity. In a Haar ball of radius \(c_1/\sqrt\beta\) around that position the original collar factors remain bounded below and all incident action sums are \(O(1/\beta)\). Thus the unnormalized conditional denominator is at least \(c_2\beta^{-3/2}\). Prescribing the small angle on just one incident plaquette restricts that link to a translated Haar ball of volume \(O(N^{-3})\); with collar and Wilson factor \(\le1\), this bounds its event numerator. An empty event has probability zero. Therefore
\[
 \mu_g(T_N)\le(C\beta^{3/2}N^{-3})^{c_0N^4}
              \le e^{-c_3N^4\log N}
\]
for large \(N\). This argument avoids a union over possible gauge alignments.

The same rarity holds after the genuine filtered unmarked tilt. The numerator multiplier has uniform upper bound \(P_{\mu,k}\le(1+\mu^{2k})^{n/(4k)}\) since \(D\) is a contraction. For the denominator, restrict each link independently to radius \(c_1/\sqrt\beta\) around identity. On that wider ball all plaquettes are \(O(\beta^{-1/2})\), collar factors are bounded below, action is \(O(N^4/\beta)\), and \(\|D_U-D_{1}\|\le C/\sqrt\beta\). The ball has actual \(\mu_g\) probability at least \(e^{-C N^4\log(2+\beta)}\) (its unnormalized lower bound suffices, since normalized collar and nonnegative Wilson action give gauge partition at most one). The AP flat identity has no zero mode, \(s_{\min}\ge c/N\), and the same count \(\mathcal N_1(t)\le C N^4t^4\) for all \(t\) (zero below its gap). Thus \(\sum_j-\log s_j(D_1)\le C N^4\) by integrating the counting function, and at most \(C N^4\beta^{-2}\) values lie below \(2C/\sqrt\beta\). On the remaining ordered singular values of \(D_U\) keep at least half the corresponding \(s_j(D_1)\); for those low slots use the exact filter floor \(\mu^{1/2}\) per complex singular value. This gives
\[
 \mathbb E_{\mu_g}P_{\mu,k}\ge
 \exp[-C N^4(\log(2+\beta)+1+\beta^{-2}\log(1/\mu))].
\]
At \(\beta=4\log N\) the exponent is \(O(N^4\log\log N)=o(N^4\log N)\). Dividing the event numerator by this same-law normalizer proves \(\nu_\mu(T_N)\le e^{-c_4N^4\log N}\). If a fixed-rank positive terminal with \(\tau=O(\mu)\) is used and its contacted filter is two-sided comparable to the uncontacted filter via the same-field physical mass ladder as in the 11:42 packet, this rarity transfers up to constant factors. No transfer to an arbitrary signed or absolute marked source weighting is asserted.

Thus the uniform flat-holonomy hard spectral bound, although valid through flat AP resonances, cannot by itself supply the polynomial-probability event required by the original unmarked pressure-response criterion. A useful next native target is control grounded in smaller physical coercive cores or actual low-mode spectral measures, not global all-link proximity at cutoff gap scale. This is not a negative result about the physical pressure ratio. No score credit.

Executable exact replay (149,740 integer checks for shifted-grid floor, count and lowest-order deletion bound; not a gauge integral):

```js
const values=[3,4,5,6,7,8,9,10,12,16], den=12;
const check=(x)=>{if(!x)throw Error('grid assertion '+tests);tests++};
const abs=x=>x<0?-x:x;
let tests=0;
for(const L of values)for(let phase=-36;phase<=36;phase++)for(const ap of [0,6]){
 const circle=L*den;
 const dist=Array.from({length:L},(_,j)=>{const x=((j*den+phase+ap)%circle+circle)%circle;return Math.min(x,circle-x);}).sort((a,b)=>a-b);
 check(dist[0]<=den/2);
 check(dist[1]>=den/2);
 for(let radius=0;radius<=circle;radius++){
  const count=dist.filter(x=>x<=radius).length;
  check(count<=1+Math.floor((2*radius)/den));
 }
}
for(let n=1;n<25;n++)for(let q=0;q<n;q++)for(let t=0;t<=n;t++){
 const rejected=Array(n).fill(0).map((_,i)=>i).filter(i=>(i*11)%n<q);
 const selected=Array(n).fill(0).map((_,i)=>i).filter(i=>i<rejected.length);
 check(selected.filter(i=>i<t).length>=rejected.filter(i=>i<t).length);
}
console.log(tests);
```
