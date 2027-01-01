# Conditional Haar fluctuations at a global Wilson maximum

[Construction](CONSTRUCTION.md) · [Intrinsic Haar exponent](VOLUME.md) · [Uniform classical comparison](COLD.md) · [Tree disintegration](TREEHAAR.md) · [Global gap](GLOBALGAP.md) · [Integrated rate](GAUGERATE.md) · [Verification](VERIFY.md)

## Volume dependence

Fix an article cutoff $c$. Write $m=45N^4$ for the number of free
group elements in the anchored two-link fiber. For boundary $V$ let
$W(F)=w_{\beta,c}(\mathrm{fill}(V,F))$, $P=\max W$ and
$D=\int W\,dF$ with normalized product Haar measure. Distances below
are squared operator chords summed over links. In particular
$M(V)=\sum_e\|V_e-1\|_{\rm op}^2$.

[`Gibbs.concentration`](ChargeLimit/GibbsConcentration.lean) chooses
$\varepsilon,t,K>0$ and a lower threshold on $\beta$ independently of
$N$. Whenever $M(V)<\varepsilon$, $D>0$ and there is a maximizer $G$
such that, for the exact conditional distribution $W\,dF/D$ and
$Q=\sum_e\|F_e-G_e\|_{\rm op}^2$,

$$
 \frac{\mathbb E Q}{m}\le\frac{2K}{t\beta},\qquad
 \Pr\!\left[\frac Qm\ge\frac{2K+s}{t\beta}\right]\le e^{-sm}.
$$

The Lean tail uses the equivalent threshold for $Q$, for every real
$s$. [`exact_distance`](ChargeLimit/GibbsProduct.lean) identifies $Q$
with the distance of the **full rooted fine fields**, since all stored
edges agree. The result controls the spatial average. It gives no
volume-independent bound on the worst link.

Let $p(r)$ be the normalized Haar mass of the open chord ball at the
identity and $\beta r^2=1$, $r>0$. The proof gives, with common constants,

$$
 \left|\log D-\log P-m\log p(r)\right|\le Km,\qquad
 \mathbb E e^{t\beta Q}\le e^{2Km}.
$$

Subtract the same estimate at $V=1$ and multiply by $4/\beta$.
The single-link mass cancels exactly. Consequently
[`per_link`](ChargeLimit/GibbsRate.lean) bounds the absolute difference
of the integrated gauge cost and the extremal profile, divided by $m$,
by $8K/\beta$. No logarithm of the period or of $\beta$ enters this bound.

## Proof and hypotheses

1. [Single-link estimates](ChargeLimit/GibbsOne.lean) and a
   [dyadic recursion](ChargeLimit/GibbsUpper.lean) bound a Haar Gaussian
   integral with exponent $-\kappa\beta\|g-1\|^2$ by $C_\kappa p(r)$.
   One step splits at $Rr$, estimates the inner mass by relative packing,
   and discounts the outer part before halving the inverse length scale.
   The discount absorbs the doubling constant.
2. [`pinned`](ChargeLimit/GibbsFrame.lean) uses the global energy gap
   for an upper envelope on **all** free fields. A local Hessian upper
   bound at the stationary center and a uniform chart estimate supply
   the opposite inequality on a product cap. The latter uses a bound
   on each input chord, so its radius stays fixed as $m$ grows.
3. The [denominator](ChargeLimit/GibbsDenominator.lean) is bounded
   below by integrating over the entire translated product cap.
   For the [tilted integral](ChargeLimit/GibbsTilt.lean) half the
   suppression absorbs the exponential tilt. The remaining Gaussian
   factors exactly. [Logarithms and moments](ChargeLimit/GibbsCompare.lean)
   follow from positive lower bounds.
4. An [affine lower support for the exponential](ChargeLimit/GibbsMean.lean)
   gives the first moment. Integrating the
   [indicator inequality](ChargeLimit/GibbsTail.lean) gives the tail.

Smallness is imposed on the **total** squared coarse chord. A bound on
each coarse link independent of the volume would permit a much larger
domain. The distribution here is conditional gauge Haar with the Wilson
weight. A coarse fermionic factor constant along the fiber cancels when
nonzero. The estimates do not give a positive joint signed measure,
an infinite-volume state, or continuum running.
