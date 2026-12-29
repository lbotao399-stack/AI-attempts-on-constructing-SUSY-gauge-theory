# One link derivative of the literal Ward rule

Use [the ordered convention](order.md) and [the full response](assembly.md).
Write $\mathcal R_l(x,c)$ for the derivative of the normalized reading
$F_l(x,c)$ along the chosen orbit. The scalar, prefix, direction, follower
and external data can all move. The same list and the same original Haar
measure are used in each term.

## Differentiate before restricting

In [WardLiteralPath](WardLiteralPath.lean), `Travels` means existence of a
carried derivative. A fixed word of generators, a prefix acting on a
carried word, its literal Dirac multiplier, and its deletion follower
satisfy this predicate for `TestPath` rows. For the Dirac multiplier this
requires differentiating $gD$ as $\dot gD+g\dot D$.
[WardTestRight](WardTestRight.lean) proves this on the open Wilson ball.

The variation of the signed contact at $i=l_p$ is
$$
 \dot h_p=(-1)^p\big[
 k(\dot gD+g\dot D,f_i)+k(gD,\dot f_i)
 +k(\dot g,v_i)+k(g,\dot v_i)\big] .
$$
The term $k(g\dot D,f_i)$ comes from differentiating the operator on
the equation row. Compare [WardPhase](WardPhase.lean). The full contact
coefficient is $c h_p$, so its derivative has both $\dot c h_p$ and
$c\dot h_p$. All other changes in the shortened reading use the same
spin and pair formula as the original list.

By uniqueness of derivatives applied to the literal identity,
[WardMixed](WardMixed.lean) gives
$$
 \mathcal R_l((L_gQ)x,c)=
 \sum_p\mathcal R_{l\setminus p}(Qx,c h_p)
 +(-1)^d\mathcal R_l(Q\partial_{g(1-D)(-C)}x,c).
$$
The sum over positions is finite, and every rate is integrable. The same
formula holds for their integrals over any common event $E$. Here $E$
is imposed **after differentiation**. No derivative of its indicator has
been discarded. Each term has whole-space integral zero by the gauge
equation, including the derivatives of moving tests. That last conclusion
does not in general follow for arbitrary cuts.

## An event on which each rate has zero integral

Let $\nu(U)$ denote `indexValue r U`, the signed difference of the
chiral mode dimensions. Put
$$
 E_j=\{U:w(U)\ne0,\ \nu(U)=j\},\qquad j\in\mathbb Z .
$$
The earlier [overlap index](../mass_gap_u02_finite_measure_20261228/OverlapIndex.lean)
and [sector construction](../mass_gap_u02_finite_measure_20261228/IndexSector.lean)
supply a continuous complex trace $T(U)$ of an axial extension with
$T(U)=\nu(U)$ wherever $w(U)\ne0$. The open gauge support here means
the set of strictly positive density. The index bound modulo four is
unneeded.

For a normalized reading $F$ both $F$ and $\dot F$ vanish where $w=0$.
Fix any $U$ and consider two cases.

1. If $T(U)=j$, continuity gives a neighborhood with $|T(V)-j|<1$.
   For every live $V$ there, the integer trace must be $j$. For every
   remaining $V$ the value and rate vanish. On this entire neighborhood
   $\mathbf 1_{E_j}F=F$ and $\mathbf 1_{E_j}\dot F=\dot F$.
2. If $T(U)\ne j$, the trace level is closed. In a neighborhood of $U$
   both restricted functions are identically zero.

This proves regularity of the restricted function and identifies its
velocity everywhere with the restricted rate. The Haar identity applied
to that function yields
$$
 \int_{E_j}\mathcal R_l(x,c)\,dU=0.
$$
See [WardIndexCut](WardIndexCut.lean), [WardClass](WardClass.lean) and
[WardClassRead](WardClassRead.lean). The argument does not require
differentiating the integer-valued index on all configurations.
The total nullity may jump at constant signed index. The proof supplies
no corresponding vanishing for individual fixed-nullity cuts.

[WardIndexMixed](WardIndexMixed.lean) instantiates this argument for a
single physical colour rotation and for each rate in the mixed identity.
The normalization stays global. These restricted integrals are defined even
when a separately normalized sector expectation would be undefined.
