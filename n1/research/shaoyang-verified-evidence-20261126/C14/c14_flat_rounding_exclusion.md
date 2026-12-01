# C14: explicit flat-rounding exclusion in the original weighted failed-site count

**Domain.** The original finite compact thermal Wilson–Majorana model at $N=42$, $0<\delta\le1/2592$, mass $-\delta$, same signed partition function. This uses the verified [tree word estimate](ward_global_tree_haar_upper.md), [pointwise sign on adjoint-flat fields](c14_adjoint_flat_pfaffian_sign.md), [actual signed vacuum lower bound](ward_central_log_lower.md) and the [original failed-site count](c14_failed_cell_heat_count.md). No spatial mixing or hypothetical tilted probability exponent is used. The estimate covers a fixed-period, sufficiently weak coupling regime; it is not a continuum statement.

## Explicit geometric exclusion of negative Pfaffians

In the normalized product-Haar tree gauge, let $H_i=(a_i,v_i)$ be the four based fundamental holonomies and write $\varepsilon=(L_W S_W)^{1/4}$, with the exact $L_W$ of the tree bound. Suppose $\varepsilon\le\delta/96<1$. Each ordinary link is within quaternion chord $\varepsilon^2$ of its reference (identity, or its designated seam holonomy). Each holonomy commutator has chord at most $\varepsilon^2$. Since its chord is $2|v_i\times v_j|$, the holonomies admit simultaneous commuting rounding:

1. If all $|v_i|\le\varepsilon$, round all four to their nearer fundamental center signs. The error on each is at most $\sqrt2\varepsilon$.
2. Otherwise take $n$ along the largest imaginary vector. Then $|v_{j,\perp}|\le\varepsilon^2/(2|v_i|)<\varepsilon/2$ for every $j$. Drop the perpendicular part and renormalize the projection onto the plane spanned by the scalar and $n$. The norm of that projection is $\sqrt{1-|v_{j,\perp}|^2}>0$, and the chord distance to its normalization is $\sqrt{2(1-\sqrt{1-|v_{j,\perp}|^2})}\le\sqrt2|v_{j,\perp}|$.

The rounded comparison field is identity except on the four positive seam sets, where it assigns the commuting rounded holonomies. It is exactly flat, since every plaquette has inverse-paired factors which commute; the tree remains identity. Each link differs by at most $\varepsilon^2+2\varepsilon\le3\varepsilon$ in fundamental chord. On the real adjoint representation the operator distance is at most twice this fundamental chord: telescope $UAU^\dagger-VAV^\dagger$ and use the invariant Hilbert–Schmidt norm. The common thermal signs are unchanged. The original Wilson eight-hop norm bound gives a difference at most $48\varepsilon\le\delta/2$ on the full spin-color operator. At $m=-\delta$ the flat reference singular gap is at least $\delta$. The real oriented Majorana Pfaffian is positive there, and its skew-matrix interpolation to the actual operator remains invertible; its reality convention is fixed and its sign cannot change. At $S_W=0$ the field is flat directly.

Therefore the actual negative event satisfies
$$
 E_-\subset\{S_W>s_\delta\},\qquad
 s_\delta=\frac{(\delta/96)^4}{L_W}.
$$
This threshold is gauge invariant even though the construction uses a tree. It uses the *negative sign*, not failure of all-cells anchored geometry. It does not assume noncentral regular flat fields are absent.

## A normalized original-law bound in this regime

Retain the weights of the [joint tail supplier](c14_joint_weighted_tail_supplier.md): $w=e^{-S_W/g^2}$, the original positive reflected Pfaffian $P_+$, the high paired product $R_>\in[0,1]$, and the original **signed** denominator $Z_-=Z(-\delta)$. For any chosen cells with failed sites $B$, $|B|/V\le1$, compactness gives $P_+\le9^{6V}$ pointwise. The exact known vacuum lower estimate at this period is $Z_-\ge(c_{\rm lo}/2) g^{9V-3}\log(1/g)$ on its named interval. It follows in precisely the same normalized units that
$$
 \frac{\int wP_+R_>\,\mathbf1_{E_-}|B|/V\,dU}{Z_-}
 \le \frac{2\,9^{6V}}{c_{\rm lo}\,g^{9V-3}\log(1/g)}
       \exp(-s_\delta/g^2).
$$
The same bound holds for the weighted cumulative $W_N(u)$, independently of $u$. More directly, $|P_-|\le9^{6V}$ yields the identical bound for $Z_{\rm abs}/Z_--1$ with an additional factor two. These are actual-gauge bounds: no auxiliary Haar probability is substituted for the signed integral. Dropping $R_>$ here is only the explicitly paid upper estimate $R_>\le1$, not an approximation. At fixed $\delta>0$ and fixed period the right side tends to zero as $g\downarrow0$. This does not help the usual hypothetical scaling $\delta\asymp g^2$, where $s_\delta/g^2=O(g^6/L_W)$ and the polynomial denominator bound overwhelms the exponential. No estimate of spectral or spatial dependence in that regime follows; a better geometric sign exclusion or a truly high-product-weighted control would be needed. At $\delta=0$ nonnegative orientation is a separate already proved fact.

## Exact compact rounding replay

The rational toy is a pair of actual fundamental SU(2) seam holonomies, not an ensemble. It validates a small noncommuting perturbation and commuting rounding, the commutator factor, and the exact margin constants. Run: python3 -I -B c14_flat_rounding_exclusion_fixture.py.
