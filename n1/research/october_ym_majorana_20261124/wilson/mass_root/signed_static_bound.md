# All static SU(2) representations at weak coupling on the fixed signed thermal torus

Use the original periodic gauge links, one antiperiodic-time adjoint Wilson Majorana field, finite spatial and temporal periods $N_\mu\ge3$, and $|m|\le1/2592$. Let $Z_T=(2\kappa)^{6V}Z_m$ be the physical thermal trace. For any finite-dimensional unitary external representation $R$ of the spatial local gauge group put $Z_R=\operatorname{Tr}_{\rm invariant}(T_m\otimes I_R)^{N_t}$, where the transfer is the original one restricted to the invariant space. Write $d_R$ for the dimension and $d_{\rm triv}$ for the dimension of its invariant vectors. There exist constants $c_V>0$, $g_V>0$ depending only on the finite lattice such that, simultaneously for all $0<g<g_V$, all masses in this interval and **all** these representations,
$$
 0\le\frac{Z_R}{Z_T}
 \le d_R-(d_R-d_{\rm triv})\frac{c_V}{\log(1/g)} .                  \tag{1}
$$
For a product of $q\ge1$ adjoint insertions at arbitrary sites, including repeated positions, the stronger bound
$$
 0\le\frac{Z_{\rm static}}{3^q Z_T}
 \le1-\frac{c_V}{\log(1/g)}                                        \tag{2}
$$
holds with constants independent of $q$, the spatial positions, and $m$. These comparisons include negative smooth or nonsmooth mass choices $m=m(g)$ in the transfer interval. No external representation is introduced in the physical normalization.

## Signed normalization and one common test

The [character projection](../../../stage35_followup_20261124/sources/static_charge_partition_bound.md) gives $Z_R/(d_R Z_T)=\langle\chi_R(H)/d_R\rangle_m$, where $H$ consists of the temporal winding holonomies at all spatial sites. These characters are real. The trace is nonnegative by positivity of the actual transfer in the external invariant sector.

Choose one regular flat field with fundamental temporal angle $\pi/3$, taking the other three winding holonomies to be identity. In the neutral color the antiperiodic thermal momentum excludes zero, and the two charged lines have additional temporal phase $\pm2\pi/3$, which still excludes zero. A Wilson-symbol zero would require all sines zero and $m=-\sum_\mu(1-\cos k_\mu)$; a component at $\pi$ costs two, outside the interval. Thus every flat Pfaffian on a sufficiently small compact angular patch of this regular field has a uniform positive lower bound for the given masses. Every temporal loop, at every spatial position, has fundamental angle with $|\sin\theta|>3/4$ on that patch.

For a concrete bounded gauge-invariant test take a continuous piecewise linear function $0\le f\le1$ of $1-(\operatorname{tr}_{\bf2}H/2)^2$, zero at and below $9/16$ and one on a neighborhood of $3/4$. Take the minimum of these functions over all spatial sites and call the result $w(H)$. It is Lipschitz on the compact lattice link space, invariant under the center-sheet flips, and vanishes at all central flat configurations. On its positive set, all temporal holonomies satisfy the desired sine bound. The [absolute angular coefficient](absolute_center_response.md) gives $\langle w\rangle_m\ge b_V/\log(1/g)$ for all sufficiently small $g$, with $b_V>0$ independent of $m$. Indeed the angular numerator has a positive lower bound on the indicated patch, is nonnegative everywhere since the thermal flat Pfaffians are nonnegative, and the denominator is positive and uniformly bounded above there by the fixed-volume center theorem. Uniformity over the mass interval follows by applying the unnormalized integration to the finitely many coefficients of the mass polynomial $wP_m$ and using the uniform vacuum bound. The test vanishes on a neighborhood of each central field.

Let $d\nu_m=e^{-S_W/g^2}P_m\,dU/Z_m$ be the actual signed normalized measure and $\nu_m^+,\nu_m^-$ its positive and negative parts. Its established [thermal negative-weight estimate](thermal_negative_weight.md) gives uniformly
$$
 \nu_m^-(1)=\tfrac12(Z_{\rm abs}/Z_m-1)
 \le C_V g^7\min(g,|m|)/\log(1/g).
$$
In particular $\nu_m^+(w)\ge\nu_m(w)\ge b_V/\log(1/g)$. This lower bound and the negative-weight estimate concern the same original signed ensemble.

## Simultaneous character bound

For an irreducible spin $j>0$ of $SU(2)$ the normalized character at fundamental angle $\theta$ equals $\sin((2j+1)\theta)/[(2j+1)\sin\theta]$. Its absolute value is at most one everywhere, and at most $2/3$ when $|\sin\theta|>3/4$, independently of $j$. A nontrivial irreducible representation of the product of all spatial vertex groups is a tensor product with at least one such factor. Its normalized character $h$ therefore satisfies $|h|\le1$ everywhere and $|h|\le2/3$ throughout the positive set of $w$. For the normalized character product of any positive number of adjoints this bound holds directly, even with coincident positions. Thus on the entire compact domain $1-h\ge w/3$ and $1-h\le2$. It follows that
$$
 1-\langle h\rangle_m
 \ge \tfrac13\nu_m^+(w)-2\nu_m^-(1)
 \ge\frac{b_V/3-2C_V g^7\min(g,|m|)}{\log(1/g)} .
$$
Choose $g_V$ uniformly so the numerator exceeds $b_V/6$ and let $c_V=b_V/6$. Direct application gives (2). Summing the irreducible estimates with their actual multiplicities gives (1), while every trivial component contributes exactly one to $Z_R/Z_T$. Neither the cutoff at which this holds nor the dimensionless deficit constant has been bounded uniformly under four-dimensional refinement.

For each *fixed* $q$, the exact leading deficit in (2) is independent of the positions: the flat angular numerator is the original thermal $P_m(\theta)$ times $1-[(1+2\cos(2\theta_0))/3]^q$, with precisely the weight and denominator in (1) of the absolute angular theorem. This formula follows because all temporal windings are conjugate on a flat connection. Arbitrary positions need not agree away from flatness.

As a consequence, the rectangular Schatten Hölder estimate for [mixed charged thermal words](../../../stage35_followup_20261124/sources/static_charge_partition_bound.md) now holds with the actual physical denominator throughout this fixed-volume, weak-coupling signed window. If the transfer over $n_l$ time steps carries a representation of dimension $d_l$, the source factor is at most its product of intertwiner norms times $\prod_l d_l^{n_l/N_t}$; the time lengths sum to $N_t$. The proof uses (1) on each positive trace. Controlling the spatial norms for the complete hierarchical sources and the physical growing-volume coupling requires further input.
