# Oriented spectral mass and finite-volume positivity

**At every positive equal even side the original four-seam untwisted massless partition function is real and strictly positive.** [`untwisted_massless`](Leading.lean) proves this in Lean 4.32 for the actual adjoint half-overlap, one ordered Majorana Pfaffian, and the corrected compact gauge weight. This finite-volume proof uses the identity links as its untwisted witness. At those links [`free_dim`](Free.lean) proves zero kernel dimension on the full spinor space. No continuum index theorem enters.

This is a standalone [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655) supplier for `adjoint_overlap`, D11/A09. See [immutable inputs, reproduction and review](RUN.md), [pins](pins.json), [compiler log](replay.txt) and [symbolic checks](check.py). The maintainer retains [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).

## What the theorems consume

Import `Sector` and open `Actual1655.Spectral`. The model uses periodic SU(2) fine links $U$ on $N^4$ sites, $N=2n>0$, with four antiperiodic fermion seams. A common `Order N` labels the sites. Within a site the order is donor spin then real adjoint color, with $12$ slots. The real Pauli representation, its charge congruence and determinant-one change of all ordered slots come from the pinned `actual_support_transport` client. The fixed gauge-field hypotheses below require the original `PlaqBound matter U (1/60)`. Its `support_cap` theorem supplies that bound on the closed support of the corrected gauge law. The proof covers all components there.

Use $D=(1+\Gamma\,\mathrm{polarity}(H))/2$, $D_m=mI+(1-m)D$, $C=\mathrm{spinJ}^{-1}\Gamma$ and $p_U(m)=\operatorname{Pf}(CD_m)$, with the positive Berezin exponent and increasing coordinate orientation. [`vacuum`](Factor.lean) is the original `YM.CF.Fock.pf` on the actual flattened Pauli-basis matrix. [`vacuum_eval`](Factor.lean) and [`vacuum_coeff`](Factor.lean) identify its polynomial and its ordinary coefficients with the undivided empty-row client. The mass coefficient at $j$ is `mass (vacuumExpansion e U) (unitAt j)`. The raw saturation coefficient generally differs.

## Exact spectral law

Write $d_a=\dim_{\mathbb C}\ker(D-aI)$, $r=d_0/2$, and $s_a=|a|^2$. In Lean these are `kernelDim U a`, `zeroPairs U` and `q a`. The $q$ in [D11 anchors lines 25–52](../../overlap_d11_nonexact_center_flux_20261226/anchors.md) denotes $d_0$ instead. Let $S$ be the set of **distinct** eigenvalues with positive imaginary part. [`actual_product`](Vacuum.lean) constructs the resolution, checks the multiplicities and proves for every complex mass

$$
 p_U(m) = m^r \prod_{a\in S}
 \left(s_a+(1-s_a)m^2\right)^{d_a/2},
 \qquad [m^r]p_U=\prod_{a\in S}s_a^{d_a/2}>0 .
$$

Every $d_a$ is even. Each $a\in S$ satisfies $0<s_a<1$ and has $d_{\bar a}=d_a$. One quartet contributes one quadratic factor. A zero-mode pair contributes $m$, and a pair at one contributes $1$. This accounts for every component, including an empty product. [`actual_quartets` and `actual_degree`](Bounds.lean) give

$$
 12N^4=d_0+d_1+4\sum_{a\in S}d_a/2,\qquad
 \deg p_U=6N^4-d_1/2.
$$

[`physical_square`](Vacuum.lean) proves $p_U(m)^2=\det D_m$ in the unflattened model space. The proof uses `Fock.pf_square`, `Fock.volume` and the charge orientation $p_U(1)=+1$ at equal even side. The identity of polynomial squares in $\mathbb C[X]$ forces either a common sign or a global sign reversal. Mass one excludes the latter even if the polynomial has zeros. There is no branch selection by taking a numerical square root.

[`coeff_nonnegative`, `coeff_below`, `coeff_parity` and `coeff_leading`](Vacuum.lean) prove all ordinary coefficients real and nonnegative. Degrees below $r$ and of parity opposite to $r$ vanish. [`coeff_sum`, `mass_bounds` and `stripped_interval`](Bounds.lean) show that the coefficients sum to one and, for $0\le m\le1$,

$$
 m^{6N^4}\le p_U(m)\le m^r\le1.
$$

For each $k\le r$, `stripped` takes $p_U(m)/m^k$ at positive mass and $[m^k]p_U$ at zero. For $0\le m\le 1$ this stripped value lies in $[0,1]$. The unstripped Pfaffian is strictly positive for every real $m>0$, and $p_U(-m)=(-1)^r p_U(m)$. At $m=0$ it vanishes exactly when the kernel is nontrivial.

## Why these are the physical multiplicities

1. [LatticeModes.lean](LatticeModes.lean) derives $\Gamma$-Hermiticity and normality from the original safe Wilson frame and Ginsparg–Wilson identity. [Diagonal.lean](Diagonal.lean) constructs a simultaneous orthonormal eigenbasis for the commuting Hermitian parts and counts each kernel by rank-nullity. The result survives unflattening via `dim_eq`. [`massive_gram`](Sector.lean) proves $D_m^\dagger D_m=m^2 I+(1-m^2)D^\dagger D$ for real $m$.
2. [Kramers.lean](Kramers.lean) proves that $v\mapsto C\bar v$ is antiunitary, squares to minus identity, and sends any nonzero mode to an orthogonal independent partner. Its sign is the negative of the equivalent convention $\Gamma\,\mathrm{spinJ}\,\bar v$ in [spectral_mass.md](../../overlap_adjoint_20261205/spectral_mass.md). [`adjoint_mode` and `actual_partner`](Sector.lean) derive the adjoint eigen-equation and the partner's eigenvalue from the single original mode equation.
3. [Modes.lean](Modes.lean) proves even multiplicity by a determinant argument. In an eigenbasis, $D^T C=CD$ forces the transported skew form to pair only equal eigenvalues. Reflection of one eigenspace preserves this nondegenerate form. Its Pfaffian transforms by $(-1)^{d_a}$, forcing even $d_a$. The grading exchanges the conjugate eigenspaces, so their projectors have equal trace. [Pair.lean](Pair.lean) and [Power.lean](Power.lean) regroup the determinant and control the resulting coefficients.
4. [Chiral.lean](Chiral.lean) proves even dimensions $n_\pm$ of the two chiral kernels using the kernel of $D^\dagger D+(\Gamma\mp I)^\dagger(\Gamma\mp I)$. It proves $d_0=n_++n_-$, including both signs of chirality. [TraceIndex.lean](TraceIndex.lean) computes the finite trace $\operatorname{Tr}(\Gamma(1-D))=n_+-n_-$. Hence $r$ and $(n_+-n_-)/2$ have equal parity. Identifying this residue with a prescribed flux class remains an external mathematical step.

## Gauge integral and the witness test

The table $b(x,i,j)$ is symmetric under reversal of a plaquette. With periodic links and independent probability Haar on the positive bonds, use

$$
 Z_b(m)=\int p_U(m)\prod_{x,i<j} W_\beta((-1)^{b(x,i,j)}U_{x,ij})\,dU .
$$

This is the unnormalized original [gauge weight](../../overlap_adjoint_20261205/gauge_weight.md) with ordinary fundamental trace, radius $1/240$ bump and Wilson factor $e^{\beta\,\mathrm{ReTr}/2}$. Physical $\beta\ge0$ is included. No factor is dropped. At mass one $Z_b(1)$ is the pure gauge integral. [Partition.lean](Partition.lean) proves integrability, evaluation of the integrated polynomial, equality of each coefficient with its weighted integral and nonnegative real coefficients. Eigenvalue choices need not vary continuously with $U$. The original fixed-row polynomial gives continuity of the coefficients on the closed support.

Suppose $d_0(U)\ge2k$ everywhere on the closed support. [`leading_iff`](Leading.lean) proves

$$
 [m^k]Z_b>0\quad\Longleftrightarrow\quad
 \exists U\in\operatorname{supp}_{\rm closed}(d\mu_b),\quad d_0(U)=2k .
$$

All lower coefficients vanish. Even a witness on the boundary suffices because a positive coefficient stays positive on a relative neighborhood, and every open neighborhood of a support point has positive gauge mass. Empty support gives no such witness. For $k=0$ the lower bound is automatic.

**Untwisted case.** At the identity links, write $A=(1+\Gamma)/2$ and $P$ for the band projector. The original `periodic_K` uses all four `anticut` positions. It supplies $J$ with $(DP)J=A$ and $J(DP)=P$. From $DP=AP$ and $\Gamma D=A+P-I$, [`full_left_inverse`](Free.lean) derives $(JA+J^\dagger P-I)\Gamma D=I$ on the entire spinor space. The identity links have a strict gauge witness. This proves $Z_0(0)>0$, and [`untwisted_interval`](Leading.lean) proves real strict positivity for the full mass interval $[0,1]$.

**External backgrounds.** [`residue_sector` and `odd_reading`](Sector.lean) consume a separate hypothesis that the finite trace equals $2k+4t(U)$ on the support for $k\in\{0,1\}$ and integer $t(U)$. They derive $r=k+2j(U)$ for some nonnegative integer $j(U)$. In particular $k=1$ and an actual nullity-two witness imply $Z_b(0)=0$ and $[m]Z_b>0$. This reading never divides by the zero vacuum term.

Face symmetry alone gives neither cocycle closure nor the residue hypothesis. The six periods of a closed binary face field and four flat link holonomies remain distinct. No comparison between inequivalent flux sectors, no uniform lower bound in volume or cutoff, and no positivity claim for source-inserted polynomials is made. Moving equation rows, contact terms, low-mode estimates, gauge-field witness constructions for general labels, continuum limits, supersymmetry and scientific status remain separate.
