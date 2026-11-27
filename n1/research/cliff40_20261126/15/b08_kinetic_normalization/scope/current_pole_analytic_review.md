# Independent review of the complete current mass-pole bound

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_strategy`.
Input: `2ff35ee69e7c133c65a9efdfd465145e667ff2aa`, PR166,
Issue149, task `cliff40-15`.

**Decision: accept the stated fixed-configuration bound for every
coefficient in the pure original clover-current source family. It is not
a gauge-uniform or gauge-integrated bound.**

This is a separate internal AI analytic review. The reviewer authored
neither this corollary nor the underlying classification or physical
fixture. The corollary attributes its proposal to `/root` and its proof
to `/root/physical_ward_research`. It supplies no new finite-check count,
external human refereeing or formal verification.

The reviewed file is
`../physical_ward/complete_current_mass_pole_bound.md`, with SHA-256
`4dd56c830f7009d33e7a3fa588a608336c695a9403edf00e112ce5d7aef8eb75`.
Its complete kernel input is the corrected companion proof with SHA-256
`1f0af59469e5290eefd9f41ce897e881e8edf5fc0f5f297bfef48b3b4d466dc9`,
separately reviewed by `/root/normalization_research`.

## Exact pole calculation

The original source rows are independent of the bare mass, so every
unnormalized coefficient is a finite polynomial in that mass. The source
vacuum is the full oriented Pfaffian of the same original matrix. At a
fixed gauge configuration, the ratio is therefore a rational function;
its local extension at zero is a meromorphic statement about those exact
polynomials.

If the full bare-zero kernel has dimension zero, its vacuum is nonzero
there and every ratio is analytic. If the dimension is four, the common
kernel of the matrix and its adjoint makes zero semisimple. The
determinant has zero order four, and the vacuum Pfaffian has zero order
two. Consequently multiplying any coefficient ratio by \(m^2\) cancels
its possible vacuum zero.

For two source tags, their two complete rows have a common null space of
dimension at least two inside the four-dimensional physical kernel.
Those vectors remain kernel vectors of the entire augmented skew matrix.
Its Pfaffian is zero, so the full two-tag polynomial is divisible by
\(m\). Its ratio therefore has at most a first-order pole. This uses
the complete augmented matrix and does not require a background inverse
at zero.

If the kernel has dimension eight, the two independent parallel colors
force every fundamental plaquette to be central. Each clover is zero
everywhere. All rows in the stipulated pure clover-current family are
therefore zero at that configuration for every mass. Every nonempty
source coefficient vanishes identically; the vacuum ratio extends as one.
Additional raw source rows do not have this property and are expressly
outside this corollary.

These three cases establish the exact bound

\[
m^{\min(k,2)}\frac{P_{m,I}(U)}{w_m(U)}
\quad\hbox{analytic at }m=0,
\qquad |I|=2k\ge2.
\]

Odd source degrees vanish by the unchanged even quadratic action and
even total physical Grassmann dimension. The empty ratio is one.
The finite sum at any fixed finite source family and fixed radii inherits
the pole-growth bound coefficientwise; no analyticity of an absolute
norm is inferred.

## Sharpness and required limitations

The companion's full physical four-tag fixture has nonzero residue
\(4096/(625N^8)\), so the second-order bound cannot be reduced for all
original coefficients. Its entire four-spinor covariance residue is
invertible and skew, and hence has at least one nonzero two-tag entry.
Thus a first-order pole also occurs in the two-source sector. The
statement does not claim a pole in every two-tag coefficient.

Fixed mass-independent source normalizations or linear smearings preserve
these pole orders. In particular the four-current physical normalization
multiplies the displayed residue by exactly \(a^{-14}g^{-4}\), without
changing the pole order.

The analytic radii and coefficient bounds can depend on the full gauge
configuration and on the cutoff. No common integrable majorant is supplied.
The result therefore does not justify exchanging the mass limit with a
gauge integral, controlling the signed original partition ratio, or
placing actual tuned negative masses in a verified physical source domain.
The original B08 and C14 acceptance requirements remain open.
