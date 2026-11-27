# Separate analytic review: integrated linear theta Ward cancellation

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_research`.
Author reviewed: `/root/linear_ward`; the investigation was proposed by
`/root`. The reviewer did not author the proof or its verifier. This is
an internal AI analytic review, not external human refereeing or formal
verification.

**Decision: accept the stated finite-regulator cancellation and bounded
limiting corollary, with the source and integration restrictions below.
No historical theta-zero milestone is completed.**

## 1. Frozen objects and replay

The reviewed proof is
`linear_ward/gauge_covariant_linear_theta_ward.md`, SHA-256
`013186e1602476ae3d9c67857b16e31028f18e055f6330c83817657c17f67605`.
The reviewed verifier has SHA-256
`e963c3c8749d6ea81b0ac3f4dc2e02a84b317bfcef5db82ffcca1272aef2b3c2`.
The author certificate has SHA-256
`e1949e900f48563ef70a9084b37335d830334f03607d0eeb91f664906b09ba35`.

I ran the verifier with `python3 -I -B`, without its certificate-writing
option. It exited zero and reproduced the entire author certificate:
37 declared grouped exact checks. All author files were byte-identical
before and after this read-only execution. The complete auxiliary source
fixture has twelve Grassmann generators and all 4096 source subsets;
these internal counts are not added to the declared 37.

The replay and frozen file hashes are in `linear_ward_replay.json`.
All eight imported dependency files were independently matched to their
declared SHA-256, byte lengths, and Git blobs in the complete verified
tree of input commit `3c2b94788222790c91d29f72d5ddf5cd53e147ea`.
This comparison uses the preserved complete remote-tree receipt; it is
not represented as a new fetch of each source.

## 2. Gauge covariance applies to the interface measure

The full Wilson action, the oriented Berezin measure and every thermal
sign are invariant under the periodic original local gauge group. The
Majorana Jacobian is one on all four spinors because each adjoint color
rotation has determinant one. The diagnostic charge is invariant under
conjugation of its complete diagnostic matrices, including the declared
values at kernels.

The original endpoint tangent transforms at the starting link endpoint.
The second endpoint has exactly the same transformation after its actual
adjoint link transport; no endpoint or spinor is omitted. The derivative
of the invariant scalar phase is a covariant distribution. Pairing this
derivative with the tangent is therefore gauge invariant. Defining the
derivative through integration by parts proves this without treating the
integer charge as an ordinary differentiable function.

The imported finite-variation theorem supplies a finite measure. Hence
the invariant change of variables extends from smooth tests to bounded
measurable spectators with an explicitly invariant representative on the
interfaces. This representative condition is necessary: an equivalence
class modulo volume-Haar null sets does not determine an interface test.

## 3. Every linear raw-block coefficient is exactly zero

The actual hierarchical row transforms in the adjoint at its anchor,
with the identity on all four spinor outputs. Internal gauge factors
telescope along each actual path, including the original thermal sign.
This does not require replacing the hierarchy by a different forest.

After full gauge integration with a pointwise invariant scalar spectator,
the degree-one coefficient must be fixed by every adjoint transformation
at its anchor. The exact full adjoint identity

\[
I_3+\operatorname{Ad}(i\sigma_1)
+\operatorname{Ad}(i\sigma_2)+\operatorname{Ad}(i\sigma_3)=0
\]

then makes four times that coefficient zero. This is a finite sum of
four exact change-of-variable identities. All twelve original output
coordinates remain. Their coefficients have been evaluated, not removed.
The unnormalized identity requires no nonzero partition; normalization
only requires the original partition at the stated parameters to be
nonzero.

## 4. Physical normalization and the complete source sum

The Ward insertion contains one Majorana factor, so every even external
source degree is zero by the unchanged Berezin parity. The new selection
rule removes the only remaining degree whose previous estimate had no
positive spacing power. For each retained odd degree \(|I|=2k-1\ge3\),

\[
a^{|I|/2}\,a^{-1/2}=a^{k-1},\qquad k\ge2.
\]

I checked the new bound against equation (17) of the published complete
summed-interface proof. Its normalized numerical factor is exactly

\[
\frac{232243200}{427}\cdot\frac1{16}\cdot4\cdot\frac43
=\frac{77414400}{427}.
\]

The original four directions, three colors, both endpoints, source-row
completion, spinor norm and physical partition remain in this factor.
The moment requirement \(L^3(3L-4)>6q+2\) controls the full completed
source family. The estimate is summed over every original subset at
fixed external radii; no radius is decreased with the cutoff.

On the explicitly stated mass tube and angle disk, substitution of
\(a=\ell/N\) and \(g_N^2=K_0/\log N\) leaves a finite sum of terms
\(N^{-(k-1)}(\log N)^s\). The supplied maximization argument bounds each
by an explicit constant times \(N^{-(k-1)/2}\). Since \(k\ge2\), every
term tends to zero. This is the complete norm of the fully integrated
raw-tag polynomial with the stated invariant spectators and a fixed
physical supersymmetry parameter.

## 5. Limits that remain essential

The proof does not imply any of the following:

- cancellation of the absolute gauge-integrated coefficient measure;
- cancellation at a fixed retained coarse gauge background;
- cancellation for an arbitrary bounded noninvariant gauge spectator;
- cancellation for a gauge-singlet row obtained by contracting a clover
  with the adjoint gluino row;
- a limit at fixed nonzero theta, or inclusion of an actual tuned mass
  in the narrow source domain.

The exact rotation examples distinguish zero vector average from positive
average norm and from the nonzero rank-two invariant pairing. The latter
is precisely why the original gauge-singlet clover-gluino current cannot
inherit the linear selection rule merely from gauge invariance. The finite
Berezin fixture checks the corresponding algebraic boundaries; it is not
an original Wilson theta-charge computation.

Original B08.5 requires the complete source/locality statement on the
actual critical trajectory and the soft-mass identification in the full
renormalized output. Neither follows here. Moreover, this interface term
already vanishes at theta zero, so the accepted historical theta-zero
score remains \(1008/25=40.32\). The general-theta theorem is new scoped
evidence and is not an additional completed historical gate.
