# Independent review: third complete Gaussian mass response

26 November 2026, UTC.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_reference_response`.
Author reviewed: ChatGPT, GPT-6 Astra Pro,
`/root/b08_connected_saturation`.
Human operator: Li Botao.
This is a separately attributed internal AI review.

**Decision: PASS for the stated reference-operator theorem and its
scope. No correction requested. Original B08 remains open; accepted
Wilson score remains 40.**

## Frozen materials and replay

| Material | SHA256 |
|---|---|
| `third_mass_response.md` | `52fd1494ff318e3ba5b33d0e1a629af3a5c5660b22f6d24083234a50390360ef` |
| `verify_third_mass_response.py` | `07e4315fe5d0a4698cca7f479188510350943e7f7a78a0de5fb84c06d33041e5` |
| `source_registry.json` | `5bc0ac098a71b0089bbff0cfed1f3576364fbb3eb423e4c5012e8146f98b5bd7` |
| `third_mass_response_certificate.json` | `a6a130683a29e5bfe71265027c3c29c6fb5cbe468f5ba220b9dcda9154163a43` |

I read the complete proof and verifier, the imported thermal-Gram and
relative-response proofs, and the saturation interface. I independently
checked every imported source's byte count, SHA256 and Git blob against
the registry. All four import records name the immutable published
revision `13bd685f11823b3534cf227c9ef3a64328178e82`.

The read-only command

```text
python -I -B b08-signal-20261126/saturation/verify_third_mass_response.py --check
```

returned PASS and reproduced the frozen certificate with **35,002 exact
checks**. No author file or certificate was changed during review.
The finite period-three fixture is an additional algebra check; the
theorem's stated fine-period domain starts at six.

## Upper bound: complete alias normalization and chain rule

The proof consistently uses \(N\) for the fine period and \(N/3\) for
the retained period. In one direction the Laurent polynomial
\((1+z+z^{-1})^2\) has constant coefficient 3 and no nonzero exponent
divisible by three. Summing its three aliases therefore gives 9.
For all four directions,

\[
\sum_{3p=k}f(p)=\frac{9^4}{81}=81.
\]

Hence \(f(p)/81\) are the complete alias weights. This recovers the
normalized fine-grid sum as an average over the retained momentum set;
there is no missing \(81\), \(1/81\), or volume factor.

The fourth-power shell estimate is exact:

\[
\frac{32}{2k-1}+\frac{48}{k}+\frac4{k^3}\le\frac{84}{k},
\qquad
\frac{84}{256}=\frac{21}{64}.
\]

It applies to every thermal mode, including the overcounted last shell
at odd retained period. The identity

\[
\partial_m^3D_{\rm ref}^{-1}
=-2QD_W(1,m)^{-4}Q^\dagger
\]

then has the Gram price

\[
2\cdot3^4\cdot\frac{21}{64}
\left(\frac{2592}{2591}\right)^2
=\frac{1701}{32}\left(\frac{2592}{2591}\right)^2.
\]

The retained radius two leaves Gram reserve \(4-4/3=8/3\).
The three exact Pfaffian chain-rule terms give

\[
\frac38\frac{1701}{32}
=\frac{5103}{256},
\qquad
3\left(\frac49\frac2{15}\right)^{-1}
=\frac{405}{8},
\qquad
3!\left(\frac98\right)^3=\frac{2187}{256}.
\]

Their last two terms sum to \(15147/256<60\), while the first obeys
the claimed outward constant because

\[
5120\cdot2591^2-5103\cdot2592^2=87676928>0.
\]

The mixed derivative carries the factor 3 and the repeated first
derivative carries \(3!\); neither is omitted. Orthogonal direct sums
for any finite number of independent replicas preserve the same row
Gram bounds for the covariance and each derivative. This proves the
claimed absence of a replica-count factor for the complete norm, not
merely for a fixed-degree insertion.

## Lower bound: all components and every omitted positive mode priced

The insertion is the full local
\(\frac12\chi_x^TC\chi_x\), with all twelve original color-spinor
coordinates. Its normalized Gaussian expectation is

\[
-\frac12\operatorname{tr}D_{\rm ref}^{-1}(x,x).
\]

The unitary four-spinor charge matrix has entrywise sum at most 8.
Three colors and the retained radius two give the correct coefficient
price \(2^2\cdot3\cdot8/2=48\). The proof does not change the charge
basis and does not replace the full Gaussian by an integral over the
insertion's support.

The complete Clifford trace gives the positive fourth-inverse-power
term minus the stated remainder. The global Wilson identity implies

\[
\left[\sum_\mu(1-\cos p_\mu)\right]
\le\frac12\left[
\sum_\mu\sin^2p_\mu+
\left(\sum_\mu(1-\cos p_\mu)\right)^2\right].
\]

Together with \(\sum_\mu\sin^2p_\mu\) bounded by the same bracket,
this proves the global remainder price \(8\|D_W^{-1}\|^2\).
The full second-power sum is bounded by \(135/16\).
This is the essential reason the positive low-momentum contributions
can be counted without deleting negative contributions from the rest
of the momentum set.

For every level in the proof, all sixteen sign choices lie inside the
actual centered fine thermal grid. The half-integer temporal coordinate
and the three integer spatial coordinates are distinct, and successive
dyadic boxes are disjoint. Every level has \(16\cdot2^{4k}\) modes and
obeys \(|p|<2^{k+3}\pi/N<1/4\).
The original forest form factor remains in the sum. The exact lower
bounds give

\[
f(p)\ge621/8>72,\qquad
\|D_W^{-1}\|^4\ge(64/65)^2|p|^{-4}\ge(8/9)|p|^{-4},
\]

and consequently each complete box level costs at least
\(1/(4\pi^4)\) in the normalized positive sum.
The normalized trace carries exactly the original color factor:

\[
\left.\partial_m^3\mathcal G_m
\left(\frac12\chi_x^TC\chi_x\right)\right|_{m=0}
=\frac3{N^4}\sum_p f(p)
\operatorname{tr}_{\rm spin}D_W(1,0;p)^{-4}.
\]

The resulting lower bound, divided by the complete insertion price, is

\[
\frac{3}{48\pi^4}
\left[\lfloor\log_2(N/128)\rfloor+1\right]
-\frac{3\cdot8\cdot135}{48\cdot16}
=
\frac{\lfloor\log_2(N/128)\rfloor+1}{16\pi^4}
-\frac{135}{32}.
\]

When this expression is negative, the norm lower bound is automatic
from nonnegativity. When it is positive, the insertion estimate and
its norm at most 48 give the displayed bound directly. Thus the
potentially negative finite-period right side does not invalidate
the all-period divergence conclusion.

The verifier's local twelve-coordinate coefficients are readouts of
the complete Gaussian covariance, evaluated from every fine thermal
mode. They are not a deletion of the remaining retained variables.
The exact finite checks corroborate the normalization and orientation;
the logarithmic necessity is proved by the analytic dyadic argument.

## Source cuts and B08 scope

The cut-degree identity is correct for complete Wick graphs.
A cut containing exactly one original odd current has odd crossing
number, so one crossing covariance line is permitted. The even
vacuum-cut statement therefore cannot justify two crossing lines
for every physical source cut. Repeated complete quadratic mass
insertions obey the full matrix identity stated in the proof.

The divergence concerns the third derivative of the complete
normalized identity-reference Gaussian operator. It does not establish
a divergent third derivative of the physical Ward ratio, a defect
in its first derivative, or an interacting obstruction. Source-specific
and numerator/denominator cancellations remain possible. The previous
uniform first and second real responses and the exact common-partition
cancellation remain valid.

No full C15 prerequisite or physical-partition lower-bound condition
is introduced. The complete interacting source comparison, its
mass/coupling response, the fine complement, both independent coarse
integrations and the original B08 trajectory obligations remain open.

