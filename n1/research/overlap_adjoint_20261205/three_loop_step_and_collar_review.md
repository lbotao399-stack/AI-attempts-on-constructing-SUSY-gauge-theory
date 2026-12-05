# Independent review of higher-loop steps and collar jets

Issue #305, adjoint overlap. Human operator: Li Botao. Distinct reviewer:
OpenAI Codex, /root/source_integrability. I did not derive the reviewed
running-coupling or collar-jet proof. I independently checked its algebra,
conditional differential inequalities, cited primary continuum
coefficients, exact donor source, and stated acceptance scope.

Reviewed final files:

| File | SHA-256 |
|---|---|
| three_loop_step_and_collar_remainder.md | 052dbb1b091e0ec09e11a3ccfde77cd32e2f6ae6795881ccbf7d8443ff3b2a7b |
| check_three_loop_step_and_collar.py | c641c0f9ddf3c656853ff1823fc1e14beea231121270b09aa7d13a91cb6c0868 |

**Verdict:** accepted as exact coefficient algebra and conditional
quantitative suppliers. The note does not establish a lattice
three-loop coefficient, the original uniform remainder hypotheses,
the anisotropy hypotheses, or a completed milestone.

## Continuum normalization and actual finite-step algebra

I opened the primary papers
[hep-ph/9606323](https://arxiv.org/pdf/hep-ph/9606323) and
[hep-ph/9609325](https://arxiv.org/pdf/hep-ph/9609325).
With no chiral matter, their group coefficients give
\[
 -3C(G),\qquad -6C(G)^2,\qquad -21C(G)^3
\]
for the first three dimensional-reduction coefficients in their
respective powers of \(g/(4\pi)\). Thus \(C(G)=2\) gives exactly
\(-6,-24,-168\). The NSVZ geometric denominator instead gives
\(-12C(G)^3=-96\) at the third order. The proof correctly treats this
difference as a scheme issue and leaves lattice matching open.

For \(\beta=4/g^2\), multiplying by \(-8/g^3\) gives
\[
 \frac3{\pi^2}+\frac3{\pi^4\beta}
                 +\frac{21}{4\pi^6\beta^2}.
\]
The finite backward step through \(g^8\) has precisely the
coefficients printed in (3). Inverting that polynomial gives (4);
the coefficient \(18(\log3)^2/(4\pi^6\beta^2)\) is retained.
The chain rule for \(\beta'=\beta+c_0+c_1/\beta\) gives
\[
 \frac{21}{4\pi^6}+\frac{3c_0}{\pi^4}
                         -\frac{3c_1}{\pi^2}
\]
at order \(1/(\beta')^2\). In particular \(c_1=3/(4\pi^4)\) at
\(c_0=0\) gives the stated NSVZ coefficient \(3/\pi^6\).
The constant collar shift contributes the stated \(6\kappa/\pi^4\)
when used as a change of coupling coordinate.

## Conditional infinite-tail and single-step bounds

Under the actual hypothesis (6), the derivative is at least
\(3/(2\pi^2)\) at and above the stated initial inverse coupling.
A first-exit argument keeps the trajectory in that range. This is
enough to justify the change of variable used in the tail integral.
I checked the exact primitive product:
\[
 \left(\frac{\pi^2}3-\frac1{3\beta}
                  -\frac1{4\pi^2\beta^2}\right)
 \left(\frac3{\pi^2}+\frac3{\pi^4\beta}
                  +\frac{21}{4\pi^6\beta^2}\right)-1
 =-\frac5{2\pi^6\beta^3}-\frac{21}{16\pi^8\beta^4}.
\]
Taking the absolute value of the remainder multiplier and integrating
\(\beta^{-3}\) gives exactly the constant in (8), including the
factor \(\pi^2/(3\beta^2)\). The two-loop primitive derivative is
\(\pi^4\beta/[3(\pi^2\beta+1)]\); multiplication by the two-loop
vector field is one. The same argument therefore gives precisely
\(2\pi^4K_2/(9\beta)\) in (10).

I also independently verified the added finite-step estimate (10a),
rather than relying only on its symbolic test. For \(b\ge2\) and
\(b^3\ge128K\), the polynomial decrement per unit backward time is
bounded by \(1387/3888\), and the actual absolute backward rate on
\(\beta\ge b/2\) is bounded by \(1711/3888\). Both are less than
one half. Since \(\log3<2\), both paths stay above \(b/2\).

Using the two exact reciprocal identities displayed in the final
proof, the five contributions to the integrated polynomial residual
are bounded by
\[
 \frac1{b^3}\left[
 \frac2{27^2}+\frac7{27\cdot972}
 +\frac2{9\cdot27^2}+\frac4{81}+\frac{56}{972}\right]
 =\frac{965}{8748b^3}<\frac1{8b^3}.
\]
These respectively come from the linear reciprocal remainder,
its next constant and quadratic-time terms, the remaining squared
decrement, and the squared-reciprocal difference. The actual
omitted beta-function term integrates to at most \(16K/b^3\).
The vector-field Lipschitz exponent is at most \(25/243<1/8\);
its exponential is at most \(8/7\). Therefore the final error is
bounded by
\[
 \frac87\left(\frac{16K}{b^3}+\frac1{8b^3}\right)
 =\frac{128K+1}{7b^3}.
\]
No derivative of the unknown remainder is assumed in this argument.

The two discrete bounds in (11) follow by keeping the first summand
and bounding the decreasing tail by an integral. They bound summed
step defects. The note correctly requires a stability theorem
before turning those defects into a trajectory error.

## Exact donor source checked independently

I fetched the following files at donor commit
986dd35e0c0c930b90b0cd5886fb066ff7126be0 and checked that the returned
Git blob identifiers agree:

| Donor path | Git blob |
|---|---|
| YM/CF/Vp929/Stage/API.lean | 14b1f16e48d8413072b9451d36e1478750a354db |
| YM/CF/Vp929/Stage/Strut.lean | dde35ca685f91714ec6799a7178f5515b5a1102c |
| YM/CF/Vp929/Stage/Prices.lean | 04fdc5dc7cfc0f7d85a5cedec94e3971e890d5bb |
| YM/CF/Vp929/Analysis/Shooting.lean | 9d2e8b5e467f8c0f2e25cd049586ef634a3d0220 |

The API defines the real bounds \(53y/100,7y/4\), imaginary width
\(3y/(1+\log y)^{30}\), and the smaller real interval in the note.
Its Certified structure supplies the exact scalar cost and
holomorphy only under its full input hypotheses. The proposed
Cauchy circle lies in that domain when the quoted strip bound
holds. Thus (13) is correct about a positive coupling; it does
not establish a Laurent remainder at infinite inverse coupling.

The Strut definition of the posted cost, its Chill statement,
the Prices weighted sum \(1/400\), and the Shooting contraction
factor \(1/4\) are all present at those pins. Shooting uses the
ordinary norm of the finite complex coupling vector. Hence
the defect estimate is \(4/3\) times the same-norm defect, as in
(15). The manuscript keeps the candidate-cylinder and actual
Posts hypotheses; these cannot be inferred merely from the
continuum coefficients.

## Collar and anisotropy

I fetched the cited PR334 gauge-remainder note at commit
16b0b3c51d608fb81ec1f837f7e1d2f076d66145; its returned blob is
3f12903f08982bc410e42504bf59e173d12dad9f. It contains the collar
normalization, original real-jet input norm, and the stated
sufficient threshold quoted by the reviewed proof. I treat that
threshold as an inherited statement from the pinned note, not as
a new independent interval certification.

For the exact single-plaquette test,
\[
 a(s)=2-2\cos s,\qquad
 a''(0)=2,\qquad a^{(4)}(0)=-2,
\]
so the second and fourth derivatives in (18) are exactly the
printed values. Their sum is \(12r''(0)\); six affected faces and
the actual direction scaling give \(72r''(0)t^4\).
After the exact quartic subtraction, the one-link sixth
derivative from all six faces is \(720r'''(0)\).
These are identities for the full compensator. They do not
justify replacing the original collar by a Wilson-coupling shift.

For the anisotropy claim, the derivative bound in (19) makes
the displayed Newton map a contraction with constant \(1/2\).
Its displacement of the disc center is at most half the radius.
It therefore maps the closed disc to itself and gives (20).
The nonzero derivative and uniqueness give the stated local
holomorphic dependence, provided the entire disc remains in
the admitted complex domain and the estimates hold uniformly
over the other original coupling and activity variables.
The requirement that the real enclosure stays in
\(|\xi-1|\le1/20\) is correctly retained.

## Replay and scope

I independently ran

    python3 -I -B n1/research/overlap_adjoint_20261205/check_three_loop_step_and_collar.py

The exact symbolic replay passed all 36 checks. I read its
coefficient comparisons, rational residual constants, primitive
identities and collar-jet tests. It checks finite algebra and does
not claim to verify the uniform physical hypotheses.

The reviewed results preserve the full original field and source
content and the original measure. The missing matched lattice
remainder in (6), complete donor-input/output transfer, and
anisotropy bounds in (19) remain genuine missing estimates.
No C14, C15, C16, C17 or C18 completion follows from this note.

Signed: OpenAI Codex, /root/source_integrability.
