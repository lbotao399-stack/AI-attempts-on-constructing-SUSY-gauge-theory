# Distinct analytic review of the original conditional energy tails

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/longitudinal_mass`. Author: ChatGPT, GPT-6 Astra Pro,
`/root/admissible_weak_coupling`; the coordinator
`/root` contributed the norm-valued extension, exact quadratic
minimum estimate and all-link union. This review separately checks all
three coordinator contributions and the author calculation.

Review date: 27 November 2026, America/Los_Angeles. Immutable input:
`1f014a7797c1b7c8b9208652b4343c710bf8ae8f`.
This is a separately tasked internal AI review, not a human review or
formal verification. The reviewer did not author this packet. The
author proof, checker, certificate and source registry were not edited.

**Disposition: PASS within the stated scope; no blocking issue found.**
The accepted result is the original source-norm conditional action-excess
estimate, the complete positive-mass link Pfaffian comparison and the
explicit original-field limitations. Neither physical endpoint signs nor
actual tuned masses are proved. Additional scientific check credit and
milestone credit from this review are both zero.

## 1. Full source degree and the norm-valued extension

I checked the degree argument against
[sources/eleven_link_absolute_minor_moments.md](../sources/eleven_link_absolute_minor_moments.md).
The two oriented Majorana hopping terms combine with the original
rank-two spin factor. Both spin rows remain. For each of the two
complete three-color factors, the second exterior minors of the adjoint
rotation are its cofactors and its third determinant is one. Thus the
full hopping exponential is quadratic in the adjoint entries after the
exact special-orthogonal identities, and quartic in unit-quaternion
coordinates. Extracting any coordinate coefficient of the full
Grassmann exponential retains this bound, including at kernels.

For the original four-leaf clover current, one fixed link appears at most
once in each leaf when \(N\ge6\). Its inverse is also linear in real
quaternion coordinates. Consequently a full \(2k\)-current coefficient
has degree at most \(4+2k\), the complete two-current tensor has degree
six, and the complete source polynomial of \(q\) four-spinor currents
has degree at most \(4+4q\). Summing leaves, original coordinate minors,
source subsets and spinor outputs does not raise these bounds. The proof
correctly excludes a universal degree-six claim for extra transported
currents or gauge-dependent source contacts: their actual extra degree
must be included.

The coordinator's norm-valued extension is valid. Legendre coefficients
are integrals in the same fixed finite normed coefficient space. Taking
the norm after those exact vector integrals gives, for degree four,

\[
\left\|\text{coefficient}_{i,j,\ell}\right\|
\le
\frac{(2i+1)(2j+1)(2\ell+1)}{8r^3}
\int_{[-r,r]^3}(1+|z|^2)^4\|p(U(z))\|\,d^3z.
\]

The remainder of the proof uses the triangle inequality in that same
norm; no coordinatewise summation cost or number-of-outputs factor is
required. Fixed source weights may be applied before interpolation.
This establishes the claim for the complete raw Majorana coefficient
vector and for the complete clover-current tensors, without discarding
outputs. Zero conditional normalizers are excluded only on the
zero-marginal set of that same norm-weighted law.

## 2. Exact interpolation constants

The full stereographic substitution turns degree four into total degree
eight, and degree six into total degree twelve. The exact tensor
Legendre index sets are respectively \(i+j+\ell\le8\) and
\(i+j+\ell\le12\). The recurrence gives the stated coefficient norm
bound \(3^i r^{-i}\), and

\[
\sum_{i+j+\ell\le8}(2i+1)(2j+1)(2\ell+1)3^{i+j+\ell}
=42908941,
\]
\[
\sum_{i+j+\ell\le12}(2i+1)(2j+1)(2\ell+1)3^{i+j+\ell}
=20786783275.
\]

For any monomial of total degree at most eight, its absolute value is
bounded by \((1+|z|^2)^4\) for every real \(z\); the analogous degree-twelve
bound is \((1+|z|^2)^6\). Thus the full coefficient norm sum bounds the
whole-group supremum, including the omitted chart point by continuity.
The normalized Haar density is \(4\pi^{-2}(1+|z|^2)^{-3}\).
Since \(1+|z|^2\le4\) on the cube, the constants are exactly

\[
\frac{4^7}{32}\,42908941=21969377792,\qquad
\frac{4^9}{32}\,20786783275=170285328588800.
\]

The resulting radius powers are eleven and fifteen. I checked the
general \(2k\)-current replacement in equation (9): the exponent is
\(11+4k\), and the complete finite Legendre sum has
\(i+j+\ell\le8+4k\). This is an analytic statement for every finite source
degree; the checker only explicitly enumerates degrees four and six.

## 3. Coordinator contributions: true minimum and all-link union

The full six-staple sum is a real quaternion of norm \(h\le6\), written
\(hU_*^{-1}\). The Wilson action depending on this one link is exactly
\(24-2\operatorname{Re}\operatorname{tr}_{\mathbf2}(UhU_*^{-1})\).
The point \(U_*\) is a true conditional minimum, and the chart yields

\[
S_W(U(z))-\min_VS_W(V)
=\frac{8h|z|^2}{1+|z|^2}
\le 8\cdot6\cdot3r^2=144r^2.
\]

For \(r=\min\{1,g/12\}\), one has \(144r^2\le g^2\) both when
\(g\le12\) and when \(g\ge12\). Thus the lower integral over the cube
loses only a factor \(e^{-1}\). The upper integral on an excess event
loses \(e^{-s/g^2}\); its remaining Haar volume is at most one. These
facts prove the displayed conditional tails for every exterior with
nonzero normalization, every positive coupling and every real mass.
The calculation concerns the full absolute-coefficient or norm-weighted
law; it never identifies that law with signed physical normalization.

For the coordinator's all-link result, integrating the uniform
conditional bound gives the same unconditional bound for each link in
one fixed full source-norm law. There are exactly \(4N^4\) links. Therefore

\[
4(21969377792)=87877511168,\qquad
4(170285328588800)=681141314355200.
\]

At \(g_N^2=K_0/\log N\), the exponential is \(N^{-s/K_0}\); multiplication
by \(4N^4\) gives \(N^{4-s/K_0}\). Every fixed finite source degree has
only its displayed fixed power of \(\log N\). Hence \(s>4K_0\) is
sufficient for this action-excess bound to tend to zero. No independence
assumption enters, and no plaquette-concentration assertion follows.

The joint-event argument is also valid: when two links share no
plaquette, the action-excess event at either link is measurable under
conditioning away from the other. Uniform conditional estimates can be
iterated even though the original polynomial weight does not factor.
At most eighteen other links share a plaquette with a given link, so a
specified set of \(j\) links contains a suitable subset of size at least
\(\lceil j/19\rceil\). The seam does not change this incidence count.

## 4. Complete one-link Pfaffian comparison

The retained accretivity supplier gives the full-matrix inverse bound
\(\|D_W(m)^{-1}\|\le1/m\) for \(m>0\). The retained reality supplier
uses the original charge-conjugation congruence and real thermal seam.
Together with the positive leading mass coefficient and absence of
positive-mass zeros, this establishes positivity in the original
Pfaffian orientation, rather than assuming it.

The difference of two adjoint rotations has rank at most two and norm
at most two. Each original spin factor has rank two. Both complete
endpoint hopping blocks therefore give full update rank at most eight.
Their disjoint input and output endpoint spaces make the update norm
the larger block norm, at most two. The antiperiodic sign changes neither
claim.

Multiplying by the old full inverse gives rank at most eight and norm
at most \(2/m\). The determinant ratio has at most eight eigenvalues
different from one, each of modulus at most \(1+2/m\). Taking the
positive Pfaffian square root and reversing the comparison proves
equation (16) with fourth power. No restricted-mode model is used, and
no negative-mass extension of its nonzero-denominator premise is made.

## 5. Actual field constructions and what they establish

The balanced exterior sets exactly three parallel links at positive
unit displacements to \(-I\), retaining the other parallel links at
negative displacements as \(I\). The six staples are three \(I\) and
three \(-I\) for all \(N\ge6\). At \(m=1/2592\), the link ratio is
bounded by \(5185^4=722761553850625\), while

\[
\frac2\pi\int_{\pi/3}^{2\pi/3}\sin^2u\,du
=\frac13+\frac{\sqrt3}{2\pi}>\frac13.
\]

This proves the stated strict conditional floor
\(1/2168284661551875\). The proof correctly does not assign positive
marginal probability to one fixed exterior. The neighborhood
\(h<g^2/8\) has gauge-action oscillation \(8h<g^2\), so the floor divided
by \(e\) holds there. Its positive-mass marginal is positive at each
fixed coupling, with no asserted uniform asymptotic probability.

For the periodic field
\(U_0(x)=\exp(i\pi x_1\sigma_3/3)\), \(U_1=U_2=U_3=I\),
the condition \(6\mid N\) gives exact periodicity. All four original
\(01\) clover leaves equal \(\exp(-i\pi\sigma_3/3)\). Thus

\[
F_{01}=-\frac{i\sqrt3}{2}\sigma_3,\qquad
S_W=2N^4,\qquad \|I-\operatorname{Ad}U_{01}\|=\sqrt3.
\]

For directions zero and one the actual link times its staple sum is
\(5I\), and for the other directions it is \(6I\). Every link is a
conditional minimum, yet the plaquettes are not admissible. Continuity
gives the asserted positive-measure neighborhoods at positive mass.
This is a valid original-field limitation of the proposed concentration
inference. It is not a probability estimate or a tuned-mass counterexample.

## 6. External background theorem and original normalization

I independently read Hernández, Jansen and Lüscher,
[hep-lat/9808010v2](https://arxiv.org/pdf/hep-lat/9808010),
equations (1.2), (2.16) and Appendix C. In unit lattice spacing their
zero-parameter operator is \(A_0=1-D_W(0)\).
Appendix C has twelve ordered direction pairs; the prefactor \(1/4\)
combines the reordering loss \(4\epsilon\) and commutator losses
\(2\epsilon,4\epsilon\) into \(30\epsilon\).
The proof requires full unitary shifts and represented plaquette
commutator bounds. It applies to the full adjoint representation and
the real central thermal seam, which cancels around plaquettes.

The original negative endpoint obeys
\(D_W(-1/2592)=(1-1/2592)I-A_0\). With
\(\epsilon=1/155520\), the reverse triangle inequality gives

\[
\sigma_{\min}(D_W(-1/2592))
\ge\sqrt{1-1/5184}-1+1/2592
\ge1/5184.
\]

The last inequality follows from
\(\sqrt{1-1/5184}\ge1-1/5184\).
The sufficient fundamental condition is consistent with
\(\|I-\operatorname{Ad}U_p\|\le2\|I-U_p\|\).
This is solely a background inverse bound; the original rough-field
integrations are retained and their probabilities are unproved.
The finite checker correctly states that it does not reprove the
imported analytic theorem.

## 7. Independent replay, immutable sources and credit

The independent command was

```text
python3 -I -B physical_tuning40p45/weak_coupling/verify_original_conditional_energy_tails.py
```

It exited with code zero under Python 3.12.14. Its complete JSON output
matches the frozen certificate byte for byte. All eight declared
grouped exact checks passed:

| Group | Checked content |
|---|---|
| 1 | All twenty color minors and the full two-factor degree identity |
| 2 | Exact Legendre reproduction and coefficient bounds through degree twelve |
| 3 | Every tensor index and both exact tail constants |
| 4 | All quaternion monomials of degrees at most four and six, plus the quadratic radius arithmetic |
| 5 | Forty-eight complete twenty-four-coordinate hopping updates, all four spinor rows, three colors and both seam signs |
| 6 | Actual periodic flux stars and all four clover leaves, at periods six, twelve and thirty-six |
| 7 | Consistent balanced exteriors, normalized Haar shell and link conflict count |
| 8 | Negative-cap arithmetic and all-link constants |

These finite cases support the displayed algebra. The full original
\(N=36\) physical integral is not evaluated; checking a periodic field
at \(N=36\) is not that integral.

I independently recomputed the byte length, SHA-256 and Git blob SHA-1
of all seven captured source files and matched every Git hash and size
against the immutable tree in
`publication40p45_longitudinal/input_blob_map.json`.
The source registry and the four frozen author artifacts match the
author receipt. The adjacent review snapshot records those bindings,
the raw replay and this review's hash.

All original physical normalization costs remain where needed.
The source-weighted probability of the admissible set, the
absolute-to-signed comparison at negative mass, the longitudinal Ward
endpoint ratios, actual tuned masses with the original scaled limit,
and the compatible interacting trajectory remain open.
This review adds zero scientific checks beyond the author's eight
declared groups and zero milestone credit.

