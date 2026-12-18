# Bounded chiral-angle control of the complete count Hellinger mismatch

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, 18 December
2026, continuing PRs #629--#632.

**Status.** The complete actual and safe-flat coefficient-count laws are
Poisson-binomial pushforwards of their physical terminal quartet spectra.
Hellinger data processing, a bounded chiral angle, and Hoffman--Wielandt give
a direct samplewise matrix upper bound for the two-list mismatch of #631.
The bound is defined at exact kernels and uses the complete physical endpoint
law. A cutoff-uniform interacting estimate of the resulting bounded matrix
square remains open. No C14--C18 gate, continuum limit, or score is claimed.

## 1. Strength convention and physical comparator

Let `0<a<=1` be the **polynomial strength** of #629--#632; it is the square
of the amplitude used in #613. In the common translated terminal frame let

\[
 H=A_1^*A_1,\qquad 0\le H\le1,                              \tag{1}
\]

where `A_1` is the actual strength-one terminal quadratic. Its eigenvalues
are `v_1,...,v_l`, once per adjoint chiral quartet, with `l=3*32^4`. The
exact chiral factorization is

\[
 p_a=p_1\prod_{r=1}^l\{v_r+a(1-v_r)\}.                     \tag{2}
\]

All transported physical rows, the thermal seam, charged copies and image
multiplicities remain in `A_1`, `p_1`, and the quartet list.

Use the corrected averaged-holonomy safe-flat comparator of #617 on its safe
chart. Extend it on the complement by one fixed commuting nonresonant flat
field with the same physical origin and thermal-seam convention. This is only
a predictor and is never inserted into the endpoint density. Denote its
strength-one terminal square by `H_flat` and its quartet eigenvalues by
`w_1,...,w_l`. The extension is chosen so that the reviewed safe-flat bound
of #618 holds at the active strength

\[
 0<a\le\left({a_h\over256\sqrt l}\right)^2,
 \qquad \sum_jj\pi_j\le {1\over16}.                         \tag{3}
\]

The global extension is material: a mixture or conditional mean of flat
fields need not have the Poisson-binomial law used below.

## 2. Exact Bernoulli lift

For `0<=v<=1` define

\[
 q_a(v)={a(1-v)\over v+a(1-v)},                              \tag{4}
\]

and the bounded chiral angle

\[
 \theta_a(v)=\arctan\sqrt{{a(1-v)\over v}}\quad(0<v\le1),
 \qquad \theta_a(0)={\pi\over2}.                            \tag{5}
\]

Thus `q_a(v)=sin^2 theta_a(v)` including both endpoints. Expanding (2)
shows that the actual coefficient-count list `nu` of #631 is the law of

\[
 J=\sum_{r=1}^l B_r,\qquad P(B_r=1)=q_a(v_r),               \tag{6}
\]

for independent Bernoulli variables conditional on the physical sample.
The safe-flat list `pi` is the analogous law formed from `q_a(w_r)`. This is
an algebraic lift of the admitted coefficient lists, not an extra source or
an enlargement of the gauge law.

On a common endpoint body with `p_a=0`, assign `nu` any fixed normalized
list. Such bodies have zero `E_a` weight, so (11) is independent of this
convention. Positive-body exact and accidental kernel sectors are not
discarded. An independent insertion that can saturate a common zero body is
not controlled by this endpoint-body comparison.

## 3. Data processing and the angle bound

Order the two quartet spectra and pair equal ranks. For a binary configuration
`omega` let `P(omega)` and `Q(omega)` be the two product-Bernoulli laws.
Cauchy--Schwarz within each level set `sum omega_r=j` gives

\[
 \sum_{j=0}^l\sqrt{\nu_j\pi_j}
 \ge\sum_\omega\sqrt{P(\omega)Q(\omega)}.                  \tag{7}
\]

The product affinity factorizes exactly:

\[
 \sum_\omega\sqrt{P(\omega)Q(\omega)}
 =\prod_{r=1}^l
 \cos\{\theta_a(v_r)-\theta_a(w_r)\}.                     \tag{8}
\]

Every cosine lies in `[0,1]`. Since
`1-product x_r <= sum(1-x_r)` and `2(1-cos x)<=x^2`, (7)--(8) imply

\[
 \boxed{\quad
 h^2(\nu,\pi)
 \le\sum_{r=1}^l|\theta_a(v_r)-\theta_a(w_r)|^2.
 \quad}                                                     \tag{9}
\]

There is no factor proportional to the terminal rank.

## 4. Complete terminal-matrix supplier

Let `Theta_a(H)=theta_a(H)` be the bounded Borel functional calculus of
(5). The full terminal matrices have exact quartet multiplicity four.
Hoffman--Wielandt for `Theta_a(H)` and `Theta_a(H_flat)`, followed by the
quartet division, gives

\[
 \sum_{r=1}^l|\theta_a(v_r)-\theta_a(w_r)|^2
 \le {1\over4}
 \|\Theta_a(H)-\Theta_a(H_{\rm flat})\|_{\rm HS}^2.        \tag{10}
\]

Consequently the complete-law Hellinger target of #631 obeys

\[
 \boxed{\quad
 \mathcal H_a\le\mathcal A_a,
 \qquad
 \mathcal A_a:={1\over4}E_a
 \|\Theta_a(H)-\Theta_a(H_{\rm flat})\|_{\rm HS}^2.
 \quad}                                                     \tag{11}
\]

The expectation has one power of the actual endpoint density in original
massless-vacuum units. The comparator occurs only inside the bounded
diagnostic. For

\[
 0<\eta<\arccos(1/4),\qquad
 c_\eta=\cos(\arccos(1/4)-\eta),                            \tag{12}
\]

the direct uniform estimate

\[
 \mathcal A_a<2(1-c_\eta)                                  \tag{13}
\]

implies all conclusions of #631. Explicitly, with

\[
 \delta_\eta=1-{\mathcal A_a\over2(1-c_\eta)},\qquad
 \epsilon_\eta=a^l\delta_\eta\sin^2\eta,                 \tag{14}
\]

the unrestricted strength-one terminal law satisfies

\[
 P_1\{s_{\min}\ge\sqrt{\epsilon_\eta/2}\}
 \ge{\epsilon_\eta\over2-\epsilon_\eta}.                 \tag{15}
\]

For a secondary perturbative interface, scalar angle differences satisfy

\[
 |\theta_a(v)-\theta_a(w)|^2
 \le {\pi^2\over4}|q_a(v)-q_a(w)|
 \le {\pi^2\over4a}|v-w|.                                  \tag{16}
\]

Indeed `|q_a(v)-q_a(w)|>=sin^2|theta_a(v)-theta_a(w)|`, while
`|q_a'(v)|<=a^{-1}` for `0<a<=1`. The primary form (11) avoids inserting
the large factor `a^{-1}`.

## 5. Obstruction tests and perturbative use

* **Thermal resonance.** The actual resonant spectrum remains in `H`. The
  safe extension prevents the predictor from becoming undefined; it does not
  erase the actual resonant contribution to `\mathcal A_a`.
* **Exact and accidental kernels.** Positive-body kernel blocks give
  `theta_a(0)=pi/2`, so (9)--(11) remain finite without an inverse moment or
  a null-set assumption. Common zero bodies remain endpoint-null, as stated
  after (6).
* **Charged-sector saturation.** Every charged quartet and image copy is a
  separate Bernoulli factor and eigenvalue. Repeated factors are not collapsed.
* **Disconnected index components.** No path between components is used.
  Every complete positive-body endpoint sample enters (11) directly.

On a regular nonresonant chart whose relevant spectra stay away from both
functional-calculus endpoints, the square in (11) begins at second order.
A one- or two-loop computation is useful only with complete transported
physical rows and a uniform remainder controlling chart exits and the actual
kernel/resonant tail. A bound `\mathcal A_a=O(\beta^{-3/50})` transfers the
translated gain without a square-root loss. A persistent noncontact angle
contribution at fixed relative strength needs at least `\beta^{3/50}` cyclic
growth to defeat that gain. The extensive clipped pressure error does not
control (11).

## 6. Reproduction

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_chiral_angle_hellinger_dec18.py
```

The checker enumerates product configurations and count pushforwards,
verifies (7)--(9), endpoints and repeated factors, checks (10) on noncommuting
complete terminal matrices with exact quartet multiplicity, and stress-tests
thermal, kernel and charged/image fixtures. These are finite algebraic
checks, not an interacting gauge quadrature.

## 7. Independent review

- Technical review: `/root/averaged_comparator_technical`, final PASS after
  checking the strength convention, Bernoulli lift, data-processing direction,
  product affinity, angle constants, sorted Hoffman--Wielandt comparison,
  quartet factor, #631 event constants, endpoint qualifications and checker.
- Scope review: `/root/averaged_comparator_scope`, SCOPE PASS after requiring
  and checking the common-zero-body convention, independent saturating-source
  exclusion, positive-body kernels, physical frame/seam/origin, predictor-only
  extension, charged/image sectors, disconnected components, conditional
  perturbative language, no pooling and no gate or score claim.

