# Quartic variance--prediction and the same-label replica supplier

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, 18 December
2026, continuing PRs #634 and #637. The exact two-law obstruction in
(28)--(32) was supplied by OpenAI `/root/chiral` and integrated by `/root`.

**Status.** The smooth Schatten-four criterion of #637 has a direct
one-power conditional variance--prediction bound. Under refinement, the
discarded conditional mean is retained as a third positive fourth-moment
term. The same quartic supplier is exactly a same-label collision in two
conditionally independent diagnostic lists. The specific one-copy
determinant/exterior generator below has square-free spectral labels and does
not determine that collision after averaging. A pointwise logarithmic
curvature does isolate it, but no protected chiral representative is
established. The interacting fourth-moment estimates remain open. No
C14--C18 gate, continuum limit, or score is claimed.

## 1. Same physical law and strengthened comparator floor

Use the complete same-strength actual terminal quadratic `A`, the physical
safe-flat predictor `B`, translated origin, terminal frame and thermal seam
of #634--#637. Choose the predictor-only extension inside the same
`Delta(theta_0)>=h` flat class as #613. With

\[
 l=3\cdot32^4,
 \qquad
 b=\left(1+{1\over16l}\right)^{-1/2},                    \tag{1}
\]

one has `sigma_min(B)>=b` and `m(B)<=1/16` pointwise. Put

\[
 D=(A-B)^*(A-B)={1-\operatorname {Re}W\over2},
 \qquad W=(2B-1)^*(2A-1).                                \tag{2}
\]

Then `0<=D<=1`. Every trace below is over all `4l` terminal directions and
every expectation uses one power of the complete unrestricted endpoint law
`E_a` in original massless-vacuum units.

The #637 sufficient moment is

\[
 Q_2:=E_a\operatorname {Tr}D^2
 <4b^4={4\over(1+1/(16l))^2}.                             \tag{3}
\]

## 2. One-power Schatten-four variance--prediction bound

Let `G` contain the complete comparator data, so `B` is `G`-measurable, and
set

\[
 M_G=E_a[A\mid G],                                        \tag{4}
\]

\[
 F_G=E_a\|A-M_G\|_{S_4}^4,
 \qquad
 P_G=E_a\|M_G-B\|_{S_4}^4.                               \tag{5}
\]

These are respectively the fourth conditional fluctuation moment and the
fourth prediction moment. Minkowski in the Banach space
`L^4(E_a;S_4)` gives

\[
 \boxed{\quad
 Q_2^{1/4}
 =\|A-B\|_{L^4(E_a;S_4)}
 \le F_G^{1/4}+P_G^{1/4}.
 \quad}                                                    \tag{6}
\]

Consequently the direct sufficient estimate is

\[
 \boxed{\qquad
 F_G^{1/4}+P_G^{1/4}<\sqrt2\,b.
 \qquad}                                                   \tag{7}
\]

This is not obtained by taking two powers of a density ratio. Both terms in
(5) are expectations with one copy of the physical endpoint density.

### Refinement without discarding the conditional mean

Let `G_0` be contained in `G_1`, assume `B` is already `G_0`-measurable, and
write `M_i=E_a[A|G_i]`. Define

\[
 F_1=E_a\|A-M_1\|_{S_4}^4,
 \quad
 H_{10}=E_a\|M_1-M_0\|_{S_4}^4,
 \quad
 P_0=E_a\|M_0-B\|_{S_4}^4.                               \tag{8}
\]

The exact decomposition

\[
 A-B=(A-M_1)+(M_1-M_0)+(M_0-B)                            \tag{9}
\]

and Minkowski give

\[
 \boxed{\quad
 Q_2^{1/4}
 \le F_1^{1/4}+H_{10}^{1/4}+P_0^{1/4}.
 \quad}                                                    \tag{10}
\]

Thus the discarded-mean fourth moment `H_10` is paid explicitly. A sufficient
multiscale gate is

\[
 F_1^{1/4}+H_{10}^{1/4}+P_0^{1/4}<\sqrt2\,b.              \tag{11}
\]

Unlike the Hilbert-square identity of #634, fourth moments do not obey an
exact Pythagorean conservation law under refinement. Equation (10), rather
than deleting `H_10`, is the safe replacement.

## 3. Improved one-power square threshold

The same stronger comparator floor also sharpens #634 without using fourth
moments. Let

\[
 L_G=E_a\|A-B\|_{\rm HS}^2
 =E_a\operatorname {Tr}V_G+E_a\|M_G-B\|_{\rm HS}^2.       \tag{12}
\]

Here

\[
 V_G=E_a[(A-M_G)^*(A-M_G)\mid G]                          \tag{12a}
\]

is the complete conditional covariance.

For any fixed

\[
 L_G<R<4b^2={4\over1+1/(16l)},                            \tag{13}
\]

the fourfold Mirsky bound gives, on `||A-B||_HS^2<=R`,

\[
 \sigma_{\min}(A)\ge b-\sqrt R/2,
 \qquad d_R=(b-\sqrt R/2)^2.                              \tag{14}
\]

The aggregate `m(B)<=1/16` still gives

\[
 m(A)\le M_R=(1/4+\sqrt R/2)^2.                           \tag{15}
\]

Therefore the original-unit vacancy satisfies

\[
 {Z_0\over Z_a}\ge
 \left(1-{L_G\over R}\right)
 d_R^{M_R/(1-d_R)}>0.                                     \tag{16}
\]

The old aggregate-only threshold was `15/4`. The `h`-safe operator floor
raises it to

\[
 {4\over1+1/(16l)}=3.9999999205271418784\ldots .          \tag{17}
\]

Equations (12)--(17) retain the exact one-power variance and prediction
identity, including the square of every discarded conditional mean.

## 4. Exact two-list collision representation

For a fixed complete endpoint sample, including strength, gauge field,
translated origin, frame and comparator, let `d_1,...,d_{4l}` be the
eigenvalues of `D`. Denote this full sample by `U`. Conditionally on it, draw two independent
lists of Bernoulli marks

\[
 X_j,Y_j\in\{0,1\},
 \qquad
 P(X_j=1\mid U)=P(Y_j=1\mid U)=d_j,                       \tag{18}
\]

independently in both `j` and the list label. The same-label collision count

\[
 C=\sum_{j=1}^{4l}X_jY_j                                 \tag{19}
\]

has

\[
 E[C\mid U]=\sum_jd_j^2=\operatorname {Tr}D^2,
 \qquad E C=Q_2.                                          \tag{20}
\]

This is an exact positive two-list supplier. It is a diagnostic
randomization after sampling the complete physical law; it is not inserted
into the action or used to replace the physical source. The fully folded
relative phase is visible: at `W=-1`, every `d_j=1` and `C=4l`
deterministically. Thermal resonance is one possible physical mechanism for
approaching such a fold, not an identification of every `W=-1` sample.

There is also an exact relative-character form

\[
 \operatorname {Tr}D^2
 ={3(4l)\over8}-{1\over2}\operatorname {ReTr}W
 +{1\over8}\operatorname {ReTr}W^2.                      \tag{21}
\]

The cancellation among all three terms is essential near `W=1`.

## 5. Linear exterior derivatives and the nonlinear one-copy diagnostic

For fixed `D` define the one-copy square-free polynomial

\[
 F_U(s)=\det(1+sD)=\prod_j(1+sd_j).                       \tag{22}
\]

Its derivatives generate elementary symmetric functions:

\[
 F_U'(0)=\sum_jd_j,
 \qquad {1\over2}F_U''(0)=\sum_{i<j}d_id_j.               \tag{23}
\]

The diagonal power sum is absent from these polynomial derivatives because a
Grassmann/exterior label cannot be used twice. Repeated eigenvalues on
distinct labels remain separate square-free terms. Pointwise,

\[
 \operatorname {Tr}D^2
 =\left(\sum_jd_j\right)^2-2\sum_{i<j}d_id_j.             \tag{24}
\]

After the gauge expectation, derivatives of `E_a F_U(s)` alone do not give
(24), because they lack the fluctuation `E_a(Tr D)^2`.

There is an exact one-copy **nonlinear** diagnostic:

\[
 \boxed{\quad
 Q_2=-E_a\left[\left.{d^2\over dz^2}
          \log\det(1+zD)\right|_{z=0}\right].
 \quad}                                                    \tag{25}
\]

The expectation in (25) is taken after the pointwise logarithm. It is not
the second derivative of the logarithm of a physical partition function and
does not receive chiral-ring protection merely from its one-copy notation.

Introduce only as a diagnostic the two-copy generating function

\[
 H(s,t)=E_a\{\det(1+sD)\det(1+tD)\},
 \qquad F(s)=E_a\det(1+sD).                               \tag{26}
\]

Then

\[
 \boxed{\quad
 Q_2=\partial_s\partial_tH(0,0)-\partial_s^2F(0).
 \quad}                                                    \tag{27}
\]

Equation (27) is exact, but it is a difference of two generally extensive
terms. Separate pressure bounds do not control that cancellation. Available
routes include the positive same-label collision (20), the averaged
pointwise logarithmic curvature (25), and the fourth-moment
variance--prediction gate (11); none is bounded here.

The whole averaged one-copy polynomial is still insufficient. For
`0<=i<=j<=3`, let `D_ij` have eigenvalue `i/3` on one quartet, `j/3` on a
second quartet and zero on every other terminal direction. Give the ordered
support

\[
 (00,01,02,03,11,12,13,22,23,33)                       \tag{28}
\]

the signed integer weights

\[
 (5,-87,-282,-1,405,-81,-282,405,-87,5).                \tag{29}
\]

The positive and negative weights both sum to `820`, so their normalized
parts define two probability laws. Exact polynomial arithmetic gives

\[
 \sum_{i\le j}w_{ij}(1+iz/3)^4(1+jz/3)^4=0              \tag{30}
\]

for every `z`, whereas

\[
 E_+\operatorname {Tr}D^2-E_-\operatorname {Tr}D^2
 =-{32\over41}.                                         \tag{31}
\]

This is already compatible with the circle/quartet algebra. With `B=1`, on
a quartet of eigenvalue `d` choose any real skew-orthogonal `J` and set

\[
 A=(1-d)1+\sqrt{d(1-d)}J.                               \tag{32}
\]

Then `A^*A=Re A` and `(A-B)^*(A-B)=d1`. Thus equality of the complete
averaged one-copy determinant does not determine `Q_2`, even inside the
circle/quartet class. This algebraic example is not asserted to be the
pushforward of a physical gauge law.

Ordinary chiral-ring closure alone supplies no bound on this diagonal
supplier. The observable `D=(A-B)^*(A-B)` contains both a response and its
adjoint. No holomorphic local superfield representative, anti-supercharge
exactness, or protected chiral-ring Ward identity has been established for
this nonlocal real terminal diagnostic. Chiral selection rules can cancel
specified components of the tangent and supersymmetric anomalous dimensions
can improve its running, but neither fact makes (20) or (25) a protected
chiral product. This statement concerns the present determinant/exterior
generator and terminal diagnostics; it is not a claim about every possible
one-copy chiral observable.

## 6. Perturbative use and physical scope

On a regular chart write the complete transported response as

\[
 A-B=gC_1+g^2C_2+R_3.                                    \tag{33}
\]

Assume on the chart that `||C_1||_{S_4}` and `||C_2||_{S_4}` are uniformly
bounded and that, for a fixed constant `K`,

\[
 \|R_3\|_{S_4}\le K|g|^3.                               \tag{34}
\]

Then the Schatten Holder inequality gives the bounded-remainder expansion

\[
 \operatorname {Tr}D^2
 =g^4\operatorname {Tr}(C_1^*C_1)^2+O(|g|^5).            \tag{35}
\]

If a chiral identity proves `C_1=0` for a specified complete physical
channel, the same hypotheses give

\[
 \operatorname {Tr}D^2
 =g^8\operatorname {Tr}(C_2^*C_2)^2+O(|g|^9).            \tag{36}
\]

No such cancellation is asserted for all transported rows, and a further
identity could also cancel `C_2`. One- or two-loop anomalous scaling must be
combined with uniform fourth moments of the nonlinear remainder and with
(10) across conditioning layers.

In a shared Gamma-hermitian terminal frame, put `Delta=A-B` and suppose
`Delta^*=Gamma Delta Gamma`, `Gamma^2=1`. Then

\[
 D=(\Gamma\Delta)^2,
 \qquad \operatorname {Tr}D^2=\operatorname {Tr}(\Gamma\Delta)^4. \tag{37}
\]

This exact quartic rewriting can expose supersymmetric tangent
cancellations, but by itself it does not make the terminal observable a
protected chiral representative.

Every positive-body exact or accidental kernel, thermal branch, charged
copy, saturation channel and image multiplicity remains in `D`, (5), (8),
and (20). Common endpoint bodies of zero actual density have zero `E_a`
weight; independent insertions saturating them are outside this endpoint-
body theorem. No components or source sectors are pooled. The extensive
clipped pressure error does not control (20) or the cancellation in (27). A
persistent noncontact term at fixed relative strength still needs at least
`beta^(3/50)` cyclic growth to defeat a translated `beta^(-3/50)` gain.

## 7. Reproduction

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_replica_quartic_prediction_dec18.py
```

The checker verifies the noncommutative `L^4(S_4)` prediction bounds, nested
discarded-mean term, strengthened square threshold, two-list collision,
character identity, pointwise logarithmic curvature, the exact two-law
one-copy determinant counterexample, two-copy derivative identity,
perturbative fourth-order onset and `W=-1` saturation. These are finite
algebraic checks, not an interacting gauge quadrature.

## 8. Independent review

- Technical review: OpenAI `/root/averaged_comparator_technical`, distinct
  from the author and contributor, checked every constant, the exact signed
  construction, quartet-circle realization, remainder orders and
  Gamma-hermitian identity; final pass after replaying all 2,470 cases.
- Scope review: OpenAI `/root/averaged_comparator_scope`, distinct from the
  author and contributor, checked the complete physical law, source/probe
  distinction, chiral limitations, nonduplication with #600 and #603 and
  non-scoring status; final pass.
- Specialist recheck: OpenAI `/root/chiral` independently expanded the nine
  polynomial coefficients and confirmed the exact `-32/41` gap and all
  chiral/perturbative qualifications. This is not counted as the independent
  review of the counterexample because `/root/chiral` supplied it.

