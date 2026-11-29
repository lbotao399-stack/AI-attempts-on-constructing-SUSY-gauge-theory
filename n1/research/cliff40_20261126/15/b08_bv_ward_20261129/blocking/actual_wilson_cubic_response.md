# Actual Wilson cubic, Pfaffian and source-response pilot

Author: ChatGPT, GPT-6 Astra Pro, internal agent `bv_block_36`.
Human operator: Li Botao. Date: 29 November 2026.
Input: PR #219, `cf04f3e55e27f4948e592b68417876e33a29ad59`.

This check supplements the eight-chi-row source-family comparison. It
uses the **actual point-split cubic variation**, actual clover-source
derivative, complete original Wilson gauge force and complete
Majorana-shift term on the shared finite Wilson fixture. The fixture
is `3 x 1 x 1 x 1`, with all 36 original Majorana coordinates,
noncommuting SU(2) links, antiperiodic time, bare mass `1/2592`, local
ghost at time one, and the unchanged full four-spinor probe `chi(0)`.
Its short-period supports overlap. This is a fixed-field method
check; it is not the admissible original `N^4` separated-cut gauge
integral and supplies no physical endpoint evidence.

The shared builder is `../comparison/wilson_fixture.py`. Its original
gamma matrices, charge matrix, four clover leaves in every plane,
temporal holonomy and oriented complete Pfaffian are reused unchanged.
No variable or physical term is removed from that fixture.

## 1. Actual source and link-variation rows

For this calculation only, `A=CD_W` is the full 36-dimensional
original skew matrix. The row matrix `F_chi` is the original
four-spinor probe, so `chi(0)=F_chi lambda`. For one active original
link and one adjoint generator, `F_(v/g)` denotes the four complete
rows multiplying the commuting ghost in the original coefficient
`v/g` from the source proof's equation (15). Thus

\[
 v_e^a/g=\xi^T F_{v/g,e,a}\lambda.                         \tag{1}
\]

The entries in (1) are built from both endpoint terms of the
original variation, with their exact factor `1/2`, `C gamma_mu`
and adjoint link transport. This is not a substituted current.
With the ghost supported on time one, the active links are its three
spatial links and its two incident temporal links. There are exactly
`5 x 3=15` link/color derivatives and `15 x 4=60` complete ghost rows.

Each link derivative of the Wilson matrix is formed from both
forward and inverse hoppings. The forward adjoint factor is replaced
by `ad(T_a) Ad(U_e)`, and the inverse factor by
`-Ad(U_e)^(-1) ad(T_a)`. The complete charge-multiplied derivative
`C(X_(e,a) D_W)` remains skew.

For every source derivative, each positive occurrence of an original
link in every clover leaf is replaced by `T_a U_e`, and each inverse
occurrence by `-U_e^(-1) T_a`. All 24 leaves of the original probe
are visited for each derivative. The coefficient derivative
`X_(e,a) F_(v/g,e,a)` is also constructed. It vanishes here because
the row of `ad(T_a)` with the same color label is zero; it is not
silently held constant.

The 60 variation rows span 12 physical row directions. Together
with the four unchanged probe rows their span has rank 16. The 60
differentiated probe rows have rank 12; variation, original-probe and
differentiated-probe rows together have rank 24. These are measured
**source-row ranks**, not dimensions of a reduced physical field
space. All 36 Majorana coordinates remain in every complete
Pfaffian and inverse. The derivative quadratics require additional
covariance data; the source-row rank alone is not a count of all
contractions.

## 2. Complete four-fermion contraction versus the density response

At the positive cap mass this complete fixed-field Wilson matrix is
invertible. The following conditional Berezin calculation uses that
inverse only in this fixture. General kernel-stratum statements in
the main proof use full complementary minors.

Wick's rule for the **ordered** four-fermion insertion gives the full
four-by-four spinor matrix

\[
\begin{aligned}
&\left\langle
 (F_{v/g}\lambda)\,
 \frac12\lambda^TC(XD_W)\lambda\,
 (F_\chi\lambda)^T
 \right\rangle_U\\
&\quad=
 F_{v/g}A^{-1}C(XD_W)A^{-1}F_\chi^T
 -\frac12\operatorname{Tr}[A^{-1}C(XD_W)]
                  F_{v/g}A^{-1}F_\chi^T .                \tag{2}
\end{aligned}
\]

The angle brackets in (2) mean the normalized complete original
Berezin integral at this one fixed gauge field. They do not mean a
gauge average. The minus trace term is the fermion-density/Pfaffian
contact. It has not been removed from the cubic response.

The checker evaluates the left side of (2) by summing **every
nonzero original upper-triangular matrix pair** in `C(XD_W)`, and
all three ordered Wick pairings for all 16 spinor-output pairs. It
independently evaluates the right side by exact matrix products.
This is done for every active link/color derivative.

The unnormalized two-field coefficient is
`Pf(A) F_(v/g) A^(-1) F_chi^T / Pf(C)`. Its full derivative is

\[
\begin{aligned}
&X\!\left[
 \frac{\operatorname{Pf}A}{\operatorname{Pf}C}
                 F_{v/g}A^{-1}F_\chi^T\right]\\
&\quad=\frac{\operatorname{Pf}A}{\operatorname{Pf}C}
 \left[
 (XF_{v/g})A^{-1}F_\chi^T
 +F_{v/g}A^{-1}(XF_\chi)^T
 -\left\langle(F_{v/g}\lambda)
       \frac12\lambda^TC(XD_W)\lambda
       (F_\chi\lambda)^T\right\rangle_U
 \right].                                               \tag{3}
\end{aligned}
\]

The separate exact Pfaffian formula is

\[
 X\operatorname{Pf}A
 =\frac12\operatorname{Pf}A\operatorname{Tr}[A^{-1}C(XD_W)].
 \tag{4}
\]

For each of the 15 derivatives, (4) is checked independently by the
complete complementary-Pfaffian derivative formula. The derivative
of a complete bordered Pfaffian, including its differentiated source
columns, is also checked independently for one specified ghost/probe
entry per derivative. All 16 entries are retained in the principal
four-field and response-matrix comparisons; the extra scalar
Pfaffian check is not a restriction of the physical source family.
Identical complementary minors are cached rather than recomputed.

## 3. Actual gauge force and complete first-ghost/probe coefficient

The gauge force is not replaced by a clover divergence. The original
action and its derivative are

\[
 S_W=2\sum_p(2-\operatorname{tr}U_p),\qquad
 XS_W=-2\sum_p\operatorname{tr}(XU_p).                    \tag{5}
\]

All 18 positive original plaquettes of the fixture are differentiated
for every active link/color. The exact forces, with generator order
one, two, three in each row, are

| Original link | Complete force values |
| --- | --- |
| spatial direction one at time one | `(-2, 6, 0)` |
| spatial direction two at time one | `(0, -2, 6)` |
| spatial direction three at time one | `(6, 0, -2)` |
| temporal link from zero to one | `(2, 2, 2)` |
| temporal link from one to two | `(2, 2, 2)` |

Each derivative includes six original plaquette occurrences, with
both occurrences retained when a short-period plaquette uses the
same link twice.

The original Majorana shift is independent of the integrated
Majorana field and is supported on time one. Its complete action
contribution against the original probe is computed before taking
the four ghost coefficients:

\[
 \left\langle (Q_\xi\lambda)^TA\lambda\chi(0)^T
                         \right\rangle_U
 =(Q_\xi\lambda)^TA A^{-1}F_\chi^T
 =(Q_\xi\lambda)^TF_\chi^T=0.                            \tag{6}
\]

The last equality follows because the gluino in `chi(0)` is on time
zero. Its clover coefficient can overlap the local gauge variation,
and its nonzero source contact in (3) remains. In particular (6)
does not set `Q_xi chi(0)` to zero.

The cubic term of `Q_xi S_total`, after moving the odd link
coefficient to the left, is exactly `g` times (2), summed over the
15 link/color derivatives. The gauge-force term is `1/g` times
`(XS_W) F_(v/g) A^(-1) F_chi^T`. The probe contact is `g` times the
sum `F_(v/g) A^(-1) (XF_chi)^T`. Combining (2)–(6) therefore computes
the full first-ghost/probe BV coefficient of the matched pilot.

Equivalently, differentiating the gauge weight and using (3) gives
the exact identity

\[
\begin{aligned}
&\frac{g\,e^{S_W/g^2}\operatorname{Pf}C}{\operatorname{Pf}A}
 \sum_{e,a}X_{e,a}\!\left[
 e^{-S_W/g^2}\frac{\operatorname{Pf}A}{\operatorname{Pf}C}
       F_{v/g,e,a}A^{-1}F_\chi^T\right]\\
&\qquad=-\left\langle
 (Q_\xi S_{\rm total})\chi(0)^T-Q_\xi\chi(0)^T
                  \right\rangle_{U,\,\text{coefficient of }\xi}.
                                                               \tag{7}
\end{aligned}
\]

The right side means the matrix whose four rows are the four
commuting-ghost coefficients; all four probe columns are present.
Equation (7) is checked with the same original action, bare mass,
thermal condition, source and signs on both sides. The full gauge
integral of the divergence vanishes by Haar integration by parts.
Its fixed-field value need not vanish. No gauge integral is
performed in this check.

For the finite method calculation the prescribed coupling formula
is evaluated exactly as `g^2=1/log(3)`, `beta=4 log(3)`. The full
fixed-field matrix in (7) is nonzero. A rational interval witness is
recorded for its first ghost/probe entry divided by `g`, using
`1<log(3)<2`. The latter follows from `2<e<3`: the exponential series
gives `e>2`, while `n!>=2^(n-1)` for `n>=2`, with strict inequality
for `n>=3`, gives `e<3`; then `e^2>4>3`. This pointwise witness is
not an integrated sign and is not a candidate-mass certificate.

## 4. Actual independent families after reuse

The executed comparison has the following exact counts.

| Quantity | Count and scope |
| --- | --- |
| Complete physical Majorana coordinates | 36; all integrated |
| Active original links / color derivatives | 5 / 15 |
| Original variation rows | 60; row-span rank 12 |
| Variation plus original-probe row-span rank | 16 |
| Differentiated-probe rows / rank | 60 / 12 |
| Combined variation, probe and differentiated-probe rank | 24 |
| Nonzero derivative-matrix pair occurrences | 132 across 15 actual derivatives |
| Distinct physical matrix pairs | 62 |
| Generated Wick summands before zero simplification | `132 x 16 x 3 = 6336` |
| Full four-spinor Wick matrix comparisons | 15, each `4 x 4` |
| Full source-response matrix comparisons | 15, each `4 x 4` |
| Independent vacuum Pfaffian derivatives | 15 |
| Independent bordered Pfaffian derivatives | 15, one extra entry per derivative |

The evaluation shares one complete covariance matrix and one
complete vacuum Pfaffian for all those derivatives. A suitable
factorization could supply both, but this reference checker
deliberately computes the covariance, Pfaffian and independent
complementary minors separately. No measured factorization-speed
improvement is claimed. The actual number of distinct cached minor
Pfaffians is recorded in the certificate.

The same actual cubic, Pfaffian and source-contact families occur
in the BV coefficient and in the direct Ward density response.
Their difference is exactly zero in rational arithmetic. The
rewriting does not remove the four-fermion family or its trace
contact. The complete cubic and source-contact matrices are both
nonzero in this fixture. Their full exact values are saved in
`actual_wilson_cubic_response_certificate.json`.

The separate comparison packet encloses its original fixed-field
`c_2` and response determinant using these same full probe
conventions. Those conditional values and their certified arithmetic
errors are a method check only. They supply no signed center for
the physical gauge integral. Exact equality of two evaluations
gives zero error between them; it does not give a lower bound for
the physical determinant or a small physical mass residual.

## 5. Verification and remaining gap

Run the read-only checker:

```
python3 -I -B blocking/verify_actual_wilson_cubic_response.py
```

It recomputes the complete calculation, compares the deterministic
receipt with the frozen certificate, and prints that receipt.
`--write` is reserved for initially generating the certificate.
This is one additional scientific method group; its internal
equalities and Pfaffian checks are not separately added to the
packet's group total.

The general BV–Ward proof and the exact local block preserve the
original admissible periods, `t=N/3`, both thermal arcs, both
independent gauge histories, full Pfaffian and all normalization
contacts. This small-volume calculation tests their coefficient
mechanics; it cannot replace the uniform step. No actual original
integrated numerator at an admissible mass, determinant exclusion
there, or asymptotically tuned family at `beta_N=4 log N` has been
obtained. The acceptance credit remains zero.
