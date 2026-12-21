# The two-loop flat vacuum gives a strict first-quartet mark margin

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap C14/C18. Li Botao, operator. OpenAI Codex `/root`,
21 December 2026. Input main
**8a8b0aa774f726caa18c8410b4aef04706801fa2**.

This note continues the bounded first-quartet mark of merged PR #714.  It
computes its one- and two-loop constant-background expectation in the
**original massless vacuum units**, and separates the two estimates still
needed to transfer that margin to the unrestricted interacting law.  The
vacuum determinant zero is retained.  No terminal source, inverse saturation
factor, soft probe or replacement gauge law is inserted.

## 1. The exact flat-vacuum mark

Use the Weyl coordinate of merged PR #696,
`0 <= theta <= pi`, with charged thermal resonance at `theta=0` and trivial
holonomy at `theta=pi`.  On the flat Cartan family the least charged quartet
has

\[
 v_N^{\rm fl}(\theta)=\sin^2{\theta\over2N},\qquad
 z_N^{\rm fl}(\theta)=2N\sin{\theta\over2N}.                    \tag{1}
\]

The response and the bounded mark of PR #714 become

\[
 r_N^{\rm fl}(\theta)=
 {1-v_N^{\rm fl}(\theta)\over
  1-v_N^{\rm fl}(\theta)+(z_N^{\rm fl}(\theta))^2},
 \qquad
 B_N^{\rm fl}(\theta)={4(r_N^{\rm fl}(\theta))^2
                         \over1+3r_N^{\rm fl}(\theta)}.          \tag{2}
\]

Thus `B_N^fl(0)=1`.  The mark is decreasing along the Weyl interval.  It
does not hide the resonance.

The two charged colors contribute the exact massless-vacuum zero
`sin^4(theta/2)`, as proved in PR #696.  The Weyl Haar density is
`cos^2(theta/2)`.  After the thermal vector--Majorana cancellation, PR #675
gives

\[
 W_1(\theta)={\pi^2\over12}-{\theta^2\over2}
                  +{\theta^3\over3\pi},
 \qquad W_1'(\theta)=-\theta\left(1-{\theta\over\pi}\right)\le0. \tag{3}
\]

For `0 <= c <= 1`, define the normalized constant-background vacuum
reference by

\[
 d\nu_{N,c}(\theta)=Z_{N,c}^{-1}
 \cos^2(\theta/2)\sin^4(\theta/2)
 e^{-cW_1(\theta)}d\theta.                                      \tag{4}
\]

The one-loop value is `c=1`.  PR #677 proves that the complete finite-colour
two-loop comparator has

\[
 c_N=1-{3\over4\pi^2\log N}>{35\over36},\qquad N\ge36.          \tag{5}
\]

Consequently (4) includes both one and two loops.  It is a comparator on the
flat family, not the unrestricted lattice law.

## 2. A uniform strict mean below one

Let `A=[pi/2,pi]`.  The factor `exp(-c W_1)` is increasing.  The elementary
one-dimensional covariance inequality therefore shows that this factor can
only increase the mass of `A` relative to the base density
`cos^2(theta/2) sin^4(theta/2)`.  Direct integration gives

\[
 \int_0^\pi\cos^2(\theta/2)\sin^4(\theta/2)d\theta={\pi\over16},
\]

\[
 \int_{\pi/2}^\pi\cos^2(\theta/2)\sin^4(\theta/2)d\theta
 ={1\over24}+{\pi\over32}.
\]

Hence, using `pi<10/3`,

\[
 \nu_{N,c}(A)\ge{4+3\pi\over6\pi}>{7\over10}.                 \tag{6}
\]

For `N>=36` and `theta in A`, the elementary inequality
`sin x >= x-x^3/6`, together with `31/10<pi`, `pi^2<10`, gives

\[
 z_N^{\rm fl}(\theta)
 \ge2N\sin{\pi\over4N}>{3\over2}.                              \tag{7}
\]

Since `1-v_N^fl <= 1`, equations (1)--(2) imply

\[
 r_N^{\rm fl}(\theta)\le{1\over1+(3/2)^2}={4\over13},
 \qquad B_N^{\rm fl}(\theta)\le{832\over4225}.                 \tag{8}
\]

Outside `A` use only `B_N^fl<=1`.  Equations (6)--(8) prove the uniform
one- and two-loop flat-vacuum bound

\[
 \boxed{
 \int B_N^{\rm fl}\,d\nu_{N,c}
 \le1-{7\over10}\left(1-{832\over4225}\right)
 ={18499\over42250}<{4\over9}.}                                \tag{9}
\]

Deterministic midpoint quadrature gives values between `0.12` and `0.13`
for the tested cutoffs and both `c=1` and `c=35/36`; these values are not
used in (9).  The strict margin is caused by the physical vacuum zero and
survives the favorable two-loop running.  It would be wrong to use the
terminal-top factor of PR #696 here: the two saturated charged quartets
multiply the vacuum weight by the inverse fourth power of their singular
value and cancel the zero.  PR #714 requires the original vacuum law, so (4)
is the relevant comparator.

## 3. Exact transfer to the unrestricted original-vacuum law

Write the original law as in PR #714,

\[
                         dP_0=Z_0^{-1}p_0d\mu_\beta .            \tag{10}
\]

Let `Theta_N` be the complete gauge-invariant holonomy coordinate under this
law and let its unnormalized pushforward be `mu_N`.  Suppose a lattice,
rough-field and higher-loop comparison proves, for one fixed `R<infinity`,
one positive number `a_N`, and every Borel set `E`,

\[
 e^{-R}a_N\nu_{N,c_N}(E)\le\mu_N(E)
 \le e^Ra_N\nu_{N,c_N}(E).                                     \tag{11}
\]

Normalization and (6) then give

\[
                         P_0\{\Theta_N\in A\}
 >{7\over10}e^{-2R}.                                           \tag{12}
\]

This holonomy statement alone does not control an accidental small overlap
quartet.  Let `z_1` be the actual least scaled height of PR #714 and set

\[
 \Delta_N=\bigl(z_N^{\rm fl}(\Theta_N)-z_1\bigr)_+,
 \qquad
 V_N=E_0[1_{\{\Theta_N\in A\}}\Delta_N^2].                    \tag{13}
\]

On `A`, equations (7) and (13) imply

\[
 \{\Theta_N\in A,z_1<1\}
 \subseteq\{\Theta_N\in A,\Delta_N>1/2\},
 \qquad
 P_0\{\Theta_N\in A,z_1<1\}\le4V_N.                          \tag{14}
\]

Whenever `z_1>=1`, the actual mark satisfies `r_1<=1/2` and `B_N<=2/5`.
Therefore the following unconditional implication holds under one power of
the physical vacuum measure:

\[
 \boxed{
 E_0B_N
 \le1-{21\over50}e^{-2R}+{12\over5}V_N.}                       \tag{15}
\]

In particular,

\[
 V_N\le {7\over80}e^{-2R}
 \quad\Longrightarrow\quad
 \boxed{E_0B_N\le1-{21\over100}e^{-2R}.}                       \tag{16}
\]

Thus (11) plus the fixed one-power displacement budget in (16) supplies the
previously open hypothesis (11) of PR #714, with an explicit margin.  The
comparison remainder must be bounded: an extensive clipped pressure error
makes `R` grow and destroys this conclusion.

## 4. Prediction form and the chiral input before blocking

The displacement budget is naturally compatible with the requested nested
prediction estimate.  Let two conditioning sigma algebras satisfy
`F subset G`, with the event `A` measurable in `F`, and define the two
conditional predictors of `Delta_N`.  Orthogonality of conditional
expectations gives the exact localized identity

\[
 \begin{aligned}
 V_N={}&E_0[1_A\operatorname{Var}(\Delta_N\mid G)]\\
 &+E_0[1_A\{E_0(\Delta_N\mid G)-E_0(\Delta_N\mid F)\}^2]\\
 &+E_0[1_A\{E_0(\Delta_N\mid F)\}^2].                          \tag{17}
 \end{aligned}
\]

The middle term is the variance of the conditional mean discarded when the
finer information is removed.  It is compulsory.  Equation (17) allows a
one-loop or two-loop calculation to pay separately the fine conditional
variance, the discarded-mean variance and the coarse predictor.

The overlap chiral and symplectic identities are used before blocking in two
places: they provide complete quartet multiplicity for `z_1`, and their
massless charged determinant gives the fourth-order zero in (4).  They do not
by themselves force the ordered lowest-height displacement to have zero
linear mean.  Degenerate level splitting and accidental kernels remain
possible.  The useful perturbative target is therefore the nonnegative
mean-square budget (13), not an unjustified first-order cancellation.  An
`O(g_N^2)` bound on all three terms of (17), with a bounded remainder, would
eventually satisfy (16) on the matched two-loop trajectory.

The `beta^{-3/50}` translated gain can pay a bounded coefficient in (17), but
only after the corresponding noncontact term is proved not to grow by the
required `beta^{3/50}` cyclic factor.  The anomaly-multiplet argument of the
two-loop chiral-budget note excludes that growth only for the identified local
protected insertion; it does not yet identify the multilocal ordered-height
predictor in (17).

## 5. Stress tests and scope

* **Thermal resonance:** `B_N^fl(0)=1`, but the original vacuum reference has
  the exact `sin^4(theta/2)` zero.  The top-law saturated sector does not.
* **Accidental kernels:** they make `Delta_N` large and are charged explicitly
  to `V_N`; holonomy comparison alone cannot hide them.
* **Charged saturation:** equation (9) is a vacuum-law statement.  It is not
  transferred to a source-saturated coefficient or terminal-top law.
* **Image multiplicities:** `z_1` is the complete base-overlap first quartet.
  Terminal source-image multiplicities are not represented by (13).

The new unconditional result within the constant-background vacuum reference
is the mean bound (9).  Equations
(15)--(17) are exact transfer implications.  The physical comparison (11)
and displacement estimate (16) are not proved.  Consequently this note does
not yet establish the interacting hypothesis of PR #714, the compensated
mean bound for `Q_N`, the complete-row event, source-normalization ratios,
C14--C18, coupled trajectory matching, or the interacting limit.  No gate,
ledger or score change is claimed.

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_vacuum_first_mark_two_loop_dec21.py
```

for exact arithmetic, deterministic quadrature, transfer stress tests and
the nested conditional identity.
