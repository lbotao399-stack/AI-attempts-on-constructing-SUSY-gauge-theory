# Complete first-block mass derivatives and the remaining connected response

Issue #305; adjoint overlap; bounded supplier for B08.5 and C15.
Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro, task agent
`/root/score_audit`. Input main:
`5a620493a0e5f4989ec6ce00855f7a285c111afc`.
The comparison input is [PR #340](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/340)
at `ce7c5bb3e4bae2d072b1083b7eec20d1a5a9166b`.

The [physical block](uv20_exact_blocking.md),
[complete-collar first-lift bound](donor334-first-lift-review.md), and
[first-lift local action](first_lift_local_action.md) now give uniform
mass derivatives through zero mass, a strictly positive first coarse scalar
body, and an exact connected-response formula at every source degree.
This removes first-step conditional inverse assumptions in PR #340. The
formula also identifies the gauge-cumulant sums still needed for a local
renormalized output. B08.5 is not completed by these results.

## 1. Actual normalization and all mass derivatives

Keep the original complete spinor and colour spaces and the original positive
Berezin exponent. The symbols below have their meanings in the cited physical
block and PR #340:

\[
D_m=m+(1-m)D,\qquad L_m=D_m+Q^\dagger Q,\qquad
G_m=L_m^{-1},\qquad D'_m=1-QG_mQ^\dagger.
\tag{1}
\]

Here \(Q\) is the actual width-three coisometry, and \(C\) denotes the original
charge matrix on whichever complete lattice occurs beside it. There are
\(12V\) fine and \(12V_c\) coarse Grassmann coordinates. The normalized kernel
in [the blocking proof, Section 2](uv20_exact_blocking.md#2-the-normalized-full-majorana-kernel-in-the-plus-convention)
gives exactly

\[
\rho_c^U(\chi;m)
=3^{-6V_c}\operatorname{Pf}(CL_m)
 \exp\!\left(\frac12\chi^T3C D'_m\chi\right).
\tag{2}
\]

The factor \(3^{-6V_c}\) is required: integration over all coarse fields gives
\(\operatorname{Pf}(CD_m)\). Equation (10) of PR #340 omits this factor.
Its omission does not alter a logarithmic mass derivative, but it does alter
the density, its scalar body and the partition identity. Equation (2) fixes
the normalization without changing a field or source.

The complete-collar theorem gives, for every admitted field and
\(0\le m\le1\),

\[
\operatorname{Re}L_m\ge\frac{1+155m}{156}\,1,
\qquad
\|G_m\|\le\frac{156}{1+155m}.
\tag{3}
\]

The half-normalized overlap circle gives
\(\|1-D\|\le1\). Differentiate \(L_mG_m=1\) repeatedly, with the full
operator order retained. For each integer \(k\ge1\),

\[
\begin{aligned}
\partial_m^kG_m
 &=(-1)^k k!\,G_m[(1-D)G_m]^k,\\
\partial_m^kD'_m
 &=(-1)^{k+1}k!\,QG_m[(1-D)G_m]^kQ^\dagger,\\
\partial_m^k\log\operatorname{Pf}(CL_m)
 &=\frac{(-1)^{k-1}(k-1)!}{2}
      \operatorname{Tr}[(G_m(1-D))^k].
\end{aligned}
\tag{4}
\]

For the last equality, first differentiate the finite Pfaffian identity.
Further differentiation produces \(k\) cyclically equal terms inside the
**full** trace; no commutation of \(G_m\) with \(D\) is assumed. The bounds are

\[
\begin{aligned}
\|\partial_m^kD'_m\|
 &\le k!\left(\frac{156}{1+155m}\right)^{k+1},\\
\left|\partial_m^k\log\operatorname{Pf}(CL_m)\right|
 &\le 6V(k-1)!\left(\frac{156}{1+155m}\right)^k.
\end{aligned}
\tag{5}
\]

In particular, the Schur mass kernel has norm at most \(24336\) at zero mass;
the scalar mass response per fine site is bounded by \(936\).
All these statements hold on the full original collar, including fine
configurations with physical zero modes. The first lift has no singular
\(L_0\) on this domain. Those physical zero modes remain in \(D'_0\).

The resolvent is also analytic for
\( |z-m|<(1+155m)/156\). Indeed the exact series is

\[
G_z=G_m\sum_{k=0}^{\infty}[-(z-m)(1-D)G_m]^k.
\tag{6}
\]

This is a mass expansion of the complete operator. It removes no mode.

## 2. Local mass densities, including marked links

Use the same \(h,q',\eta,\rho\) and ordered polynomial pieces as
[the first-lift local-action proof](first_lift_local_action.md). Decrease
\(\eta>0\), if needed, so that \(q'e^{2\eta}<1\), and shrink its complex link
tube so that both continued coisometries have norm at most two. Its weighted
sum of inverse pieces is at most \([2(1-\rho)]^{-1}\). The original Wilson-sign
series, with \(\|H\|\le8\), gives the following weighted sum for \(1-D\):

\[
\frac12+\frac{4e^\eta}{7}
 \sum_{n=0}^{\infty}\frac{\binom{2n}{n}}{4^n}
       (q'e^{2\eta})^n
=\frac12+\frac{4e^\eta}{7\sqrt{1-q'e^{2\eta}}}.
\tag{7}
\]

The weight of each polynomial piece is the exponential of its assigned
fine path length, exactly as in that proof. Products multiply these weighted
bounds. The two actual coisometries add at most sixteen fine links.
Consequently, for two coarse roots \(3X,3Y\), every integer \(k\ge1\) obeys

\[
\|[\partial_m^kD'_m]_{XY}\|
\le
\frac{4k!\,e^{16\eta-\eta\operatorname{dist}(3X,3Y)}}
     {[2(1-\rho)]^{k+1}}
\left[\frac12+\frac{4e^\eta}{7\sqrt{1-q'e^{2\eta}}}\right]^k.
\tag{8}
\]

All spinor and colour indices stay inside this operator bound. A list of
\(l\) marked link derivatives multiplies the right side by
\(l!(2/h)^l\), and replaces the endpoint distance by the shortest walk through
all marked links. Products of shorter assigned length have zero marked
derivative; Cauchy's bound applies to the remaining complex tail. Thus the
same locality holds for every fixed mixed mass/link derivative.

The exact scalar response in (4) has the gauge-invariant site decomposition

\[
\partial_m^k\log\operatorname{Pf}(CL_m)
=\frac{(-1)^{k-1}(k-1)!}{2}
 \sum_x\operatorname{tr}_x[(G_m(1-D))^k]_{xx}.
\tag{9}
\]

The trace \(\operatorname{tr}_x\) is over the twelve complete spinor/colour
coordinates at site \(x\). Its weighted local bound is

\[
6(k-1)!
\left[
 \frac{\frac12+\frac{4e^\eta}{7\sqrt{1-q'e^{2\eta}}}}
      {2(1-\rho)}
\right]^k.
\tag{10}
\]

Truncating its assigned closed paths at length \(R\) costs at most (10)
times \(e^{-\eta R}\). Marked-link derivatives have the corresponding
closed-walk bound. Equation (9) is a local representative of the **total**
mass response. Cyclicity of a full trace is not asserted for an individual
site trace of \(\partial_m\log L_m\).

## 3. Positive scalar body and complete polynomial bounds

The orientation and (3) make \(\operatorname{Pf}(CL_m)>0\). Every singular
value of \(L_m\) is at least \((1+155m)/156\), while \(\|L_m\|\le2\).
For every fixed coarse gauge fiber the exact scalar body therefore satisfies

\[
\begin{aligned}
&3^{-6V_c}\left(\frac{1+155m}{156}\right)^{6V}
 \int_{\mathrm{fiber}}dU_{\mathrm{free}}\prod_pW_\beta(U_p)\\
&\qquad\le\rho_c(0;m)
\le3^{-6V_c}2^{6V}
 \int_{\mathrm{fiber}}dU_{\mathrm{free}}\prod_pW_\beta(U_p).
\end{aligned}
\tag{11}
\]

It is strictly positive on every fiber of positive gauge mass, through
\(m=0\). Both sides vanish on a physically empty fiber. This is the first
coarse scalar body, not the original vacuum partition function.

For later formulas, an expectation with subscript \(m,\mathrm{fiber}\) means
the probability law with density
\(\prod_pW_\beta\operatorname{Pf}(CL_m)\) divided by its own complete fiber
integral. This is precisely the law obtained by dividing (2) by (11).
Then

\[
\frac{\rho_c(\chi;m)}{\rho_c(0;m)}
=\left\langle
 \exp\!\left(\frac12\chi^T3CD'_m\chi\right)
 \right\rangle_{m,\mathrm{fiber}}.
\tag{12}
\]

The first-lift theorem gives \(\|D'_m\|\le1/2\). Consequently every
coefficient on an orthonormal ordered \(2j\)-frame is bounded by
\((3/2)^j\), at every allowed \(j\), without a factorial or a volume factor.
This follows from the Pfaffian squared being the determinant of the
restricted skew matrix; probability integration preserves the inequality.

The derivative of this same coefficient is bounded by

\[
\frac{73008j}{(1+155m)^2}\left(\frac32\right)^{j-1}
+\frac{1872V}{1+155m}\left(\frac32\right)^j.
\tag{13}
\]

For the first term, the differential of a \(2j\)-dimensional Pfaffian has
absolute value at most \(j\|\partial_m(3CD'_m)\|\|3CD'_m\|^{j-1}\).
One proof uses unitary skew congruence: each of its \(j\) differentiated
two-coordinate factors is at most the perturbation norm and each remaining
factor is at most the original norm. This is an inequality for the full
Pfaffian, without reducing the physical fields. The second term is the
covariance with \(\operatorname{Tr}[G_m(1-D)]/2\); its absolute value is at
most twice the product of the bounds in (5) and (12). Its explicit volume
factor is not removed by the first-lift estimate.

## 4. Exact connected response at every even source degree

Here a connected bracket is the finite joint cumulant under the probability
law just specified. Explicitly, for even arguments it is the sum over all
partitions \(\pi\) of their labels of
\((-1)^{|\pi|-1}(|\pi|-1)!\) times the product of the expectations of the
arguments in each block. Even Grassmann arguments commute; their original
spinor ordering remains inside each argument.

The finite logarithm of (12) terminates after degree \(12V_c\).
Differentiating that exact polynomial gives

\[
\begin{aligned}
\partial_m\log\frac{\rho_c(\chi;m)}{\rho_c(0;m)}
={}&\sum_{j=1}^{6V_c}\frac1{(j-1)!}
 \left\langle
 \frac12\chi^T3C QG_m(1-D)G_mQ^\dagger\chi;
 \underbrace{\frac12\chi^T3CD'_m\chi;\ldots;
             \frac12\chi^T3CD'_m\chi}_{j-1}
 \right\rangle^{\mathrm{conn}}_{m,\mathrm{fiber}}\\
&+\sum_{j=1}^{6V_c}\frac1{j!}\sum_x
 \left\langle
 \frac12\operatorname{tr}_x[G_m(1-D)]_{xx};
 \underbrace{\frac12\chi^T3CD'_m\chi;\ldots;
             \frac12\chi^T3CD'_m\chi}_{j}
 \right\rangle^{\mathrm{conn}}_{m,\mathrm{fiber}}.
\end{aligned}
\tag{14}
\]

The missing degree-zero term for \(\partial_m\log\rho_c\) is exactly
\(\langle\operatorname{Tr}[G_m(1-D)]/2\rangle_{m,\mathrm{fiber}}\).
The first line of (14) differentiates the Schur kernel. The second line
differentiates the **physical fine Pfaffian in the gauge probability**.
It contains the full scalar-measure response; replacing it by a fixed gauge
average loses a term already at degree two. The covariance identity at
degree two and the higher connected terms include every induced even degree.
No Gaussian closure of the gauge-integrated density is used.

Formula (14) follows by differentiating
\(\log\langle e^{\chi^T3CD'_m\chi/2}\rangle_{m,\mathrm{fiber}}\).
Differentiating a joint cumulant differentiates each argument and adds its
joint cumulant with the score \(\operatorname{Tr}[G_m(1-D)]/2\).
The centered part of that score is supplied by differentiating the original
fiber denominator. This proves the displayed formula, including its signs
and coefficients. An arbitrary source row or current that itself depends on
\(m\) has its explicit derivative added before this operation. The exact
kernel contact covariance remains \(-C^{-1}/3\); it has zero scalar-mass
derivative and has not been subtracted from the physical density.

The second line displays the remaining connected response in the original
physical units. At quadratic degree, one sufficient conditional estimate is

\[
\sup_{\substack{N,m\text{ on the critical domain}\\
                 \text{fibers of positive gauge weight}}}
\sum_x
\left|
 \operatorname{Cov}_{m,\mathrm{fiber}}\!\left(
 [3CD'_m]_{Xa,Yb},
 \frac12\operatorname{tr}_x[G_m(1-D)]_{xx}
 \right)
\right|<\infty
\tag{15}
\]

after the prescribed physical row factors and the chosen spatially weighted
source norm are applied. This conditional supremum is stronger than bounding
the corresponding quantity after the original coarse-gauge integration;
B08.5 does not require the stronger version when the latter supplies its
stated physical bounds. The indices \(a,b\) retain the full spinor/colour
labels. At degree \(2j\), the exact expression to control is the corresponding
degree of the second line of (14); its \(\sum_x\) remains inside the absolute
summability requirement. The connected spatial sums in the first line must
likewise obey the same physical norm. Uniform bounds for these two complete
expressions, with the physical normalization supplied separately, are
sufficient for the mass-insertion response. Uniform bounds on each
unaveraged kernel and local density in (8)–(10) alone do not prove (15).

At fixed physical output coupling, PR #340's unchanged derivative is
\(\partial_m-(\partial_m\beta_0/\partial_\beta\beta_0)\partial_\beta\).
In (14) its gauge derivative adds the joint cumulant with the full original
insertion \(\frac12\sum_p\operatorname{Tr}U_p\), with exactly that coefficient.
All source-row derivatives and current contacts remain. The factor converting
to the original physical Ward mass is still
\(a/(\partial_m\mathfrak m|_{\beta_0})\); no nonzero uniform denominator for
this factor is inferred here.

## 5. An actual thermal obstruction to replacing the original denominator

The problem is present on the original admitted fields. Take the flat
resonant holonomy \(U_\alpha\) with \(\alpha=-\tau\), where
\(\tau=(0,0,0,\pi)\), as in
[the full thermal-flat source calculation](thermal_flat_terminal_source.md).
The two charged adjoint colours have covariant momentum zero, and the four
spin components of each colour give eight exact massless zero modes. All
plaquettes are identity, so the gauge weight is positive. The original tree
average maps these eight covariantly constant modes isometrically, because
each normalized geometric sum at zero momentum is one.

For \(m>0\), the determinant identity gives

\[
\frac{\rho_c^U(0;m)}{\operatorname{Pf}(CD_m)}
=3^{-6V_c}\left|\det(1+QD_m^{-1}Q^\dagger)\right|^{1/2}.
\tag{16}
\]

On the eight retained images the matrix in (16) has eigenvalue \(1+1/m\).
The orthogonal complement is invariant: coisometry is isometric on these
fine zero modes, and normality of \(D_m\) preserves their complement.
Furthermore \(\operatorname{Re}D_m^{-1}\ge1\), so every singular value on
the remaining coarse space is at least two. Thus the complete physical
ratio obeys the exact lower bound

\[
\frac{\rho_c^U(0;m)}{\operatorname{Pf}(CD_m)}
\ge 3^{-6V_c}2^{6V_c-4}(1+1/m)^4.
\tag{17}
\]

The first lift still satisfies (3) through zero mass and has the positive
scalar body (11), whereas the original vacuum density at \(m=0\) vanishes.
The scalar body is exactly the coefficient obtained by inserting the full
ordered coarse top word before integrating \(\chi\). Consequently a bound
relative to that body cannot replace the original vacuum normalization.
No fields or modes were removed in (16)–(17); the invariant-space observation
only factors an exact full determinant. This does not prove divergence of
the gauge-integrated physical ratio. The probability of resonant and
near-resonant fields is precisely part of the missing physical-source
estimate.

## Scope and verification

Proved here: (2)–(14) and (16)–(17), on their displayed first-step domains and
with the physical output-coupling derivative restricted to its stated
differentiable domain. The sufficient bound (15) is open. The proved formulas
give the exact mass-response supplier for the full first
non-Gaussian coarse polynomial, quantitative fixed-field locality, positive
scalar-body normalization, and an actual-field obstruction to a denominator
substitution.

Not proved: the connected spatial sums in (14)–(15), their bounds at changing
resolution, original terminal/vacuum comparison, Ward-mass transversality,
or identification of the complete continuum local output. These are why
the original B08.5 acceptance remains open. This note requests no score
change and changes no criterion.

`check_local_mass_full_output.py` separately checks the mass derivatives,
the physical kernel normalization, complete finite coarse polynomials, and
the connected-response identity in exact rational full-spinor algebraic
fixtures. These fixtures are finite identities, not fluctuating SU(2) gauge
integrals and not proofs of the analytic uniformity statements above.

Actual replay:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_local_mass_full_output.py
```

It passed eight full matrix mass-derivative equalities, eight scalar
log-Pfaffian derivative equalities, 768 complete kernel coefficient slots,
512 connected-response coefficient slots, and twelve partition/normalization
equalities. The covariance contribution and a connected four-source mass
coefficient are nonzero in both rational two-fiber fixtures. The checker
also finds the exact factor 81 caused by dropping \(3^{-4}\) in its
eight-coordinate coarse fixture. These counts state exactly the finite
comparisons made; they are not additional analytic proof gates.
