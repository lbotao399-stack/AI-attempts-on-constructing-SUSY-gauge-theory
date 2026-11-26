# Relative complete Gaussian response for the original Ward determinants

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_direct_ward`.
The all-period thermal Gram estimates are a separate theorem by the
coordinating `/root` agent, with the forest alias argument jointly
supplied. Root also observed that orthogonal replica sums preserve
the same Gram constants. Independent AI review is recorded separately.
Main: `96ed5dd0ef900f1f511f68ef41460427bc97c39f`.
Prior published packet: `0b83f55fcd615546352215349b2bf361a5dc6a58`.

**Result.** Normalized integration of the complete identity-reference
retained Gaussian is bounded at the already available retained radius
two, uniformly in volume. Its first and second bare-mass response
operators have norms at most \(9/8\) and \(201/32\). These constants
remain unchanged for any finite number of independent copies.
Consequently a complete relative source-factor comparison transfers
to both original current determinants and their mass/coupling jets
without a reference-vacuum volume loss or an inverse of an
interacting Wilson matrix.

This does not prove the interacting comparison itself. Section 8
states the precise source-factor error and marked error still needed.
The original PR75 condition RC fixes \(g_N^2=K_0/\log N\).
Its fixed-bare mass slope is the original obligation. The separately
requested fixed-output condition is PR75's explicitly distinguished
variant RC'; Section 6 retains its full coupling correction.

## 1. Full reference covariance and its exact scalar

Use every original retained spinor and color coordinate, the canonical
side-three forest average, temporal antiperiodicity and the original
signed mass interval. Write \(N\) for the original fine period,
\(3\mid N\), \(N\ge6\), and \(V_c=(N/3)^4\). The reference fine links
are all identity; the actual compact gauge density will remain in
the complete multiplying polynomial.

The existing operators are

\[
 L=D_W(1,m)+Q^\dagger Q,\qquad G=L^{-1},\qquad
 D_{\rm ref}=3(I-QGQ^\dagger),\qquad |m|\le1/2592.
 \tag{1}
\]

The companion
[thermal Gram theorem](../free_gram/thermal_gram_bounds.md)
proves the exact inverse identity

\[
 D_{\rm ref}^{-1}
 =\frac13\bigl(I+QD_W(1,m)^{-1}Q^\dagger\bigr).
 \tag{2}
\]

Only the explicitly evaluated identity-reference inverse occurs.
No \(D_W(U,m)^{-1}\) on an interacting gauge configuration is used.

For clarity, a matrix has Gram constant at most \(a\) when its
entries are inner products of two full vector families, each with
squared norm at most \(a\). The companion theorem includes every
thermal momentum and all 81 aliases and gives, for the full skew
covariance \(D_{\rm ref}^{-1}C_c^{-1}\),

\[
 \begin{aligned}
 \operatorname{Gram}(D_{\rm ref}^{-1}C_c^{-1})
 &\le\frac13+\sqrt{\frac{2430}{2591}}<\frac43,\\
 \operatorname{Gram}(\partial_mD_{\rm ref}^{-1}C_c^{-1})
 &\le\frac{7290}{2591}<3,\\
 \operatorname{Gram}(\partial_m^2D_{\rm ref}^{-1}C_c^{-1})
 &\le\frac{153}{16}
       \left(\frac{2592}{2591}\right)^{3/2}<10.
 \end{aligned}
 \tag{3}
\]

Its proof uses
\[
 \sum_\mu\sin^2p_\mu+
 \left(m+\sum_\mu(1-\cos p_\mu)\right)^2
 \ge\frac{2591}{2592}\,4\sum_\mu\sin^2(p_\mu/2),
\]
the exact alias sum of
\(81^{-1}\prod_\mu(1+2\cos p_\mu)^2\), and finite thermal
Laplacian sums. Thus (3) is not a bound inferred from finitely many
numerical lattices.

Let \(\mathcal G_m\) denote normalized integration of this complete
reference Gaussian:

\[
 \mathcal G_m(P)=
 \frac{\displaystyle\int d_C\chi\,
                 e^{-\chi^TC_cD_{\rm ref}\chi/2}P(\chi,\eta)}
      {\displaystyle
          \operatorname{Pf}(C_cD_{\rm ref})/\operatorname{Pf}C_c}.
 \tag{4}
\]

The reference denominator is nonzero on the whole real interval.
Indeed the full free thermal symbol in (3) is nonsingular, the
lifted operator is invertible, and (2) implies retained
invertibility. Its orientation is fixed by continuation from
positive mass. This is a reference denominator; it is not the
physical interacting partition.

The old kernel scalar remains exact:

\[
 Z_{\rm ref}
 =3^{-6V_c}\frac{\operatorname{Pf}(C_cD_{\rm ref})}
                    {\operatorname{Pf}C_c}.
 \tag{5}
\]

It can be small with volume. The estimates below divide by it
algebraically before estimating complete coefficients.

## 2. Gaussian integration at the existing radius two

For an ordered retained monomial of degree \(2k\), (4) is its
complete covariance Pfaffian. Gram's determinant inequality gives

\[
 |\operatorname{Pf}(D_{\rm ref}^{-1}C_c^{-1})_I|
 \le(4/3)^k.
 \tag{6}
\]

All fields occur in the Gaussian; the minor in (6) only reads the
specified insertion coefficient. Odd retained degrees have zero
Gaussian expectation. The complete canonical coefficient norm at
retained radius two weights this monomial by \(2^{2k}=4^k\).
Consequently, for the entire source polynomial,

\[
 \boxed{\|\mathcal G_m(P)\|_\rho\le\|P\|_{2,\rho}.}
 \tag{7}
\]

The coefficients of \(P\) can themselves take values in the
complete absolute power-series algebra of existing commuting
marks. Such marks pass unchanged through this linear estimate.

In particular the normalized map in (7) has no factor
\(q^{6V_c}\), \(3^{6V_c}\), or inverse reference-vacuum absolute
value on its right side. This differs from an unnormalized
terminal bound: the exact reference Pfaffian is already divided
out in (4), with no omitted retained generators or source contacts.

## 3. All-degree first and second mass responses

The following use of complex markers is a finite polynomial
coefficient proof. The marker is **not** an assumed uniform
complex physical-mass disk.

For the skew covariance in (4), add its first mass derivative
times a temporary complex scalar \(s\). Orthogonal direct sums
of its two Gram representations give a Gram constant at most

\[
 \frac43+3|s|.
 \tag{8}
\]

Thus on \(|s|\le8/9\) the corresponding complete Gaussian moment
functional, defined by every covariance Pfaffian, still has norm
at most one from retained radius two to the original-source
algebra. It is a terminating polynomial in \(s\). Its derivative
at zero agrees exactly with the derivative of \(\mathcal G_m\)
when the polynomial insertion is held fixed. Cauchy's coefficient
formula gives

\[
 \boxed{\|\partial_m\mathcal G_m\|_{2,\rho\to\rho}
                         \le\frac98.}
 \tag{9}
\]

For the second derivative, the exact chain rule for a Pfaffian
polynomial separates a single covariance second derivative and
two covariance first derivatives. For the first term the affine
Gram bound is \(4/3+10|s|\), allowing \(|s|\le4/15\).
For the second term use the second derivative on the disk in (8).
Therefore

\[
 \boxed{\|\partial_m^2\mathcal G_m\|_{2,\rho\to\rho}
 \le\frac{15}{4}+2\left(\frac98\right)^2
 =\frac{201}{32}.}
 \tag{10}
\]

This reasoning does not divide by any selected minor; it remains
valid when that minor vanishes. An independent direct first-jet
check differentiates the complete Pfaffian once and gives the
slightly weaker \(3/2\) constant. The affine argument in (8)
avoids that pair-count overestimate.

The same constants hold for the simultaneous Gaussian moment
map on **any finite number of independent copies**. Each row
lives in one orthogonal copy, so the direct-sum covariance,
first derivative and second derivative have the same row Gram
bounds (3). This proof does not multiply (9) by the number
of copies.

The exact full product rules for a parameter-dependent complete
polynomial are consequently

\[
 \begin{aligned}
 \|\partial_m\mathcal G_m(P)\|_\rho
 &\le\|P_m\|_{2,\rho}+\frac98\|P\|_{2,\rho},\\
 \|\partial_m^2\mathcal G_m(P)\|_\rho
 &\le\|P_{mm}\|_{2,\rho}
       +\frac94\|P_m\|_{2,\rho}
       +\frac{201}{32}\|P\|_{2,\rho},\\
 \|\partial_\beta^p\partial_m\mathcal G_m(P)\|_\rho
 &\le\|P_{\beta^pm}\|_{2,\rho}
       +\frac98\|P_{\beta^p}\|_{2,\rho}
 \qquad(p\ge0).
 \end{aligned}
 \tag{11}
\]

At identity reference the covariance has no bare-coupling
dependence. Every coupling derivative in (11) therefore remains
in the exact polynomial \(P\); none is set to zero.

## 4. Exact physical density factorization and moving-reference contacts

Let \(\rho(\chi,\eta)\) be the exact blocked density, with the
original coarse Haar variables either kept conditional or all
integrated. Its positive source-empty body is
\(H_{\rm body}=3^{-6V_c}H_{\rm lift}\). In the fully physical
case, the integral includes every coarse gauge field and the
original normalized kernels. Define the complete multiplying
polynomial by the exact equality

\[
 \rho(\chi,\eta)
 =H_{\rm body}\,
       e^{-\chi^TC_cD_{\rm ref}\chi/2}P(\chi,\eta).
 \tag{12}
\]

Equivalently, multiply the original density by the full inverse
Grassmann exponential and divide by its positive lifted body.
The inverse exponential terminates, and every retained and
original source coefficient is retained. Equation (12) is an
identity for the actual density, not an assertion that it is
close to the reference.

Complete saturation gives

\[
 \boxed{\mathcal Z(\eta)
   =H_{\rm lift}Z_{\rm ref}\,\mathcal G_m(P)(\eta).}
 \tag{13}
\]

Thus all original raw current coefficients have the same exact
factor \(H_{\rm lift}Z_{\rm ref}\). The original physical
partition is obtained from (13) at zero original source, but
no quantitative lower bound on
\(\mathcal G_m(P)(0)\) is needed for the two-current ratio.

The mass-dependent reference cannot be moved without a contact.
Differentiating (12) gives the exact complete polynomial identity

\[
 P_m=
 \frac12\chi^TC_cD_{{\rm ref},m}\chi\,P
 +\frac{e^{\chi^TC_cD_{\rm ref}\chi/2}}{H_{\rm body}}
       \left(\rho_m-\frac{(H_{\rm body})_m}{H_{\rm body}}\rho\right).
 \tag{14}
\]

The beta derivative has the same full body subtraction but no
derivative of \(D_{\rm ref}\). All mixed and repeated derivatives
are the full Leibniz derivatives of (14), including derivatives
of every original source map, kernel normalizer and source
contact when those appear in the chosen representation.

At the admitted identity coarse center, PR173 expresses the
body-normalized density with its reference quadratic frozen at
the real mass center. Write \(R\) for its complete nonempty
logarithm, using exactly its own source algebra. The logarithm
of the moving-reference \(P\) in (12), differentiated at that
center, is exactly

\[
 (\log P)_m
   =R_m-\partial_m
        \left[-\frac12\chi^TC_cD_{\rm ref}\chi\right].
 \tag{15}
\]

This identifies the mass-response residual after the free
quadratic has been accounted for by (9). Omitting either term
would change the original response. A small bound for the
difference in (15) is an additional estimate; the two terms
cannot be declared to cancel without evaluating that difference.

The positive lifted-body derivative in (14) is the actual
normalized body subtraction. It does not involve a physical
Pfaffian reciprocal at a kernel configuration.

## 5. The original determinant as a complete two-copy source coefficient

Use the original four-component tags for the three sinks
\(\chi,\partial_0^cT_0,\partial_0^cS_0\) and the full probe
\(\chi(0)\). Their sixteen Grassmann source labels remain
independent. Give them a common positive source radius \(\rho\).
Any additional original labels and their radii are also retained.

The six linear readouts are exactly the original
\(\ell_1=\operatorname{tr}(C\,\cdot)\) and
\(\ell_2=\operatorname{tr}(C\gamma_0\,\cdot)\) applied to the
appropriate source-pair coefficient. Sources are placed on the
left; hence the coefficient of a sink tag followed by a probe
tag is the **negative** of the ordered two-current expectation.
The readout includes this inherited sign.

Since both charge contraction matrices are unitary and the
complete coefficient norm sums every spinor coefficient,

\[
 \|\ell_i\hbox{ applied to the original pair coefficient}\|
                         \le\rho^{-2}.
 \tag{16}
\]

Take two independent, fully retained copies of the same source
polynomial. Symmetrize the original denominator readout as

\[
 \frac12\left[
  \ell_{c_1}\otimes\ell_{\tau_2}
 +\ell_{\tau_2}\otimes\ell_{c_1}
 -\ell_{c_2}\otimes\ell_{\tau_1}
 -\ell_{\tau_1}\otimes\ell_{c_2}\right].
 \tag{17}
\]

On \(P\otimes P\), after the full two-copy Gaussian map, this is
exactly \(c_1\tau_2-c_2\tau_1\) in the common units of (13).
The numerator uses \(s_2,\tau_1\) and \(s_1,\tau_2\) with their
original signs. The two source-type orientations in (17) have
disjoint label supports. Inside each orientation its coefficient
is one half of a difference of two products of unitary matrix
entries, of absolute value at most one. Thus both determinant
readouts have operator norm at most

\[
 \rho^{-4}.
 \tag{18}
\]

This construction is an exact product of complete integrals.
Each copy contains all modes and contacts; it does not replace
the interacting one-copy law by a Gaussian.

Now suppose \(P_0\) is a declared complete comparison polynomial,
with the same source dictionary and common scalar convention.
Let \(E=P-P_0\). At a point of the stated real mass interval,
suppose the full coefficient bounds are

\[
 \|P\|\le A,\quad \|P_0\|\le A_0,\quad \|E\|\le e.
 \tag{19}
\]

The norms in (19) are the entire retained/source norms
\(\|\cdot\|_{2,\rho}\), not a selected degree.
The exact tensor identity is

\[
 P\otimes P-P_0\otimes P_0=E\otimes P+P_0\otimes E.
\]

Applying (7) and (18) gives, for either original determinant,

\[
 \boxed{|{\rm determinant}(P)-{\rm determinant}(P_0)|
                       \le\rho^{-4}(A+A_0)e.}
 \tag{20}
\]

The first-mass Gaussian price remains \(9/8\) on these two
copies, by Section 3; there is no factor of two from a
separate bound on each covariance copy.

## 6. Relative marked comparison, including the fixed-output variant

For the original condition RC, take the direction to be
\(\partial_m\) at fixed bare beta. For variant RC', the required
direction, only when the actual output coordinate and its
nonzero derivative are supplied on the same domain, is

\[
 \partial_m-\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
                          \partial_\beta.
 \tag{21}
\]

Write this direction explicitly as in (21) in the following
norms, or use \(\partial_m\) for RC. Suppose, in addition to
(19), that the complete marked errors and factors have bounds

\[
 \left\|E_m-\frac{\partial_m\beta_0}{\partial_\beta\beta_0}E_\beta\right\|
 \le e_1,\qquad
 \left\|P_m-\frac{\partial_m\beta_0}{\partial_\beta\beta_0}P_\beta\right\|
 \le A_1,\qquad
 \left\|(P_0)_m-\frac{\partial_m\beta_0}{\partial_\beta\beta_0}(P_0)_\beta\right\|
 \le A_{0,1}.
 \tag{22}
\]

Then the exact product rule and (9) give the quantitative
relative determinant-response comparison

\[
 \boxed{\begin{aligned}
 &\left|
 \left(\partial_m-
       \frac{\partial_m\beta_0}{\partial_\beta\beta_0}\partial_\beta\right)
 [\,{\rm determinant}(P)-{\rm determinant}(P_0)\,]\right|\\
 &\quad\le\rho^{-4}\left[
      \frac98(A+A_0)e
       +(A+A_0)e_1+(A_1+A_{0,1})e\right].
 \end{aligned}}
 \tag{23}
\]

The ratio \(\partial_m\beta_0/\partial_\beta\beta_0\) is the
actual one. No diagonal gain or mixed response is inferred
from the reference covariance's independence of beta.

For an arbitrary complete two-copy insertion \(T\), the same
theorem supplies all bare mixed jets needed before forming
the original Wronskian:

\[
 \begin{aligned}
 \|\partial_\beta\partial_m\mathcal G_m^{\otimes2}(T)\|
 &\le\|T_{\beta m}\|+\frac98\|T_\beta\|,\\
 \|\partial_m^2\mathcal G_m^{\otimes2}(T)\|
 &\le\|T_{mm}\|+\frac94\|T_m\|
                     +\frac{201}{32}\|T\|.
 \end{aligned}
 \tag{24}
\]

For \(T=P\otimes P-P_0\otimes P_0\), every first and mixed
source-factor derivative is kept in these formulas.
A second derivative along (21) also differentiates its
coefficient:
\[
 \begin{aligned}
 &\left(\partial_m-
       \frac{\partial_m\beta_0}{\partial_\beta\beta_0}\partial_\beta\right)^2f\\
 &=f_{mm}
   -2\frac{\partial_m\beta_0}{\partial_\beta\beta_0}f_{m\beta}
   +\left(\frac{\partial_m\beta_0}{\partial_\beta\beta_0}\right)^2f_{\beta\beta}\\
 &\quad-
 \left(\partial_m-
       \frac{\partial_m\beta_0}{\partial_\beta\beta_0}\partial_\beta\right)
 \left(\frac{\partial_m\beta_0}{\partial_\beta\beta_0}\right)f_\beta .
 \end{aligned}
 \tag{25}
\]

The scalar factor \(H_{\rm lift}Z_{\rm ref}\) in (13) multiplies
every original current. It therefore cancels from the mass
quotient and from its exact derivative Wronskian, including
its mass and coupling derivatives. This already known algebra
is used here only to identify the normalization of (20)--(24);
the new input is the uniform complete Gaussian response
operator that supplies these inequalities.

## 7. An actual finite-volume conditional canonical-source theorem

There is a direct specialization to the already proved PR173
first law, not an abstract error assumption. Keep its identity
coarse center, its real mass center, its already admitted
original source map and radii, and its complete joint
mass/coarse radii. The curvature-dependent Ward tags of
Section 5 are covered by this specialization only if their
complete source-map and rooted prices fit that same proved
domain. Their absolute Ruelle moments do not by themselves
prove that additional connected source admission. Freeze the
external Gaussian at that real center exactly as PR173 does.
Its complete nonempty logarithm obeys

\[
 \|R\|_{2,\rho,r_m,\sigma_{\rm coarse}}\le bV_c/2.
 \tag{26}
\]

Suppose the explicit finite-volume condition
\(bV_c/2<\log2\) holds. Applying the fixed reference map (7)
to the entire series gives

\[
 \|\mathcal G_m(e^R)-1\|_{\rho,r_m,\sigma_{\rm coarse}}
                     \le e^{bV_c/2}-1<1.
 \tag{27}
\]

The source-empty coefficient of this series is therefore
nonzero on the same joint polydisc. At the real center it is
strictly positive, so the actual fully saturated conditional
partition, with both original scalar factors in (13), is
strictly positive there, with the explicit relative floor
\[
 \frac{\mathcal Z_{\rm conditional}(0)}{H_{\rm lift}Z_{\rm ref}}
                     \ge 2-e^{bV_c/2}>0.
\]

There is a sharper normalization estimate than treating the
vacuum and source errors independently:

\[
 \boxed{\displaystyle
 \left\|
 \frac{\mathcal Z_{\rm conditional}(\eta;m+\delta,a)}
      {\mathcal Z_{\rm conditional}(0;m+\delta,a)}-1
 \right\|_{\rho,r_m,\sigma_{\rm coarse}}
                        \le e^{bV_c/2}-1.}
 \tag{28}
\]

To prove (28), let \(u\) be the complete commuting-series norm
of the source-empty coefficient of \(\mathcal G_m(e^R)-1\).
The entire nonempty-source coefficient norm is at most
\(e^{bV_c/2}-1-u\), because the norm sums disjoint canonical
coefficients. The inverse of the source-empty series has
norm at most \((1-u)^{-1}\). Their product is at most
\[
 \frac{e^{bV_c/2}-1-u}{1-u}\le e^{bV_c/2}-1,
 \qquad 0\le u\le e^{bV_c/2}-1<1.
\]
Every source coefficient remains in the normalized series.
This proves (28) without a separate bound that amplifies
the source error by an unrelated vacuum error.

In particular every center derivative of the full normalized
nonempty-source series is bounded by
\(n!\,\alpha!\,r_m^{-n}\sigma_{\rm coarse}^{-|\alpha|}
(e^{bV_c/2}-1)\). The statement includes all source degrees,
all mass orders and all coarse orders on that finite-volume
domain. It is a consequence of the frozen-reference map and
the actual joint expansion, not a continuation of the moving
reference covariance through its poles.

This is conditional on the admitted coarse domain and on the
displayed volume inequality. It is not a uniform theorem
along arbitrarily growing volumes, does not cover the full
coarse Haar integral, and gives no lower bound for the
original current determinant. All the original one-copy
coupling, curvature, mass and source hypotheses must hold
simultaneously. Selecting a different \(b\) to enlarge the
finite-volume range changes the admitted coupling and
coarse/source radii through that construction; it does not
by itself admit the prescribed \(g_N^2=K_0/\log N\).
The physical partition
estimate is a consequence here; it is not imposed as an
additional prerequisite for the original Ward ratio.

## 8. What remains, and why the one-copy bound alone does not settle it

Equations (20) and (23) are useful once the complete source
comparison in (19), (22) is proved at the **signal scale** of
the original current determinants. A verified reference
denominator margin larger than (20), together with the
corresponding numerator and marked margins, then transfers
to the actual original mass condition. No independent
physical partition-function lower-bound condition is added.

The existing one-copy theorem supplies a complete rooted
nonempty-logarithm bound at radius two. Summing it globally
gives \(bV_c/2\), so it supplies at most
\(\|P\|\le e^{bV_c/2}\) at a real identity center.
This is not a small bound for \(P-P_0\), nor a bound at the
scale of a widely separated physical current determinant.
The exact residual (15) and its coupling marks need their
own interacting connected comparison. A connected treatment
must cancel complete source-independent vacuum clusters;
the reference normalization in (4) removes their Gaussian
part exactly, but does not prove that the interacting
connected expansion converges with the required marks.

The identity-coarse conditional source formula also does not
control the integral over every coarse field. Equation (12)
can be defined exactly after that full integral, so the
comparison theorem applies to it if its complete norm and
jet assumptions are established. Current first-step
identity-center estimates do not establish those assumptions
on the nonadmitted coarse complement.

The identity reference must remain fixed. Small plaquette
curvature alone permits flat holonomies that cancel the
fermionic antiperiodic sign and give a mass-zero physical
mode. The companion theorem therefore does not assert the
same Gaussian normalization for every flat holonomy. All
such gauge dependence remains in \(P\).

Finally (9)--(10) are uniform real **jets**, not a common
complex mass disk. At the full identity reference, the
fine thermal momentum
\(p=(\pi/N,0,0,0)\) has free Wilson zeros at

\[
 m=\cos(\pi/N)-1\ \pm i\sin(\pi/N),
 \qquad |m|=2\sin(\pi/(2N)).
 \tag{29}
\]

Its forest weight is nonzero. In the corresponding retained
momentum block no other alias cancels its nonzero full
spinor residue, so the reference covariance has these
nonremovable poles. They approach zero with growing \(N\).
The auxiliary affine markers in Section 3 are precisely
what permits the first two uniform jet bounds without
asserting a false common physical-mass analyticity radius.

No relative interacting determinant error, critical root
history, uniform fixed-bare B08 slope, or fixed-output
trajectory is claimed to have been completed here.

## 9. Exact verification

Run `python verify_relative_gaussian_response.py --check`.
It checks the constants and replica Gram argument, the
full finite identity-reference covariance from all 81
fine aliases in a small thermal lattice, all source
degrees of its complete twelve-component Gaussian,
its exact mass jets, the full spinor two-copy determinant
readout and source/moving-reference derivative contacts.
Finite checks do not replace the all-period thermal
Gram proof or establish (19), (22) for the interacting
physical theory. Exact pinned inputs are in
`source_registry.json`.
