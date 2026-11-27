# Every original source coefficient of the normalized theta interface

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/theta_response.
Task: Issue 149 / cliff40-15, bounded original Wilson B08 continuation.
Input: PR166 at 9b4dac37de58729ce0734963ab47e287e1cfee33.
Output scope: b08-next40p32/response/. Earlier packets remain frozen.

The missing estimate addressed here is a quantitative bound for the
charge-interface distribution in the already proved complete theta
Ward identity. Its support having Haar measure zero did not bound its
pairing with the original density. The new calculation controls that
pairing with a polynomial price in the inverse coupling and lattice
size, while retaining every original source coefficient.

## 1. Exact normalized source statement

The action, physical Majorana orientation, spinors, thermal seam and
left Haar derivatives are those of
[the original current construction](sources/current_and_ward.md).
In particular,

\[
 S_{\rm total}=\frac{\beta S_W}{4}
       +\frac12\lambda^TCD_W(m)\lambda,\qquad
 T_a=-\frac{i\sigma_a}{2},\qquad \beta=\frac4{g^2}.
\tag{1}
\]

The complete integer charge is the sixteen-diagnostic charge used in
[the previous theta identity](sources/previous_theta_ward_interfaces.md).
The companion [complete link-variation theorem](../interface/full_link_theta_variation.md)
proves that the original distribution \(X_{e,a}e^{i\theta Q}\)
is a finite complex measure. Integrals against it below use that
measure with the original probability-Haar normalization.

Assume the real base parameters satisfy

\[
 |m|\le\frac1{2592},\qquad\beta\ge4,\qquad
 3\mid N,\quad N\ge36,\quad t=N/3.
\tag{2}
\]

Use the existing quantity
\(b=\beta+N^{-1}\log[Z_{\rm abs}(m,\beta,0)/Z(m,\beta,0)]\)
and the same complex mass and coupling increments z and w as in
[the previous complete-source theorem](sources/previous_source_domain.md).
Its proved common domain is

\[
 |z|\le\frac{1+m}{768N^4},\qquad
 |w|\le\frac{\beta}{16384N^4b},\qquad
 |\theta|\le\frac1{8N^4}
       \left(\frac{1+m}{1+|m|}\right)^{3N^4}.
\tag{3}
\]

Throughout (3), the old theorem supplies

\[
 |Z(m+z,\beta+w,\theta)|
       \ge\frac{854}{1575}Z(m,\beta,0)>0.
\tag{4}
\]

Let O be the ordered original insertion giving any one unit-basis
source coefficient of degree \(2k\), with \(0\le k\le6N^4\).
Every position and every original spinor/color index is allowed.
Then the normalized interface integral satisfies both bounds

\[
\boxed{\begin{aligned}
 &\left|\frac1{Z(m+z,\beta+w,\theta)}
   \int (X_{e,a}e^{i\theta Q})\,d_C\lambda\,
       e^{-(\beta+w)S_W/4-\lambda^TCD_W(m+z)\lambda/2}O\right|\\
 &\quad\le81920\,\beta\left|\sin\frac\theta2\right|
       e^{(4N^4-1/2)|\operatorname{Im}\theta|}
       \left(\frac{1+|m|}{1+m}\right)^{6N^4}
       \left(\frac{6N^4}{1+m}\right)^k,\\
 &\quad\le40960\,\beta|\theta|\,
       e^{4N^4|\operatorname{Im}\theta|}
       \left(\frac{1+|m|}{1+m}\right)^{6N^4}
       \left(\frac{6N^4}{1+m}\right)^k.
\end{aligned}}
\tag{5}
\]

The last line is a second direct bound, and also follows from the
preceding one using
\(2|\sin(\theta/2)|\le|\theta|e^{|\operatorname{Im}\theta|/2}\).
The first line retains the exact vanishing at integer multiples of
\(2\pi\), wherever the normalized integral is defined.

The complete source polynomial is retained. Odd original vacuum
source coefficients vanish by fermion parity. Bounded gauge
spectators can depend on the entire configuration: multiply (5) by
their **pointwise** supremum on the interface measure. Original smooth
gauge coefficients have their usual well-defined values there.
For a merely bounded measurable spectator, a specified representative
on that measure is required. A Haar-essential supremum alone does
not suffice: the interface is Haar-null but can carry nonzero measure.
Arbitrary original rows and polynomial insertions retain their full
exterior coefficient weights, exactly as in the prior source theorem.

No physical inverse, positive negative-mass Pfaffian, or positive
general-theta transfer is assumed.

## 2. The full physical Pfaffian has bounded link frequency

Fix one original link and color direction. In this section only, s
parametrizes its full circle
\(U_e(s)=e^{is\sigma_a}U_e\), \(0\le s<2\pi\).
All other links remain fixed. The original derivative obeys

\[
 \frac{d}{ds}=-2X_{e,a}.
\tag{6}
\]

The complete adjoint transport on this circle has frequencies 0,
2 and -2. Its nonconstant color coefficient at each frequency has
rank one. The two full Wilson hops have spin rank two each, so each
of the complete Dirac coefficients at frequencies 2 and -2 has rank
at most four. A determinant term using more than four columns from
either coefficient vanishes by linear dependence. Thus the full
determinant has exponents between -8 and 8.

The original equality
\[
 [\operatorname{Pf}(CD_W)]^2=\det C\,\det D_W
\tag{7}
\]
then makes the full Pfaffian a Laurent polynomial with exponents
between -4 and 4. Its extreme nonzero coefficients cannot cancel
when squared. Its normalization by \(\operatorname{Pf}C\) changes
no frequency. The same reasoning applies to each even complementary
Pfaffian giving an original source coefficient, since taking the
corresponding coefficient minor cannot increase either frequency
coefficient rank. The empty complementary Pfaffian is one.

This calculation concerns the complete matrices and the complete
source polynomial. It uses no change of physical field content.
The companion link theorem supplies the detailed two-hop calculation,
including coincident endpoints and the original seam signs.

For every strictly positive real bare mass, the oriented physical
Pfaffian is positive on all links by section 2 of the prior source
theorem. In particular its restriction to this circle is a
nonnegative real trigonometric polynomial of degree at most four.
This will be applied at the positive comparison mass in section 5,
including when the original bare mass is negative or complex.

## 3. A local polynomial calculation controls the weighted circle

For this section, p(s) denotes any nonnegative real trigonometric
polynomial with frequencies from -4 through 4. The positive gauge
weight on a fixed link circle at real coupling \(\beta'\) has the form

\[
 e^{-\beta'S_W(U(s))/4}
       =e^{\,\mathrm{constant}+A\cos s+B\sin s},
 \qquad \sqrt{A^2+B^2}\le6\beta'.
\tag{8}
\]

The real letters A and B in (8) describe only this circle function.
Indeed, exactly six original plaquettes contain a fixed link on the
stated lattice. Each contribution \(\operatorname{tr}U_p(s)/2\)
is a real sine-cosine function whose amplitude is at most one.
All other plaquette terms are constant in s. Therefore

\[
 \left|\frac{d}{ds}\log e^{-\beta'S_W(U(s))/4}\right|
          \le6\beta'.
\tag{9}
\]

Hereafter \(\beta'\ge2\). Around any circle point \(s_0\), use the
positive auxiliary numbers \(h=1/(6\beta')\) and
\(a=\tan(h/2)\). These are integration widths, not lattice parameters.
The substitution \(u=2\arctan t\) gives the real polynomial

\[
 P(t)=(1+t^2)^4p(s_0+2\arctan t),\qquad
 \deg P\le8,\qquad P(t)\ge0\quad(t\in\mathbb R).
\tag{10}
\]

A nonzero real polynomial nonnegative on the real axis factors as
\(P(t)=|q(t)|^2\) for real t, with a complex polynomial q of degree at
most four. Real roots have even multiplicity; assigning one root
from each conjugate pair to q and half each real multiplicity proves
this directly. A nonnegative leading coefficient is absorbed into q.
The identically zero case is immediate.

For every complex polynomial q of degree at most four,

\[
 |q(0)|^2\le\frac{225}{128}
                    \int_{-1}^{1}|q(x)|^2\,dx.
\tag{11}
\]

Here is an exact elementary proof, rather than an assumed norm
equivalence. The real quartic

\[
 K(x)=\frac{945}{128}x^4-\frac{525}{64}x^2+\frac{225}{128}
\tag{12}
\]

satisfies, by integrating its five possible monomials,

\[
 \int_{-1}^{1}K(x)q(x)\,dx=q(0),\qquad
 \int_{-1}^{1}K(x)^2\,dx=\frac{225}{128}.
\tag{13}
\]

Cauchy--Schwarz gives (11); rescaling x to \(t/a\) then gives
\(P(0)\le225(128a)^{-1}\int_{-a}^{a}P(t)\,dt\).
Using (10) and the exact Jacobian
\(dt=(1+t^2)\,du/2\) yields

\[
 p(s_0)\le\frac{225}{256a}\sec^{10}(h/2)
                   \int_{-h}^{h}p(s_0+u)\,du
       \le\frac{225}{128h}\sec^{10}(h/2)
                   \int_{-h}^{h}p(s_0+u)\,du.
\tag{14}
\]

The second inequality uses \(\tan(h/2)\ge h/2\).
Since \(h\le1/12\), the elementary cosine and Bernoulli inequalities
give

\[
 \cos(h/2)\ge1-\frac{h^2}{8}\ge1-\frac1{1152},
 \qquad
 \cos^{10}(h/2)\ge1-\frac{10}{1152}
       =\frac{571}{576}\ge\frac34.
\tag{15}
\]

Thus the secant factor in (14) is at most \(4/3\). By (9), on this
same interval the ratio of the gauge weight at \(s_0\) to that at
\(s_0+u\) is at most \(e<3\). Multiplying (14) and integrating
over the full circle proves

\[
\boxed{
 \sup_s e^{-\beta'S_W(U(s))/4}p(s)
 \le\frac{675\pi}{8}\,\beta'
        \int_0^{2\pi}\frac{ds}{2\pi}
                   e^{-\beta'S_W(U(s))/4}p(s)
 \le96\pi\beta'\int_0^{2\pi}\frac{ds}{2\pi}
                   e^{-\beta'S_W(U(s))/4}p(s).}
\tag{16}
\]

Every constant is independent of the coefficients, mass, other links
and N. A positive constant gauge prefactor in (8) cancels. For
\(\beta'=\beta+\operatorname{Re}w\) on (3),

\[
 2\le\frac{2\beta}{3}\le\beta'\le\frac{4\beta}{3},
\tag{17}
\]

because the inherited coupling radius is smaller than \(\beta/3\).
Therefore the useful uniform form of (16) is

\[
\boxed{
 \sup_s e^{-(\beta+\operatorname{Re}w)S_W(U(s))/4}p(s)
 \le128\pi\beta
      \int_0^{2\pi}\frac{ds}{2\pi}
             e^{-(\beta+\operatorname{Re}w)S_W(U(s))/4}p(s).}
\tag{18}
\]

This is the step avoiding an exponential price in beta.

## 4. The original Haar normalization and the phase variation

The companion complete link theorem proves, on every link circle,
including identically singular diagnostic fibers,

\[
 \operatorname{Var}^{\rm ess}_s Q(U(s))\le128.
\tag{19}
\]

The variation here sums absolute one-sided jumps. Assigned values at
isolated diagnostic zeros do not change the distributional derivative.
For adjacent integer charge values, telescope their exact phases:

\[
\begin{aligned}
 \operatorname{Var}^{\rm ess}_s e^{i\theta Q(U(s))}
 &\le256|\sin(\theta/2)|
             e^{(4N^4-1/2)|\operatorname{Im}\theta|},\\
 \operatorname{Var}^{\rm ess}_s e^{i\theta Q(U(s))}
 &\le128|\theta|e^{4N^4|\operatorname{Im}\theta|}.
\end{aligned}
\tag{20}
\]

The second line can also be proved by integrating
\(i\theta e^{i\theta u}\) between the two real one-sided charge values.
No ambiguous value of Q on a singular interface enters either proof.

For a smooth test coefficient, averaging over the full orbit with
probability \(ds/(2\pi)\) and using (6) gives exactly

\[
 \int dU\,(X_{e,a}e^{i\theta Q})\,O(U)
 =-\frac1{4\pi}\int dU
       \int_0^{2\pi}O(U(s))\,d_s e^{i\theta Q(U(s))}.
\tag{21}
\]

This uses the original normalized Haar measure on all links. It
does not introduce an unnormalized surface area. The same identity
and finite variation give the weighted estimate by the orbit supremum.
Applying (18) to the positive shifted physical Pfaffian and then
integrating all links converts that supremum back to the same full
original gauge integral. The resulting constants, before the mass
comparison and partition normalization, are

\[
 \frac{256}{4\pi}\,128\pi\beta
       =8192\beta,\qquad
 \frac{128}{4\pi}\,128\pi\beta
       =4096\beta.
\tag{22}
\]

The original minus sign in (21) remains in the exact Ward identity;
absolute-value bounds do not change it. Measurable bounded
spectators with specified interface values follow by integration
against the resulting finite measure. Only their pointwise bound,
not a Haar-essential bound, is used.

## 5. Every source degree and the original signed-mass normalization

The inverse-free complementary-Pfaffian estimate in section 5 of the
prior source theorem gives, pointwise in all links,

\[
 |\text{any degree }2k\text{ source coefficient at }m+z|
 \le\left(\frac{6N^4}{1+m}\right)^k
   \frac{\operatorname{Pf}
       [CD_W(|m|+131(1+m)/(768N^4))]}{\operatorname{Pf}C}.
\tag{23}
\]

The comparison mass is strictly positive. Consequently its full
Pfaffian is the nonnegative trigonometric polynomial needed in (18).
The imported proof of (23) keeps every singular value and
complementary source coefficient, so (23) is valid at physical
kernel configurations and at complete source saturation.

After applying (22), the remaining positive original gauge integral
at \(\beta+\operatorname{Re}w\) is bounded by that at
\(\beta-|w|\), because \(S_W\ge0\).
The same canonical mass comparison and zero-free partition estimate
as in the prior theorem yield

\[
\begin{aligned}
 &\frac1{|Z(m+z,\beta+w,\theta)|}
  \int dU\,e^{-(\beta+\operatorname{Re}w)S_W/4}
  \frac{\operatorname{Pf}
       [CD_W(|m|+131(1+m)/(768N^4))]}{\operatorname{Pf}C}\\
 &\quad\le
     4\cdot\frac{287}{225}\cdot\frac{1575}{854}
          \left(\frac{1+|m|}{1+m}\right)^{6N^4}
   =\frac{4018}{427}
          \left(\frac{1+|m|}{1+m}\right)^{6N^4}\\
 &\quad<10\left(\frac{1+|m|}{1+m}\right)^{6N^4}.
\end{aligned}
\tag{24}
\]

There is no additional phase-modulus factor in (24): the phase has
already been differentiated and estimated as a measure in (20).
Combining (22)--(24) proves both bounds in (5), including the
original signed bare-mass dependence and physical normalization.

For arbitrary fixed original rows, use their complete exterior
coefficient weights before applying (23). For a smooth
gauge-dependent polynomial insertion, sum its actual full
coefficient bounds. No induced or saturated coefficient is omitted.

## 6. Holomorphy and every mixed response order

The interface integral is entire in theta before normalization.
For example, the finite charge range expresses its distribution as
a finite Fourier sum of charge-level indicator derivatives.
Equation (19) makes those derivatives finite measures. The
parameter-independent source polynomial and compact gauge weight
then give joint holomorphy in z, w and theta. The old strict
partition margin (4) supplies normalized holomorphy on a
neighborhood of the closed domain (3).

The theta derivatives are derivatives of the measure itself:

\[
 \partial_\theta^r X_{e,a}e^{i\theta Q}
       =X_{e,a}\bigl[(iQ)^r e^{i\theta Q}\bigr].
\tag{25}
\]

They are not obtained by multiplying the old interface measure by
an arbitrarily assigned value of Q on its support. At a regular
interface (25) uses the two one-sided values of
\((iQ)^r e^{i\theta Q}\).

The normalized integral in (5) vanishes identically at theta zero,
for every z and w. Dividing it by theta therefore has a removable
singularity and is holomorphic. On (3),
\(e^{4N^4|\operatorname{Im}\theta|}\le e^{1/2}<2\).
Cauchy's formula applied to this quotient shows that, for every
nonnegative mass and beta derivative order p,q and every
theta derivative order \(r\ge1\), its normalized interface response
at the real theta-zero base is at most

\[
\boxed{\begin{aligned}
 &81920\,\beta\,p!q!r!
 \left(\frac{1+|m|}{1+m}\right)^{6N^4}
 \left(\frac{6N^4}{1+m}\right)^k
 \left(\frac{768N^4}{1+m}\right)^p
 \left(\frac{16384N^4b}{\beta}\right)^q\\
 &\hspace{14mm}\cdot
 \left[
    8N^4\left(\frac{1+|m|}{1+m}\right)^{3N^4}
 \right]^{r-1}.
\end{aligned}}
\tag{26}
\]

For r=0 every mass/beta response of this interface at theta zero
is exactly zero. Formula (26) includes all normalization
derivatives of the original partition. It does not replace
normalized derivatives by unnormalized charge moments.

## 7. Explicit polynomial prices on the signed mass tube

On the previously proved interval
\[
 -\frac1{12N^4}\le m\le\frac1{2592},
\tag{27}
\]
the old theorem gives
\[
 \left(\frac{1+|m|}{1+m}\right)^{6N^4}\le4,\qquad
 \frac6{1+m}<7,
\tag{28}
\]
and the common radii
\[
 |z|\le\frac1{769N^4},\qquad
 |w|\le\frac1{32768N^4},\qquad
 |\theta|\le\frac1{16N^4}.
\tag{29}
\]

Thus every normalized degree-\(2k\) interface coefficient on (29)
obeys the explicit bound

\[
\boxed{
 |\text{normalized interface coefficient}|
       \le327680\,\beta|\theta|\,7^kN^{4k}.}
\tag{30}
\]

For \(r\ge1\), its complete mixed derivative at the real base obeys

\[
\boxed{
 20480\,\beta\,p!q!r!\,
 7^k769^p32768^q16^r
 N^{4(k+p+q+r-1)}.}
\tag{31}
\]

All degree, position and derivative quantifiers are simultaneous.
For fixed source degree and derivative orders, (30)--(31) are
polynomial in N and beta. They do not sum the growing hierarchy in
a renormalized source norm.

The general formulas (3), (5) and (26) also retain the entire
original signed cap, with their explicit mass-ratio loss.
Other fixed negative multiples of \(N^{-4}\) are covered exactly
as in the prior mass theorem. This paper neither identifies an
actual tuned mass nor restricts possible tuning to (27).

## 8. Direct circle estimates for complete complex coefficients

There is also a bound before replacing a source coefficient by
the positive shifted Pfaffian. In this paragraph f(s) denotes any
complex trigonometric polynomial with frequencies -4 through 4.
The same substitution gives a complex polynomial of degree at
most eight. Its evaluation at zero is reproduced by

\[
\begin{aligned}
 K_8(x)={}&\frac{3828825}{32768}x^8
  -\frac{2027025}{8192}x^6
  +\frac{2837835}{16384}x^4\\
 &-\frac{363825}{8192}x^2+\frac{99225}{32768}.
\end{aligned}
\tag{32}
\]

For completeness, define the auxiliary Legendre polynomials by
\[
 P_j(x)=\frac1{2^j j!}\frac{d^j}{dx^j}(x^2-1)^j.
\tag{33}
\]
Integration by parts proves their exact orthogonality and squared
norm \(2/(2j+1)\). Their complete basis through degree eight gives
\(K_8(x)=\sum_{j=0}^8(2j+1)P_j(0)P_j(x)/2\).
For \(|x|\le1\), expansion of the elementary integral
\[
 P_j(x)=\frac1\pi\int_0^\pi
             (x+i\sqrt{1-x^2}\cos u)^j\,du
\tag{34}
\]
reproduces (33), and its integrand has modulus at most one.
Thus \(|P_j(x)|\le1\). The odd values at zero vanish and the
even values through eight are
\(1,-1/2,3/8,-5/16,35/128\). Consequently

\[
 \sup_{[-1,1]}|K_8|
 \le\frac12+\frac54+\frac{27}{16}
                 +\frac{65}{32}+\frac{595}{256}
 =\frac{1995}{256}<8.
\tag{35}
\]

This gives the local L1 evaluation bound for the complete complex
degree-eight polynomial. Repeating (14)--(18), with (35) replacing
the squared-quartic constant, proves

\[
\boxed{
 \sup_s e^{-(\beta+\operatorname{Re}w)S_W(U(s))/4}|f(s)|
 \le512\pi\beta\int_0^{2\pi}\frac{ds}{2\pi}
       e^{-(\beta+\operatorname{Re}w)S_W(U(s))/4}|f(s)|.}
\tag{36}
\]

In particular this applies to every full physical source coefficient
at its original complex mass. Combined with (20)--(21), the
unnormalized interface is bounded by its same-parameter original
absolute gauge integral times
\(16384\beta|\theta|e^{4N^4|\operatorname{Im}\theta|}\),
or by that integral times
\(32768\beta|\sin(\theta/2)|
e^{(4N^4-1/2)|\operatorname{Im}\theta|}\).
Here the coefficient is the original unit-basis coefficient itself.
An additional arbitrary bounded spectator costs its pointwise
supremum; no bounded-degree claim is made for such a spectator.

For an explicitly known larger Fourier degree L, the same full
basis calculation yields the useful general estimate

\[
\boxed{
 \sup_s e^{-(\beta+\operatorname{Re}w)S_W(U(s))/4}|f(s)|
 \le\pi(L+1)(2L+1)(L+33)\,\beta
       \int_0^{2\pi}\frac{ds}{2\pi}
        e^{-(\beta+\operatorname{Re}w)S_W(U(s))/4}|f(s)|.}
\tag{37}
\]

Here L is only the nonnegative integer frequency bound of that
complete scalar coefficient. To verify (37), use width
\(h=(6\beta'+L+1)^{-1}\) and polynomial degree \(2L\).
The evaluation kernel has supremum at most
\((L+1)(2L+1)/2\), because only its even Legendre terms survive
at zero. The substitution costs \(\sec^{2L+2}(h/2)\le4/3\);
indeed \(\cos^{2L+2}(h/2)\ge1-(L+1)h^2/4\ge3/4\).
The weight comparison costs at most three. Finally
\[
 6\beta'+L+1\le8\beta+L+1
                  \le\frac{L+33}{4}\beta
\tag{38}
\]
uses \(\beta\ge4\) and (17), and gives precisely (37).
Fixed additional clovers or tangent coefficients can therefore be
handled with their actual complete Fourier degree.

## 9. Relation to the full Ward identity and remaining scope

The original Ward term is still exactly

\[
 \frac g{Z_\theta}
 \int d_C\lambda\,e^{-S_{\rm total}}
       \left[\sum_{e,a}v_e^aX_{e,a}e^{i\theta Q}\right]O,
\qquad
 v_{x\mu}^a=\frac g2\left[
 \lambda_x^{aT}C\gamma_\mu\xi_x+
 (\operatorname{Ad}U_{x\mu})^{ab}
       \lambda_{x+\mu}^{bT}C\gamma_\mu\xi_{x+\mu}\right].
\tag{39}
\]

The full original spinors, both endpoints, color transport, bare
coupling factors, order of odd factors and temporal seam remain.
Equations (5) and (26)--(31) bound each actual full source
coefficient in this expression. A bound for a summed physical
test must also retain its full tangent weights, source contractions,
all link/color sums and their physical normalizations. Nothing in
the coefficientwise theorem deletes these costs.

The new result makes the finite interface a quantitatively
controlled measure on the stated original domains, with polynomial
prices at fixed source and response orders. It does not prove the
required renormalized hierarchy norm, an absolute original Ward
determinant anchor, actual critical-domain inclusion, a vanishing
physical mass residual, a compatible interacting trajectory or
continuum theta/anomaly matching. In particular no 40.32 score or
new milestone completion is assigned here.

The analytic circle and normalization arguments above are new in
this note. Charge variation and full link-frequency bounds are
attributed to the companion author /root/theta_lattice. The
previous zero-free domain, positive mass comparison and
complementary-Pfaffian estimate are imported with their exact
pinned scope. Finite kernel arithmetic verifies only its executed
polynomial identities; it does not replace the arbitrary-volume
analytic proof.
