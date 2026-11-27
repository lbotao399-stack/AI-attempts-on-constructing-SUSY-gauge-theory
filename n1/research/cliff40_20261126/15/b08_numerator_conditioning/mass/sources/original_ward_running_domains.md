# Original Ward domains on the simultaneous running-coupling sequence

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Task: original Wilson B08, Issue 149 continuation. Input:
`ed2bcc35a92203f9da1ea5862642689017b81e69`.

## 1. Statement and exact physical prescription

Keep the original unfluxed Wilson–Majorana integral on the full
\(N^4\) torus, with \(3\mid N\), periodic compact gauge links,
periodic spatial spin, antiperiodic temporal spin, and
\(t=N/3\). Keep \(I=[-\varepsilon,\varepsilon]\),
\(\varepsilon=1/2592\), and the original canonical mass \(m\).
The full clover \(F\), four-component Majorana field \(\lambda\),
\(\chi=\gamma(F)\lambda\), \(S_0\), \(T_0\), and both original
scalar readouts are precisely those of [the original condition,
sections 1–3](sources/original_condition.md). In particular,

\[
\delta=c_1\tau_2-c_2\tau_1,\qquad
\widehat\delta=Z_N^2\delta,
\qquad
P=\widehat s_2\widehat\tau_1-
  \widehat s_1\widehat\tau_2,
\qquad \mathfrak m=P/\widehat\delta .                 \tag{1}
\]

Hats have their existing meaning: the complete unnormalized original
amplitude, so \(\widehat c_i=Z_Nc_i\), and likewise for the other
channels. The Wilson inverse coupling is the existing
\(\beta=4/g^2\). All gauge integrations and all Majorana variables
are retained. No inverse of a singular-background Dirac matrix is
used to define a physical amplitude.

Each factor in the products in (1) is a separately integrated complete
amplitude. Equivalently those products use two independent copies of
the original integral. They are never replaced by products of insertions
on one shared gauge history.

**Theorem.** There is a finite period threshold, inherited from the
pinned compact Ward theorem, with the following conclusions for every
admissible period above it.

1. The complete mass polynomials obey
   \[
   \begin{aligned}
   \deg_m\widehat c_i&\le 6N^4-t-1,\\
   \deg_m\widehat\tau_i,\ \deg_m\widehat s_i&\le6N^4-t,\\
   \deg_m\widehat\delta&\le12N^4-2t-1,\\
   \deg_mP&\le12N^4-2t .
   \end{aligned}                                      \tag{2}
   \]
   Their coefficients are entire functions of \(\beta\).
2. For each such period the positive inverse couplings at which
   \(\widehat\delta(\,·\,,\beta)\) is the zero mass polynomial
   form a discrete set. Outside that set, at most
   \(12N^4-2t-1\) distinct real masses in \(I\) have \(\delta=0\).
3. There is a countable exceptional set of positive constants
   \(K_0\) such that every \(K_0\) outside it satisfies conclusion
   2 simultaneously at every such period on the **unchanged** law
   \[
       g_N^2=K_0/\log N,
       \qquad \beta_N=4\log N/K_0 .                  \tag{3}
   \]
   Thus the allowed \(K_0\)'s have full measure and are dense in
   every positive open interval. No claim is made that a particular
   preassigned numerical \(K_0\) avoids the exceptional set.
4. At each nonexceptional pair \((N,\beta_N)\), every real interval
   \(J=[m_-,m_+]\subset I\) of positive length contains a closed
   interval on which the original physical mass prescription is
   analytic and its determinant is nonzero, of length at least
   \[
             \frac{m_+-m_-}{2(12N^4-2t)} .           \tag{4}
   \]
   On that interval the determinant satisfies the explicit relative
   mass-conditioning estimate
   \[
   \left|\partial_m\log|\delta|\right|
   \le
   \frac{4(12N^4-2t-1)(12N^4-2t)}{m_+-m_-}
      +\frac{12N^4}{1-\varepsilon}.                 \tag{5}
   \]
   An explicit, possibly smaller, complex mass neighborhood is also
   available for the **complete finite physical source hierarchy**:
   every such \(J\) contains a center whose open complex disk of
   radius
   \[
                \frac{m_+-m_-}{4(18N^4-2t)}         \tag{6}
   \]
   has neither a partition zero nor a Ward-determinant zero.

The new statements are the separated-support degree bounds, the
simultaneous nonexceptional running-coupling domain, and the explicit
interval and relative-conditioning bounds. Finite mass polynomiality
and fixed-period small-coupling nonvanishing were already proved in
the cited inputs; they are not claimed as new results here.

Equations (4)–(6) supply actual finite domains, whose location can depend
on the full interacting integral. They do not assert that those domains
contain a critical mass. Equation (5) bounds a relative mass response;
it supplies no lower bound on the absolute physical magnitude
\(N^9|\delta|/g^4\).

## 2. Full separated-source degree without a background inverse assumption

There are \(12N^4\) original Majorana generators. By the complete
Berezin integral, \(Z_N\) is a mass polynomial of degree \(6N^4\)
at every real \(\beta>0\),
and every unnormalized two-gluino coefficient is a polynomial of degree
at most \(6N^4-1\). This is the original polynomial argument, before
any gauge integration or normalization. Each original current row is
linear in the canonical \(\lambda\), with mass-independent clover
and spinor coefficients. The time difference moves its gluino endpoint
by exactly one slice; the temporal reach of its clover changes gauge
coefficients, not the gluino endpoint.

For the stronger bound use the **full operator**
\(D_W(m)=mI+D_W(0)\) from [the original current, equation
(2)](sources/original_current.md). Its range is one lattice step and
\(\|D_W(0)\|\le8\). At a complex mass with \(|m|>8\) it is
invertible, and for every positive integer \(r\) the exact resolvent
identity is

\[
 D_W(m)^{-1}
 =\sum_{j=0}^{r-1}\frac{[-D_W(0)]^j}{m^{j+1}}
   +\frac{[-D_W(0)]^rD_W(m)^{-1}}{m^r}.               \tag{7}
\]

This is a finite identity with its full remainder, not a truncation of
the original action, field, or source. If two full spinor-color source
rows are supported on sites at lattice distance at least \(r\), every
term in the displayed sum vanishes between those rows. The remainder
between them has norm at most

\[
 \frac{8^r}{|m|^r(|m|-8)}
              \|F_1\|_2\|F_2\|_2 .                 \tag{8}
\]

The symbols \(F_1,F_2\) here have the source-row meaning of
[the complete minor theorem](sources/mass_normalization.md), not the
clover curvature. Multiplication by the full oriented Pfaffian and
\(|\operatorname{Pf}(CD_W)/\operatorname{Pf}(C)|
 \le(|m|+8)^{6N^4}\) gives

\[
 |P_{m,F}(U)|
 \le
 \frac{8^r(|m|+8)^{6N^4}}
      {|m|^r(|m|-8)}\|F_1(U)\|_2\|F_2(U)\|_2 .      \tag{9}
\]

Here \(P_{m,F}\) is the existing complete insertion coefficient in
the cited source. The complete spinor matrices and color rows stay
inside it. Since this coefficient is a polynomial, (9) forces every
coefficient above degree \(6N^4-r-1\) to vanish. For example, after
division by \(|m|^{6N^4-r}\), the right side tends to zero as
\(|m|\) tends to infinity. A nonzero coefficient of that or a higher
degree would contradict this limit. The resulting polynomial identity
holds at **every** complex mass, including all singular-background
masses; the large-mass inverse was only an identity-proving device.

For \(\chi_t\) paired with \(\chi_0\), the full temporal distance
is \(t\), regardless of the spatial sink site. For the centered
differences of \(S_0\) and \(T_0\), it is at least \(t-1\).
The antiperiodic wrap retains distance
\(\min(t,N-t)=t\), and the two shifted distances are at least
\(t-1\). Complete spatial summation, the original scalar readouts,
and compact gauge integration preserve the polynomial degree bounds.
They prove the first two lines of (2). Multiplying the original full
channel polynomials as in (1) proves the last two lines. Possible
cancellations only lower these degrees.

This proof never expands a physical spinor into a reduced set of
components and never replaces the compact integral by a smooth
background. Every singular stratum remains in its polynomial identity.

## 3. Entire inverse-coupling coefficients and the exceptional set

In the exact normalization of the current source,

\[
 \frac{S_W}{g^2}
  =\beta\sum_p\left(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p\right),
 \qquad
 0\le\sum_p\left(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)
     \le12N^4 .                                      \tag{10}
\]

Each mass coefficient in a complete original two-gluino numerator is
therefore the integral of a fixed continuous compact-link function
against the exponential in (10). On each compact complex \(\beta\)
set the integrand and every derivative are dominated by a finite
constant times \(e^{12N^4|\beta|}\). Differentiation under the complete
Haar integral proves that every coefficient is entire. The products
in (1) are consequently entire as well. In particular,
\(\widehat\delta(0,\beta)\) is an entire function.

The [compact Ward theorem, sections 1–2](sources/compact_ward_root.md)
states that at \(m=z/N\) the original scaled determinant has a
strictly positive ordered limit, uniformly on compact real \(z\)
intervals. Take \(z=0\). There is a finite period threshold such that,
for each period above it, the fixed-period small-positive-coupling
limit of the scaled determinant is strictly positive. At every such
fixed period there is consequently a finite positive \(\beta\) at
which \(\delta(0,\beta)>0\). The full partition is positive there.
Thus the entire function \(\widehat\delta(0,\beta)\) is not the
zero function.

A nonzero entire function has isolated zeros: expand its convergent
Taylor series at a zero and factor its first nonzero Taylor power.
If its zeros had an accumulation point in the complex plane, this
argument and analytic continuation would instead make the function
identically zero. Its real positive zeros are therefore locally
finite. Whenever the **whole** mass polynomial
\(\widehat\delta(\,·\,,\beta)\) vanishes, its value at zero
vanishes. The exceptional inverse couplings are a subset of this
locally finite zero set. This proves conclusion 2. In fact, outside
this slightly larger discrete zero set, \(m=0\) itself is a nonzero
determinant point. No physical mass assertion follows from that fact.

For a fixed period and each exceptional positive \(\beta\), equation
(3) excludes exactly the positive constant \(K_0=4\log N/\beta\).
There are countably many such values at each period and countably
many periods. Their union is countable. A countable subset of the
real line has measure zero: cover its successive points by intervals
of total length less than any prescribed positive number. Every
positive open interval therefore contains allowed \(K_0\)'s, and
almost every \(K_0\) is allowed. This proves the simultaneous statement
without interchanging the compact theorem's two limits.

The exceptional union need not itself be discrete or empty. Neither
its avoidance by a specified numerical \(K_0\), nor the exclusion of
exceptional couplings by a numerical mesh, is claimed. The theorem
allows a single \(K_0\) to be selected from any prescribed positive
open admissible interval and then kept fixed for **all** periods.

## 4. Explicit real intervals and relative conditioning

Fix a nonexceptional pair and an arbitrary
\(J=[m_-,m_+]\subset I\) of positive length. Factor the full
nonzero polynomial \(\widehat\delta\) over the complex numbers,
with multiplicity. There are at most \(12N^4-2t-1\) roots. Mark on
\(J\) the real parts of all its roots that lie in \(J\), together
with the two endpoints. They divide \(J\) into at most
\(12N^4-2t\) gaps. At least one gap has length at least
\((m_+-m_-)/(12N^4-2t)\).

Use the central closed half of that gap. Its length satisfies (4).
Every point of this central half is separated from the real part of
every root by at least
\((m_+-m_-)/[4(12N^4-2t)]\); roots whose real parts are outside
\(J\) are no closer. Its complex distance from every root is at
least the same number. This includes roots that are not real; merely
excluding real roots would not suffice for the derivative estimate.

The exact logarithmic derivative of the complete factored polynomial
is the sum of the reciprocals of mass minus each root, with
multiplicity. Hence throughout this interval

\[
 \left|\frac{\partial_m\widehat\delta}{\widehat\delta}\right|
 \le
 \frac{4(12N^4-2t-1)(12N^4-2t)}{m_+-m_-}.             \tag{11}
\]

A constant nonzero polynomial has no roots and zero derivative, so
the same bounds cover that case. For physical real masses, the exact
full transfer comparison in [the normalization theorem, equations
(7)–(8)](sources/mass_normalization.md) gives

\[
 Z_N(m)\ge(1+m)^{6N^4}Z_{\rm gauge}>0,
 \qquad
 0\le\partial_m\log Z_N(m)\le\frac{6N^4}{1+m}.        \tag{12}
\]

Applying (12) to \(\delta=\widehat\delta/Z_N^2\) proves (5).
For any two real masses in the chosen interval, integration gives

\[
 \left|\log\frac{|\delta(m)|}{|\delta(m')|}\right|
 \le |m-m'|
 \left[
 \frac{4(12N^4-2t-1)(12N^4-2t)}{m_+-m_-}
 +\frac{12N^4}{1-\varepsilon}
 \right].                                           \tag{13}
\]

In particular \(\delta\) has a constant nonzero sign there. All
coefficients in the original mass prescription are real analytic
there, as are \(\mathfrak m\) and the original current mixing
coefficient \(A\). The complete physical reality convention is the
one proved in [the full response, section 1.1](sources/coupled_response.md).
Equation (13) controls variation relative to an **actual**, nonzero
value of the full determinant. It does not calculate that value or
supply its physical scaling.

At \(t=N/3\), a full signed-cap interval has
\(m_+-m_-=1/1296\); (4) is then exactly

\[
                   \frac{1}{2592(12N^4-2N/3)}.       \tag{14}
\]

The same construction applies to **every** smaller negative-mass
interval in the cap, including intervals that depend on \(N\) and
\(K_0\). It supplies a nonzero domain inside each one. It does not
establish a Ward zero anywhere in those intervals.

## 5. Complete finite sources on a complex mass neighborhood

The mass polynomial \(Z_N\widehat\delta\) is nonzero and has degree
at most \(18N^4-2t-1\), because \(Z_N\) has degree exactly
\(6N^4\) at the fixed real positive inverse coupling. Repeat the
previous gap construction with the real parts
of **all** roots of this product. Choose the midpoint of a largest
gap. Its distance to every root is at least
\((m_+-m_-)/[2(18N^4-2t)]\). Its open disk of the radius (6) thus
has no partition zero and no determinant zero.

Every complete original source coefficient, at every allowed even
Grassmann degree through full saturation, has a polynomial numerator
in the mass. Its normalized coefficient is analytic on this disk.
The coefficients of all prescribed contacts are covered by the same
finite polynomial argument. The full cubic Ward defect is included:
paired with the original odd probe, its linear and cubic pieces give
the full two- and four-gluino insertions; its explicit mass term is
retained. Its inverse-coupling factors have no
pole at the fixed positive \(\beta\) used here. Exact subsequent
integrations of the complete source polynomial preserve these
identities wherever those finite integrals are defined; no induced
higher-fermion term is discarded.

This is a domain statement for the original complete finite physical
source functional. It supplies neither an output locality norm nor
uniform bounds for repeated blocking. Its disk may shrink with the
cutoff exactly as (6) states. It is not a physical spectral gap.

## 6. What is left for original B08

The theorem advances the quantifier from a fixed-period small-coupling
interval to one original simultaneous logarithmic running sequence,
for every \(K_0\) outside a stated countable exceptional set. It also
gives polynomial-width domains and explicit relative mass conditioning
without replacing the original source or normalization.

The following statements remain unproved: avoidance of the exceptional
set by a given numerical \(K_0\); an absolute determinant margin on
the required physical critical domain; endpoint signs or sufficiently
small original Ward residuals; a compatible additive mass tuning; and
the required critical locality and full-source estimates. In particular,
the original condition \(N\mathfrak m_N(m_N)\to0\) has not been
established. The theorem does not reinterpret \(m=0\) as a critical
mass and does not change the original running-coupling prescription.

The exact finite verifier checks the algebraic ingredients and explicit
negative controls named in its certificate. It is not a compact Wilson
quadrature and cannot certify the analytic nonzero input. That input is
the separately reviewed, immutable compact Ward theorem.
