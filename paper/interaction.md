# What the interaction test measures

[Article, property (c) and Step 22](main.tex) · [`QuantumTheory.twoPoint` and `Interacting`](../formal/overlay/Paper/Target.lean)

The theorem and Lean both ask for **two properties in almost every
sector**. A connected scalar two-point function must be nonzero and
admit no pure power limit. Some fermionic four-point function must
violate Wick factorization. The proposed short-distance argument in
Step 22 uses Euclidean separation for the first property and the free
composite field for the second. The [one-profile proof](#one-reflected-profile-suffices)
applies to the subsequence in the article. The two implications below
also treat the stronger hypothesis of a full short-distance limit.

For the first property the theorem scales two Minkowski test functions
without compensating Jacobians. In a positive-energy scalar sector the
corresponding nonzero power limits of the Euclidean two-point function
$G(r)$ at time separation $r>0$ and of the smeared pair are equivalent,
with exponents related by

$$
\boxed{\text{power multiplying }G(r)=8-d}
$$

where $s^{-d}$ is the multiplier in `Interacting`. This statement assumes
the Euclidean two-point function is the spectral continuation of that
sector. It does not establish existence of the sector or its short-distance
asymptotics.

## Positive spectral measure

Take the chiral bilinear that acts first on the vacuum $\Omega$ in
`twoPoint`. Write $\psi(g)$ for its vector smeared with the Schwartz
function $g$, with the vacuum projection removed. The adjoint condition
for the opposite chirality gives

$$
\texttt{twoPoint}(\bar f,g)=\langle\psi(f),\psi(g)\rangle .
$$

For clarity, the spectral representation used below follows from the
usual continuum hypotheses as follows. The map $g\mapsto\psi(g)$ is
continuous into the Hilbert space. Its graph is closed by testing a
converging pair against the dense field domain and using temperedness,
so the closed graph theorem applies. Denote the spectral resolution of
the strongly continuous translations by $E(dp)$. Take the matrix
coefficient of a test function to be
$\widehat g(p)=\int e^{\mathrm i p\cdot x}g(x)\,d^4x$, with
$p\cdot x$ the Minkowski form of the target. Translation covariance and
ordinary convolution give

$$
\psi(f*g)=\int f(x)U(x)\psi(g)\,d^4x
=\widehat f(P)\psi(g)=\widehat g(P)\psi(f).
$$

Choose a Gaussian $f$ whose transform never vanishes. On every compact
momentum set we may divide the last identity by $\widehat f(P)$.
Consequently the measure
$d\mu(p)=\langle\psi(f),E(dp)\psi(f)\rangle/|\widehat f(p)|^2$ gives

$$
\texttt{twoPoint}(\bar f_1,g)
=\int\overline{\widehat f_1(p)}\,\widehat g(p)\,d\mu(p),
\qquad
G(r)=\int e^{-r p_3}\,d\mu(p).
$$

The first identity follows by exhaustion with compact sets. The second
is its spectral continuation to time $-\mathrm i r$. The measure is
positive and supported on the closed forward cone $p_3\ge|\mathbf p|$.
Its mass in balls grows at most polynomially. Indeed choose a smooth
momentum cutoff equal to one on the unit ball with compact support and
dilate it to radius $R\ge1$. The Schwartz seminorms of the inverse
transform grow at most polynomially in $R$. The squared norm bound for
$\psi$ then bounds the mass of the ball. Lorentz covariance of the
scalar bilinear makes the measure Lorentz invariant, as is seen by
testing its transforms on compact momentum sets. Nonvanishing of one
of the two-point functions is equivalent to $\mu\ne0$.

## From the smeared test to a Euclidean power

The Lean hypothesis $g'_s(sx)=g(x)$ gives
$\widehat{g'_s}(p)=s^4\widehat g(sp)$ by changing four variables.
For the pushforward measure with weight $s^{8-d}$, explicitly
$\mu_s(A)=s^{8-d}\mu(\{p:sp\in A\})$, we get

$$
s^{-d}\,\texttt{twoPoint}(\overline{f'_s},g'_s)
=\int\overline{\widehat f(q)}\,\widehat g(q)\,d\mu_s(q).
$$

Suppose all these expressions have finite limits, and some limit is
nonzero. Positivity and Cauchy–Schwarz give a Schwartz function $h$ in
momentum space with $\int |h|^2\,d\mu_s$ tending to a positive number.
The analogous integral with $q_3h$ remains bounded. For every $R>0$,

$$
\int_{q_3>R}|h|^2\,d\mu_s
\le R^{-2}\int|q_3h|^2\,d\mu_s .
$$

Thus a fixed compact cap $0\le q_3\le R$ retains positive mass uniformly
for sufficiently small $s$. To test the Laplace integral, use a Schwartz
function equal to $e^{-q_3/2}$ on the cone. One explicit extension
multiplies this exponential by a smooth function of $q_3$ vanishing below
$-1$ and equal to one above $0$, and by a compactly supported smooth
function of $\mathbf q/\sqrt{1+q_3^2}$ equal to one on the unit ball.
Its squared modulus tests exactly $e^{-q_3}$. The preceding cap and the
bound $e^{-q_3}\ge e^{-R}$ on it give

$$
0<\lim_{s\downarrow0}\int e^{-q_3}\,d\mu_s
=\lim_{s\downarrow0}s^{8-d}G(s)<\infty .
$$

In particular, excluding every Euclidean power limit suffices for the
negative existential in `Interacting`.

## From a Euclidean power to all smearings

Conversely suppose $s^{8-d}G(s)$ has a finite positive limit $C$.
Since $G(s)\ge G(1)>0$ for $0<s\le1$, necessarily $8-d\ge0$.
For all sufficiently small $s$ and all $R\ge1$,

$$
\mu_s\{q_3\le R\}
\le e\int e^{-q_3/R}\,d\mu_s
=e\,s^{8-d}G(s/R)\le2eC R^{8-d}.
$$

This bound is uniform in $s$. On each compact set, bounded masses give
subsequential weak convergence against compactly supported continuous
functions by a countable dense family and diagonal extraction. The cap
bound passes to the limit with an arbitrarily small enlargement of $R$.
Dividing the tail into $2^j R<q_3\le2^{j+1}R$ bounds the integral of
a function decaying as $(1+q_3)^{-m}$ by a constant times
$R^{8-d-m}\sum_{\substack{j\ge0\\\text{dyadic shells}}}2^{j(8-d-m)}$
for $m>8-d$. The tail therefore vanishes uniformly for every Schwartz
product and for every timelike Laplace test.

For a future timelike vector $y$, write $|y|_M=\sqrt{y\cdot y}$.
Lorentz invariance fixes the limit along **every** such subsequence,

$$
\lim_{s\downarrow0}\int e^{-y\cdot q}\,d\mu_s(q)
=\lim_{s\downarrow0}s^{8-d}G(s|y|_M)
=C |y|_M^{d-8}.
$$

These transforms determine the limiting measure. The polynomial cap bound
allows differentiation in each complex variable where the real part of
$y$ is future timelike. Equality on a real open box implies equality on
the connected tube by the identity theorem, one variable at a time.
At fixed real part $(0,0,0,1)$ the transforms are Fourier transforms of
finite measures weighted by $e^{-q_3}$. Fourier uniqueness and removal
of the strictly positive weight give equality of the measures.

Every sequence tending to zero thus has a subsequence with the same
limits on all Schwartz products. The limits hold along the full approach
to zero, and the extension of $e^{-q_3/2}$ gives a nonzero one.

## The logarithm in Step 22

If in almost every sector $r^6(\log r)^2 G(r)$ has a strictly positive
finite limit in the article's fixed units, then $r^\alpha G(r)$ tends
to zero for $\alpha\ge6$ and to positive infinity for $\alpha<6$.
The latter follows by writing $r=e^{-t}$ and bounding
$e^{(6-\alpha)t}$ below by its third Taylor term for $t>0$.
This proves the first property given that short-distance estimate.
It says nothing about fermionic four-point functions.

## One reflected profile suffices

The reduction in [Step 22](main.tex) only has a sequence
$s_j=a_{q_j}\downarrow0$. There is a shorter test for that case.
It avoids a distributional limit in a complex time domain.

In the target, the field `bilinear false` is on the left and
`bilinear true` acts on the vacuum. They are adjoints. Let $h$
be a nonnegative smooth profile of integral one with compact support
in Euclidean time $\tau\ge\delta>0$. Place $\bar h(\tau,\mathbf x)$
on the **left at positive time** and $h(-\tau,\mathbf x)$ on the
right at negative time. This is the descending order in `TimeOrdered`.
The complex times $-\mathrm i\tau,+\mathrm i u$ for $\tau,u>0$
give the factor $e^{-p_3(\tau+u)}$ in the two-point function.

For the connected spectral measure of this sector the reflected reading
at scale $s$ is

$$
s^8\int|\chi(sp)|^2\,d\mu(p),\qquad
\chi(p)=\int h(\tau,\mathbf x)
  e^{-p_3\tau-\mathrm i\mathbf p\cdot\mathbf x}\,d\tau\,d^3\mathbf x .
$$

Multiply $\chi$ by a smooth cutoff in $p_3$ equal to one for $p_3\ge0$
and zero for $p_3\le-1$. The result is Schwartz, by the time gap,
spatial integration by parts and compact support. Let $G$ have this
Fourier transform and $F=\bar G$. Then the displayed reading is
exactly `twoPoint` on $F_s,G_s$, where $f_s(sx)=f(x)$.
Since $\chi(0)=1$ and the forward cone has compact energy caps, there
is $\rho>0$ with $|\chi(p)|\ge1/2$ for $0\le p_3\le\rho$ on the cone.

Suppose this one reading multiplied by $s_j^{-2}\log^2 s_j$ tends to
a finite strictly positive number. For a putative power limit with
$d>2$, multiplication by $s_j^{d-2}\log^2 s_j\to0$ would make that
number zero. For $d\le2$ the putative power limit vanishes on this
pair. It remains to show that it then vanishes on every pair.

Take general tests $\bar f,g$. Given $\epsilon>0$ choose $R>0$ with
$1/(2R^2)\le\epsilon$ and $t>0$ with $R/t\le\rho$. Set $q=t s_j p$.
For $q_3\le R$ we have $|\chi(q/t)|\ge1/2$. For $q_3>R$ use
$2xy\le x^2+y^2$. Combining both regions gives

$$
\begin{aligned}
|\widehat f(q)\widehat g(q)|
&\le4\|\widehat f\,\widehat g\|_\infty|\chi(s_jp)|^2\\
&\quad+\epsilon\left(|q_3\widehat f(q)|^2+|q_3\widehat g(q)|^2\right).
\end{aligned}
$$

Integrate against $(ts_j)^8\,d\mu(p)$. The coefficient of the one
reflected reading at $s_j$ becomes $4t^8\|\widehat f\,\widehat g\|_\infty$.
The two remaining terms are diagonal readings at $ts_j$ on the fixed
Schwartz profiles with transforms $q_3\widehat f,q_3\widehat g$.
These profiles are independent of $\epsilon$. Divide by $(ts_j)^d$,
then take $j\to\infty$. For fixed $\epsilon$ the first term tends to
zero and the other two power limits are finite. Let $\epsilon$ tend to
zero. This forces the power limit on $\bar f,g$ to vanish.

This is the comparison used by [`Interaction.no_power`](../formal/overlay/Paper/Interaction.lean).
[`Spectrum.compare` and `Spectrum.one_pair`](../formal/overlay/Paper/Spectral.lean)
prove the comparison and the two scalar clauses from the stated
spectral data, cap and one logarithmic limit. In Lean the spectral
data are integrability, a uniform bound on each wave, the wave of a
time derivative, the adjoint correspondence and the integral formula
for the scaled pair. Deriving these from the continuum axioms and
establishing the logarithmic limit are separate. The hypothetical
power limit must exist at $ts_j$ for every fixed $t>0$.

## What the logarithmic input costs

The change of coordinates in the article is
$I_q=a_q^{-1}\beta_q C_q$ from the normalized charged pair to the fixed
physical basis. In particular a normalized linear combination with
coefficient column $u$ has physical coefficient column $v=I_q u$.
For a fixed nonzero physical label $v$ this gives
$u=I_q^{-1}v=a_q\beta_q^{-1}C_q^{-1}v$. Suppose the
normalized reflected connected matrix on $h$ tends to the positive
definite free matrix $M_0$, the change respects adjoints,
$C_q\to C_\infty$ invertible, and
$\beta_q/\log(1/a_q)\to3/\pi^2$. Then

$$
\begin{aligned}
&a_q^{-2}\log^2(1/a_q)\,
   \texttt{twoPoint}(F_{a_q},G_{a_q})\\
&=\frac{\log^2(1/a_q)}{\beta_q^2}
  (C_q^{-1}v)^\dagger M_q (C_q^{-1}v)
\longrightarrow
\frac{\pi^4}{9}(C_\infty^{-1}v)^\dagger M_0(C_\infty^{-1}v)>0 ,
\end{aligned}
$$

where $M_q$ is the normalized reflected matrix in the same sector.
The inverse coupling runs with $\beta=4/g^2$ in the target, so
$4\cdot6/(8\pi^2)=3/\pi^2$. This number does not determine $C_q$.
For example, a product of the matrices
$\left(\begin{smallmatrix}a&b\\b&a\end{smallmatrix}\right)$ from
[the charged recurrence, (1)–(2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/60e29b506e03f6f79afbd8ccc6dc39ae927ec7d6/n1/research/overlap_adjoint_20261205/overlap_schedule_tangent_dec26.md)
has eigenvalue products of $a+b$ and $a-b$ separately. Dividing by
the first leaves the product of $(a-b)/(a+b)$ on the odd line.
Its nonzero limit requires a second bound.

For the free two-component Weyl field the equal-position propagator
between opposite chiralities is a nonzero scalar times the identity in
dual spin bases, by time differentiation of the scalar propagator.
Same-chirality contractions vanish. The free reflected pairing of the
two bilinears is therefore diagonal in the charged basis. For the
alternating spin tensor with entries $+1,-1$, the two
components give $\lambda_1\lambda_2-\lambda_2\lambda_1=2\lambda_1\lambda_2$. The adjoint reverses the two slots. The
ordered two-field Wick rule gives the determinant of the two-by-two
pairing, multiplied by $2^2$ from the two alternating tensors and by
three from the color sum. Any fixed factors in the definition of the
bilinear multiply this by the square of their modulus. Both entries are nonzero at strictly
separated reflected points and positive by the adjoint pairing.
Narrow positive profiles at those points retain full rank by continuity.
This lets one choose $h$ above.

### Which limit passes to a sector?

Fix a normalized word and the same word reflected and translated by
a positive heat time. Place the first cluster strictly inside a half by
translating it, preserving the descending order. Write $Y_q$ for its
vector in the averaged theory, $H$ for the Hamiltonian, $E$ for the
projection onto translation-invariant vectors, $c_q$ for its scalar
reading in each sector, and $c_0$ for the free value. Use the same
probability law in the two readings. If central disintegration gives
$\int|c_q|^2=\|EY_q\|^2$, the ordinary mean tends to $c_0$, and the
reflected double word converges at each fixed $T>0$, then

$$
\begin{aligned}
\int |c_q-c_0|^2
&\le\|e^{-Ta_q H}Y_q\|^2
 -2\operatorname{Re}\left(\bar c_0\int c_q\right)+|c_0|^2,\\
\limsup_q\int |c_q-c_0|^2
&\le\|e^{-T H_0}Y_0\|^2-|c_0|^2 .
\end{aligned}
$$

Here $H_0,Y_0$ are the free Hamiltonian and free word vector. The
right side tends to zero as $T\to\infty$ by the positive spectrum and
unique free vacuum. For a finite family of readings select a common
subsequence with the sum of their squared errors in mean at most
$2^{-j}$ at the $j$-th member. The sum over $j$ is integrable, hence
each error tends to zero almost everywhere. Include the one-field
readings before subtracting sector means. A single mean in the averaged
state would leave the covariance of the sector means in the answer.

For this test the fixed reflected matrix and its subwords suffice.
[The all-profile argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/18d7a830358f7ff2000460fe08fa192d3bf68301/n1/research/native_referee_trajectory_sector_packet105_20261230/U10-actual-original-all-profile-reflected-Short-variance-Hilbert-tensor-sector-cumulant-subsequence-dec30.md)
requires the stronger uniform seminorm estimates for the larger family.
The estimates must hold on the lattice used in the article.

## A free four-point function that fails Wick factorization

It is the elementary gauge and gluino fields that are Gaussian in the
free comparison in Step 22. Their color singlet product need not be
Gaussian. We can check this directly at four separated **Minkowski**
points, so no interchange of analytic continuation and a scaling limit
is needed for this example.

Take $F_{12}$ and the gluino components $0,3,0,3$ in the
[spin ordering of the target](../formal/overlay/Paper/Target.lean).
All four spatial positions are zero. The times in product order are
$3,2,1,0$ in the same units. For one fixed color let $G(t)$ denote
the free massless $F_{12}$ two-point function and $S(t)$ the
$\lambda_0,\lambda_3$ two-point function at positive time separation
$t$ along this line.

### Propagator entries

Off the light cone the massless scalar two-point function on this
timelike region is $\Delta(t,\mathbf x)=\Delta(1,0)/(t^2-|\mathbf x|^2)$.
Indeed the positive-energy shell integral at $\mathbf x=0$ has radial
factor $\int_0^\infty p\,e^{-(\epsilon+\mathrm i t)p}dp=(\epsilon+\mathrm i t)^{-2}$
with $\epsilon\downarrow0$. A boost to
the rest frame of the separation gives the formula at $\mathbf x\ne0$.
The two spatial curls of the gauge propagator remove longitudinal terms.
For the remaining transverse contribution the scalar derivative is

$$
-(\partial_1^2+\partial_2^2)\Delta(t,0)
=-4\Delta(1,0)t^{-4}.
$$

For the massless spinor the spatial derivatives vanish on the line,
$\partial_t\Delta(t,0)=-2\Delta(1,0)t^{-3}$, and the time numerator
with two Majorana indices uses
[the charge matrix $C$](../formal/overlay/Paper/Symmetry.lean).
In the displayed basis,

$$
\gamma^3 C=
\begin{pmatrix}
0&0&0&-1\\
0&0&1&0\\
0&1&0&0\\
-1&0&0&0
\end{pmatrix}.
$$

In particular $03$ and $30$ have the same entry, and $00,33$ vanish.
The two nonzero propagators obey
$G(t)=G(1)t^{-4}$ and $S(t)=S(1)t^{-3}$, with $G(1)S(1)\ne0$.
Retaining their unit-separation values keeps all field factors and the
Majorana sign in the result.

### Color and fermion signs

At position $j$ let $X_j$ be the color contraction of the indicated
$F_{12}$ and $\lambda$ component as in the article. Denote by
$G_\pi$ and $S_\tau$ the products of the two one-color propagators
for the gauge pairing $\pi$ and the spinor pairing $\tau$, respectively.
The spin labels remain attached to their original positions. The three
columns below give the fermion sign and the two ratios.

| Pairing of positions | Sign | $G_\pi/G(1)^2$ | $S_\pi/S(1)^2$ |
|---|---:|---:|---:|
| $(12)(34)$ | $+1$ | $1$ | $1$ |
| $(13)(24)$ | $-1$ | $1/256$ | $0$ |
| $(14)(23)$ | $+1$ | $1/81$ | $1/27$ |

For equal pairings the color labels on each of two pairs are free,
giving $3^2=9$. For unequal pairings the union is a single cycle, so
all four colors coincide and there are only three choices. Wick's rule
for the elementary fields therefore gives

$$
\begin{aligned}
&\langle X_1 X_2 X_3 X_4\rangle
-\langle X_1 X_2\rangle\langle X_3 X_4\rangle
+\langle X_1 X_3\rangle\langle X_2 X_4\rangle
-\langle X_1 X_4\rangle\langle X_2 X_3\rangle\\
&=3\sum_{\substack{\pi\ne\tau\\\text{pairings of four positions}}}
  \operatorname{sgn}(\tau)\,G_\pi S_\tau\\
&=3G(1)^2 S(1)^2\left[
  \frac1{256}+\frac1{81}+\frac{1+1/256}{27}\right]
=\boxed{\frac{277}{1728}G(1)^2 S(1)^2}\ne0 .
\end{aligned}
$$

### Why the article obtains 65/576

At **all four** insertions use the sum of components $0$ and $3$.
Its time numerator with $C^{-1}$ is
$(1,0,0,1)\gamma^3 C^{-1}(1,0,0,1)^T=2$.
The unit-separation propagator $c_F$ for this row already includes
that factor. Let $c_B$ denote the corresponding gauge propagator at unit
separation. The three spin products in units of $c_F^2$ now have
magnitudes $1,1/64,1/27$. For common time spacing $\epsilon>0$, the
mismatched pairings therefore give

$$
\begin{aligned}
&3c_B^2 c_F^2\epsilon^{-14}
\left[\left(\frac1{256}+\frac1{81}\right)
-\frac1{64}\left(1+\frac1{81}\right)
+\frac1{27}\left(1+\frac1{256}\right)\right]\\
&=\boxed{\frac{65}{576}c_B^2 c_F^2\epsilon^{-14}} .
\end{aligned}
$$

The alternating choice sets the middle pairing to zero. The
[exact color sum](check_finite.py) checks both answers independently
by enumerating all $3^4$ color assignments. In descending Euclidean
time the same ratios hold, with the unit-separation constants evaluated
there. Each term contains two gauge and two fermion propagators.

Every difference of points remains timelike on small disjoint
neighborhoods. The expressions are smooth there. Choose the neighborhoods
so that the change of the displayed difference is less than half its
absolute value at the centers. Smearing each point with a nonnegative
smooth bump of integral one supported in its neighborhood preserves a
nonzero result by the triangle inequality. These bumps are Schwartz
tests as required in `Interacting`.

## What this reduces Step 22 to

Use these same four tests. In a proposed sector scale each field with
its own factor, using exactly the same factor in its two-point and
four-point functions. If the six two-point functions and the four-point
function so obtained converge to their free composite values, the
displayed difference converges to the nonzero smeared difference.
If Wick factorization held for all tests in that sector, every scaled
difference would be zero, since each term uses each factor once.
Thus this finite set of limits suffices for the second property.

[`Interaction.criterion`](../formal/overlay/Paper/Interaction.lean)
also permits a finite linear combination of literal fermionic fields
at each position, with scale-dependent coefficients. Each of the four
slots occurs once in every term of the Wick difference. Expanding the
finite sums shows that an exact identity on literal fields would persist
under these changes of basis.

The Lean hypothesis about the seven limits concerns Minkowski tests.
The article's **Euclidean** alternative uses a different implication.
If the Wick identity held on all literal Minkowski tests, it would hold
as an identity of tempered four-point distributions. Each product uses
disjoint pairs of variables in field order. Its Fourier–Laplace
continuation exists on the same ordered tube as the four-point function,
since each difference for a pair with first index smaller lies in that
tube's time order. Boundary uniqueness then transfers the identity to
the strictly ordered Euclidean profiles. A nonzero Euclidean limit
therefore suffices by contradiction. This does not infer convergence
of Minkowski data from convergence on Euclidean profiles.

Neither this convergence nor the scalar logarithmic estimate above
has been derived here for the interacting lattice sequence. Both need
sector-wise control. A vacuum average does not give it.
