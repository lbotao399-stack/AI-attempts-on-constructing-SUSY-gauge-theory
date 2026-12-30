# What the interaction test measures

[Article, property (c) and Step 22](main.tex) · [`QuantumTheory.twoPoint` and `Interacting`](../formal/overlay/Paper/Target.lean)

The article tests a connected two-point function $G(r)$ at a positive
Euclidean time separation $r$. Lean tests **two smeared fields** in
Minkowski space. Each test function is rescaled without a compensating
Jacobian. In a positive-energy scalar sector the two tests exclude exactly
the same nonzero limits, with exponents related by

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

## What still needs proof

If in almost every sector $r^6(\log r)^2 G(r)$ has a strictly positive
finite limit in the article's fixed units, then $r^\alpha G(r)$ tends
to zero for $\alpha\ge6$ and to positive infinity for $\alpha<6$.
The latter follows by writing $r=e^{-t}$ and bounding
$e^{(6-\alpha)t}$ below by its third Taylor term for $t>0$.
The two tests would then both pass. Establishing the sector-wise
short-distance statement is the open dynamical part of Step 22.
An estimate on a vacuum average alone does not give that assertion.
