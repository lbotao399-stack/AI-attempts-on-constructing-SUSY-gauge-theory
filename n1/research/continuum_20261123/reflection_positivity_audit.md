# Reflection positivity at the first nonperturbative step

Audit of the native four-dimensional, untwisted, pure `N=1 SU(2)` regulator at
commit `28125645cc2bddb0dd1553714eef54a1ef6475e2`.

## 1. What finite-volume positivity establishes

The repository proves positivity of the oriented Majorana Pfaffian and strict
positivity of the finite-volume partition function on the fundamental
admissible domain. Those statements do not establish reflection positivity.
The latter is an inequality involving observables on opposite time halves,
not merely the sign of a density.

The native gauge action in `n1/gauge_block.md` is

$$
 S_g[U]=\frac12\|F_{\nabla'}\|^2+
          \frac12\|L_{s,U}P\|^2,
 \qquad
 \nabla'=\nabla^0-K_{\nabla^0}\mathrm d_{\nabla^0}^{*}F_{\nabla^0}.
$$

Its two nonnegative summands are nonlocal in time, although exponentially
local. A nonnegative action or positive real-momentum Hessian supplies no
factorization across a reflection plane. The Schur-complement formula in
`n1/blocked_gluino.md`, its exact Ginsparg--Wilson identity, and its inverse
bound likewise do not supply that factorization.

The hard fundamental restriction has a separately computable obstruction.
This obstruction concerns the restriction by itself. Because the native
gauge action is not a one-plaquette action, it is not by itself a proof that
the complete native measure fails reflection positivity.

## 2. An explicit negative eigenvalue for every fundamental hard cap

Write a conjugacy class of `SU(2)` by its two fundamental eigenvalues
$e^{\mathrm i\theta},e^{-\mathrm i\theta}$, where
$0\leq\theta\leq\pi$. Normalized Haar integration of a class function is

$$
 \int_{SU(2)}f(U)\,\mathrm dU
 =\frac2\pi\int_0^\pi f(\theta)\sin^2\theta\,\mathrm d\theta.
$$

For the irreducible representation of dimension $n+1$, its character is
$\chi_n(\theta)=\sin((n+1)\theta)/\sin\theta$. These characters have
unit squared norm for the displayed Haar integral.

The native fundamental admissibility radius is

$$
 \|1-U\|<\varepsilon/2
 \quad\Longleftrightarrow\quad
 \theta<r,
 \qquad r=2\arcsin(\varepsilon/4).
$$

For the allowed $0<\varepsilon<1/30$, one has $0<r<\pi/2$.
The character coefficient of the hard cap $\mathbf1_{\theta<r}$ is,
for every integer $n\geq1$, exactly

$$
\begin{aligned}
 \int_{SU(2)}\mathbf1_{\theta<r}\chi_n(U)\,\mathrm dU
 &=\frac2\pi\int_0^r\sin\theta\sin((n+1)\theta)\,\mathrm d\theta\\
 &=\frac1\pi\left(
 \frac{\sin(nr)}n-\frac{\sin((n+2)r)}{n+2}\right)\\
 &=\frac{2\{\sin((n+1)r)\cos r
 -(n+1)\cos((n+1)r)\sin r\}}
 {\pi n(n+2)}.
\end{aligned}
$$

Choose the integer $N=\lceil2\pi/r\rceil$. Then
$0\leq Nr-2\pi<r$, so
$\sin(Nr)\leq\sin r$ and $\cos(Nr)\geq\cos r$. Consequently

$$
 \boxed{\displaystyle
 \int_{SU(2)}\mathbf1_{\theta<r}\chi_{N-1}(U)\,\mathrm dU
 \leq-\frac{2\sin r\cos r}{\pi(N+1)}<0.}
$$

Consider the one-time-plaquette kernel
$\mathbf1_{\theta(U^{-1}V)<r}$ on two copies of `SU(2)`.
Convolution acts on $\chi_{N-1}$ by the preceding coefficient divided
by its representation dimension $N$. Since
$\int|\chi_{N-1}|^2=1$, the reflected quadratic form is

$$
 \int\!\mathrm dU\,\mathrm dV\,
 \overline{\chi_{N-1}(U)}
 \mathbf1_{\theta(U^{-1}V)<r}\chi_{N-1}(V)
 \leq-\frac{2\sin r\cos r}{\pi N(N+1)}<0.
$$

Thus the hard cap itself does not have a positive transfer kernel, at every
radius permitted by the native construction. This is an exact inequality;
no numerical search for a negative character coefficient is required.

For the exact check $r=\pi/q$, $q\geq3$, the choice $N=2q$ gives

$$
 \int\mathbf1_{\theta<\pi/q}\chi_{2q-1}\,\mathrm dU
 =-\frac{4q\sin(\pi/q)}{\pi(4q^2-1)}<0.
$$

Creutz's no-go theorem concerns nonnegative single-plaquette weights that
are analytic in a neighborhood of the identity and vanish on an open
region of the group. The analyticity hypothesis matters. It should not be
omitted when citing that theorem. [1, equations (1)--(6)]

## 3. A compactly supported, positive-transfer gauge weight

There is a direct repair of the *pure-gauge weight*. It keeps `SU(2)` links
and can be coupled to precisely the same adjoint Majorana matrix, but it
does not inherit the native action's finite-spacing Ward calculations.
The candidate regulator uses the smooth cap at the end of this section.
The polynomial cap first displayed below is an exactly integrable test of
the construction and has only finite regularity.

Choose $0<r<\pi/2$ with $2\sin r<\varepsilon/2$. Define the class
function

$$
 f_r(\theta)=
 \begin{cases}
  (\cos\theta-\cos r)^2,&0\leq\theta<r,\\
  0,&r\leq\theta\leq\pi.
 \end{cases}
$$

Its normalized group autocorrelation is

$$
 w_r(U)=
 \frac{\displaystyle\int f_r(V)f_r(U^{-1}V)\,\mathrm dV}
 {\displaystyle\int f_r(V)^2\,\mathrm dV}.
$$

The denominator is strictly positive. The numerator is nonnegative, and
Cauchy--Schwarz gives $0\leq w_r(U)\leq1$, with $w_r(1)=1$.
The group geodesic triangle inequality and an open neighborhood of the
geodesic midpoint give the exact support statement

$$
 w_r(U)>0\quad\Longleftrightarrow\quad\theta(U)<2r.
$$

Every plaquette of positive weight therefore satisfies
$\|1-U\|<2\sin r<\varepsilon/2$.

### Complete character calculation

For brevity in the following two explicit formulas only, write
$c=\cos r$. Define $\sin(0r)/0=r$, its continuous value. The
coefficient of $\chi_n$ in $f_r$, for every $n\geq0$, is

$$
\begin{aligned}
 a_n=\frac1\pi\Bigg\{&
 \left(c^2+\frac14\right)
 \left[\frac{\sin(nr)}n-
             \frac{\sin((n+2)r)}{n+2}\right]\\
 &-c\left[\frac{\sin((n-1)r)}{n-1}-
             \frac{\sin((n+3)r)}{n+3}\right]\\
 &+\frac14\left[\frac{\sin((n-2)r)}{n-2}-
             \frac{\sin((n+4)r)}{n+4}\right]\Bigg\}.
\end{aligned}
$$

Indeed,
$(\cos\theta-c)^2\sin\theta
=(c^2+1/4)\sin\theta-c\sin2\theta+(1/4)\sin3\theta$,
after which each term integrates by the sine product identity.
Character orthogonality gives

$$
 \chi_n*\chi_m=\frac{\delta_{nm}}{n+1}\chi_n,
 \qquad
 w_r(U)=
 \frac{\displaystyle\sum_{n=0}^{\infty}
                \frac{a_n^2}{n+1}\chi_n(U)}
      {\displaystyle\int f_r(V)^2\,\mathrm dV}.
$$

Every coefficient of $w_r$ is nonnegative. Absolute uniform convergence
follows from $|\chi_n(U)|\leq n+1$ and Parseval's identity
$\sum_n a_n^2=\int f_r^2$. Equivalently, for every finite set
$U_j\in SU(2)$ and complex numbers $z_j$,

$$
 \sum_{i,j}\overline{z_i}\,w_r(U_i^{-1}U_j)z_j
 =\frac{\displaystyle\int
        \left|\sum_jz_jf_r(U_j^{-1}V)\right|^2\,\mathrm dV}
       {\displaystyle\int f_r(V)^2\,\mathrm dV}\geq0.
$$

This identity also proves positivity without using a character expansion.

For any real $\beta\geq0$, the weight

$$
 W_{\beta,r}(U)
 =\exp\!\left[\beta\left(\tfrac12\operatorname{Tr}U-1\right)\right]
       w_r(U)
$$

has the same support and nonnegative character coefficients. To see this,
$\operatorname{Tr}U=\chi_1(U)$; every coefficient in
$\sum_{m\geq0}(\beta/2)^m\chi_1(U)^m/m!$ is nonnegative by tensor
product multiplicities. Multiplication with the nonnegative character
expansion of $w_r$ preserves this property. The constant factor
$e^{-\beta}$ is positive.

The lattice pure-gauge density $\prod_p W_{\beta,r}(U(p))$ consequently
has the usual positive character decomposition at every plaquette crossing
a reflection plane. Plaquettes inside a half-lattice factor into a function
and its reflection; integration over the two halves yields sums of absolute
squares. This proves the pure-gauge reflection inequality on the usual
reflection-compatible lattices and boundary conditions. It is not a
statement about the coupled Majorana expectation.

### Exact local quadratic coefficient

Set

$$
\begin{aligned}
 I_0(r)
 &=\int_0^r(\cos\theta-\cos r)^4\sin^2\theta\,\mathrm d\theta\\
 &=\frac{r(120\cos^4r+180\cos^2r+15)
 -\sin r(8\cos^5r+194\cos^3r+113\cos r)}{240},\\
 I_1(r)
 &=4\int_0^r(\cos\theta-\cos r)^2\sin^4\theta\,\mathrm d\theta\\
 &=\frac{r(90\cos^2r+15)
 +\sin r(4\cos^5r-28\cos^3r-81\cos r)}{60}.
\end{aligned}
$$

Both integrals are strictly positive. For a unit speed one-parameter
subgroup, denoted $U(t)$ with eigenvalues $e^{\pm\mathrm it}$, the
normalized Haar Dirichlet integral is $2I_1(r)/\pi$. Rotational symmetry
shares that integral equally among the three generators. Integration by
parts in the autocorrelation therefore gives the exact derivatives

$$
 w_r'(0)=0,\qquad
 w_r''(0)=-\frac{I_1(r)}{3I_0(r)},\qquad
 \left.\frac{\mathrm d^2}{\mathrm dt^2}
      [-\log W_{\beta,r}(U(t))]\right|_{t=0}
 =\beta+\frac{I_1(r)}{3I_0(r)}>0.
$$

For completeness, the exact remainder form on any interval inside
$(-2r,2r)$ is

$$
 -\log W_{\beta,r}(U(t))
 =\frac12\left(\beta+\frac{I_1(r)}{3I_0(r)}\right)t^2
 +\frac1{6}\int_0^t(t-s)^3
       \frac{\mathrm d^4}{\mathrm ds^4}
       [-\log W_{\beta,r}(U(s))]\,\mathrm ds.
$$

The odd derivatives at zero vanish because the weight is invariant under
inversion. This establishes a positive Yang--Mills quadratic coefficient,
but does not prove universality or existence of a nontrivial continuum limit.

The polynomial cap used for the explicit calculation gives four continuous
derivatives of the autocorrelation; it need not give an analytic action.
If derivatives of every order are required, replace the cap function by

$$
 f_r^{\mathrm{smooth}}(\theta)=
 \begin{cases}
 \exp\!\left[-\dfrac{1-\cos r}{\cos\theta-\cos r}\right],&\theta<r,\\
 0,&\theta\geq r.
 \end{cases}
$$

It and all its derivatives vanish at the support boundary. The identical
autocorrelation, support, and nonnegative-character proofs apply.
This yields a smooth positive-transfer weight with a positive quadratic
coefficient. It cannot be analytic near the identity, by the stated
analyticity-dependent no-go theorem. This distinction is required; merely
asserting that smoothness and analyticity are interchangeable would be false.

For this actual smooth cap, define its positive shape coefficient by

$$
 k_r=\frac{\int_0^r[f_r^{\mathrm{smooth}\,\prime}(\theta)]^2
                         \sin^2\theta\,\mathrm d\theta}
             {3\int_0^r[f_r^{\mathrm{smooth}}(\theta)]^2
                         \sin^2\theta\,\mathrm d\theta}>0.
$$

In the standard SU(2) Wilson bare-coupling normalization, choose
$\beta=4/g^2-k_r$ for $0<g^2\leq4/k_r$. The positive-character
condition $\beta\geq0$ then holds, and the exact quadratic derivative is

$$
 \left.\frac{\mathrm d^2}{\mathrm dt^2}
 [-\log W_{\beta,r}(U(t))]\right|_{t=0}=\frac4{g^2}.
$$

This specifies the bare quadratic normalization exactly. It is not a
renormalization-group estimate or a continuum convergence assertion.

## 4. Vanishing boundary flux for the smooth candidate

Use the smooth cap, and choose its radius with the strict margin
$2\sin r<\varepsilon/2$. The smooth autocorrelation is globally smooth
on `SU(2)`: differentiating under the group integral is justified by
compactness and smoothness of both factors. It is zero on the open set
$\theta>2r$. Every derivative at $\theta=2r$ is consequently zero
by continuity. The Wilson factor is smooth and never zero, so it does not
alter this conclusion.

On a fixed finite lattice, the set on which every plaquette has
$\theta\leq2r$ is compact and lies strictly inside the open native
fundamental domain. The original reconstruction and Majorana matrix are
smooth on an open neighborhood of that compact set. Every coefficient of
the finite Grassmann polynomial

$$
 \left[\prod_p W_{\beta,r}(U(p))\right]
 \exp[-\tfrac12\chi^T C D[U]\chi]\,\mathcal O(U,\chi)
$$

therefore extends by zero to a smooth function on the entire compact link
manifold, for every smooth polynomial insertion $\mathcal O$.
Here $\mathcal O$ is the observable being inserted. Work before replacing
Grassmann integrals by propagator inverses; at zero modes the original
Berezin coefficients remain smooth even if an individual inverse does not.

For any right-invariant link derivative $D_I$, normalized Haar
invariance gives the exact finite-dimensional integration-by-parts identity

$$
 \int_{SU(2)^{\text{number of links}}}
    D_I\!\left\{
     \int[\mathrm d\chi]\,
      \left[\prod_pW_{\beta,r}(U(p))\right]
      e^{-\frac12\chi^TC D[U]\chi}\mathcal O(U,\chi)
    \right\}[\mathrm dU]=0.
$$

There is no surface term at an admissibility boundary. General smooth link
vector fields obey the corresponding identity with their Haar divergence.
The smooth weight's variation still contributes to the integrand. Thus the
absence of a boundary flux is not, by itself, a supersymmetry Ward identity.

This lemma also applies if a smooth native gauge factor is retained and
multiplied by the cutoff. In that case the pure-gauge reflection-positivity
proof does not transfer: a general native gauge factor is not known to
belong to the positive reflection cone.

## 5. What this repair preserves, and what remains unproved

Couple the smooth repaired gauge weight to the repository's existing massless
adjoint Majorana operator. Its matrix is unchanged on the now smaller
admissible domain. Therefore its exact Ginsparg--Wilson relation, zero-mode
isomorphism, real-adjoint measure construction, exponential locality bound,
and nonnegative Pfaffian persist. The noncommuting small backgrounds used
in `n1/constant_quartic.md` have all plaquettes in the strict interior of
the repaired domain and an invertible Majorana matrix. The full partition
function is again strictly positive and finite on every finite lattice.

This candidate uses the target `SU(2)` gauge field and one adjoint Majorana
field, with no extra propagating fields. It is a candidate regulator for
the same continuum target. A common universality class has **not** been
proved. In particular, changing the native gauge action changes its free
mass shell and the Ward identities that were matched specifically to that
action; those finite-spacing calculations cannot be carried over.

Multiplying a reflection-positive gauge measure by an arbitrary positive
Pfaffian does not preserve reflection positivity. One must prove the
reflected gauge-and-Grassmann quadratic form directly, or construct a
reflection-compatible joint blocking from a reflection-positive parent
theory. The current covariant reconstruction and Schur complement do not
identify such a parent interacting measure. Exponential locality of a
blocking is weaker than preservation of the positive-time observable algebra.

The domain-wall alternative does not by itself remove this gap. The free
overlap reflection-positivity proof extends to free Majorana fields.
Its five-dimensional argument includes regulator fields. With gauge
interactions, the bosonic Pauli--Villars term used there fails reflection
invariance because the temporal and spatial covariant differences do not
commute. The source explicitly leaves the interacting extension unresolved;
it does not prove that the final overlap theory violates positivity.
[2, sections IV and VI]

There is also a boundary-condition distinction. The repository uses
periodic gluinos in time, whereas the cited finite-volume reflection theorem
uses antiperiodic time boundary conditions. A periodic fermion functional
represents a supertrace. For a single fermionic oscillator of energy
$E>0$ on a time circle of length $T>0$, its normalized expectation
of the occupation operator is

$$
 \frac{\operatorname{Tr}((-1)^{\text{fermion number}}e^{-T H}
                   \,\text{occupation})}
      {\operatorname{Tr}((-1)^{\text{fermion number}}e^{-T H})}
 =-\frac{e^{-TE}}{1-e^{-TE}}<0.
$$

This is compatible with a positive physical Hilbert space. For an existence
argument, specify antiperiodic time or open reflection-compatible boundaries,
or prove positivity in the infinite-time vacuum limit. Do not interpret a
periodic-time supertrace failure alone as a failure of unitarity.

## 6. Exact next assertion needed for the native target

One must establish, for the chosen reflection and a boundary prescription
appropriate to reconstruction,

$$
 \int [\mathrm dU]\,[\mathrm d\chi]\,
   e^{-S_g[U]-\frac12\chi^T C D[U]\chi}
   \overline{\text{reflected positive-time observable}}\,
   \text{positive-time observable}\ \geq0,
$$

with the standard antilinear, order-reversing reflection on Grassmann
observables. The displayed expression indicates the missing inequality;
the bar must not be interpreted as replacing that fermionic reflection.
Alternatively, prove that any violations at finite lattice spacing vanish
in the continuum Schwinger functions with uniform bounds. Neither is a
consequence of a nonnegative Pfaffian.

The character calculation above closes the pure-gauge cap issue and gives
an admissible positive-transfer replacement. It does not close the full
four-dimensional supersymmetric existence problem.

Reviewed independently by **Codex positivity reviewer**, 23 November 2026.

## Primary references

1. M. Creutz, *Positivity and topology in lattice gauge theory*,
   Physical Review D 70, 091501 (2004),
   <https://arxiv.org/html/hep-lat/0409017v2>.
   The hypotheses explicitly restrict to one-plaquette pure-gauge weights
   analytic near the identity.
2. Y. Kikukawa and K. Usui, *Reflection Positivity of Free Overlap Fermions*,
   Physical Review D 82, 114503 (2010),
   <https://arxiv.org/pdf/1005.3751>.
   Section IV treats Majorana fields; section VI identifies the
   gauge-dependent Pauli--Villars obstruction in that proof strategy.

