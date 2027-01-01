# Polynomial two-point identities down to zero mass

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We give a way to preserve **all**
polynomial two-point identities needed at once, including rigid
Ward identities, without differentiating a spectral integral at
zero momentum. Its only exceptional input concerns the nonzero
light cone. The [current multiplet calculation](cone-completion.md)
supplies this input on the low multiplet even when the axial
current itself has such a contribution.

Use the massless four-sign AP construction with its own vacuum
and saturations, cutoff limit at fixed period followed by the
selected period limit. Assume the pre-threshold product and
physical operator results, in particular zero energy and
[Operators, Theorems 1–4](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md)
with their analytic inputs. The separated Euclidean two-point
functions give the positive-energy measures by continuation.
Use centered columns on the selected vacuum. We will work
directly with the original two-point functions, without
disintegrating the state.

## 1. Statement

Let $C$ be a finite collection of completed two-point
distributions, with all components, in relative Euclidean
momentum. We use a fixed ordering, so positive time
difference means one fixed order in the continued matrix
element. Write $p$ for real Fourier momentum and $t=|p|^2$.
Field derivatives multiply by $d=\mathrm i p$ on the first
field and $-d$ on the second. Change both signs for derivatives
on tests. Suppose
\[
                          A(d)C=b(d)                                 \tag{1}
\]
for any given collection of polynomial rows, where $b$ is
polynomial. Thus the residual in position space is supported
at coincidence. Require that scalar components of $C$ have
finite-dimensional span under proper rotations after adjoining
their orbits. This holds if their separated continuations are
covariant on a finite multiplet. Indeed extend the covariant
distribution by averaging any given extension, in a finite
tensor representation. The difference has point support
and hence a polynomial Fourier transform. Temperedness
here follows from the translated cube bounds on the products
and summation against Schwartz seminorms.

Suppose there is a tensor $H$ on $p\ne0$ consisting of polynomial
numerators divided by $t$, with the following two properties.

* $A(d)H=0$ on that open set.
* In the fixed time order its continuation agrees with the
  **restriction** of the two-point spectral measures to
  $k^0=|\mathbf k|>0$. Take the usual locally integrable
  extension of $1/t$ at the Euclidean origin. A polynomial
  numerator is continued by the same field derivatives.
  Terms supported at coincident positions play no role in
  this condition.

Then there is a single vector $U$ of formal power series at
$p=0$ satisfying $A(d)U=b(d)$. Moreover this works simultaneously
for all rows of (1) annihilating the same $H$. It commutes with
taking derivatives and with constant linear changes of labels.
If all fields in the list have zero projection on the nonzero
light cone, take $H=0$. It is also enough that just one leg in
each pair have zero projection there. The assertion is
unchanged by zero-energy atoms at total momentum zero.

If the equations are homogeneous in the budget sense, i.e.
a term of order $j$ in a row of budget $h$ uses an unknown
with budget $h-j$, retain each entry of $U$ only through
its own budget. When $\deg b\le h$, these finite polynomials
satisfy (1) exactly. This is the version used for local
changes. Where homogeneous lifts are needed the equality
of budgets must be checked on the lifted entries.

## 2. The only radial division needed

Restrict $C-H$ to $p\ne0$. Each component is a sum
\[
                      \sum_{\ell,m} P_{\ell m}(p) f_{\ell m}(t)      \tag{2}
\]
with finitely many terms, homogeneous harmonic polynomials
$P_{\ell m}$ of degree $\ell$ and distributions $f_{\ell m}$
on $(0,\infty)$. This follows by angular projection on the
unit three-sphere. For clarity, angular convolution by a smooth
approximate identity is invertible on the finite rotation
span once sufficiently close to the identity. Thus the
angular dependence is smooth there. The spherical Laplacian
acts on a finite space, so only finitely many eigenvalues
occur. The harmonics of order $\ell$ are obtained by removing
traces in degree $\ell$, with eigenvalue $-\ell(\ell+2)$,
and span by polynomial approximation on the sphere. They
are irreducible for proper rotations, since in spin coordinates
the traceless tensors give the separately symmetric $\ell$
undotted and $\ell$ dotted indices, of dimension $(\ell+1)^2$.
This is the full harmonic dimension by trace subtraction.
Division by the radial power on the punctured interval causes
no problem.

Use a basis in each angular degree. Every term
$\ell_0(p)^\ell f_{\ell m}(t)$ with
$\ell_0(p)=p_1+\mathrm i p_2$ can be isolated by linear
combinations of rotations of the components. Indeed the
matrix units within each irreducible summand are given by
integrating its conjugate matrix coefficients against the
rotation action, by orthogonality. Such integrals belong to
the finite linear span. Equivalently, first separate the
Laplacian eigenvalues and use the raising and lowering
matrices on each of the two symmetric spin powers. The
rotations of separated components are constant combinations
of the multiplet components. For this argument take the
multiplet of $C-H$ rotation covariant at separation with
the same tensor action on the matching residues. More
generally include the rotated components among the data
with the same absence of a cone term in their difference.

Let $E$ be the $\mathbb C[t]$-span of all radial coefficients
and $1$. Then
\[
                               1\notin t E .                         \tag{3}
\]
Indeed otherwise a finite combination gives $1/t$. Multiply
by $\ell_0(p)^L$ with $L$ at least every harmonic degree
used. By the isolation just proved, a polynomial combination
of the two-point differences and polynomials is
$\ell_0(p)^L/t$ on $p\ne0$. Extending to all Euclidean momenta
adds at most a distribution supported at $p=0$, hence a
polynomial in position space. Restrict to nonzero spatial
momentum on a compact set away from zero and positive time
difference. The last polynomial disappears, as do the
coincident terms from polynomial Fourier transforms.

On that region the right side in time and spatial momentum
is, up to the common Fourier convention,
\[
       (p_1+\mathrm i p_2)^L\,\frac{e^{-\tau|\mathbf p|}}{2|\mathbf p|},
                          \qquad \tau>0 ,
\]
by integration of the fourth Fourier variable. It has a
nonzero measure on the light cone. The left side has none.
Indeed each polynomial derivative on separated fields just
multiplies its spectral measure by the continued symbol.
These measures are locally finite with polynomial growth
in the distributional sense, by positivity and polarization
of tempered field two-point functions. The same assertion
for $H$ follows directly from the displayed kernel.
Uniqueness of the Laplace transform here follows by testing
in spatial momentum, continuing in $\operatorname{Re}\tau>0$
and taking the Fourier transform on any vertical line.
This proves (3) without an estimate on the mass spectrum
approaching the cone.

## 3. A linear choice of coefficients

Multiplication by $t$ is injective on the punctured interval.
By (3) choose a vector complement $E_0$ to $tE$ containing
$1$. Choose a linear functional $j$ on $E_0$ with $j(1)=1$.
Write successively $f_n=c_n+t f_{n+1}$, starting at $f_0=f$,
with $c_n\in E_0$ and $f_{n+1}\in E$. Then
\[
                \Pi f=\sum_{n\ge0} j(c_n)t^n
\]
fixes polynomials and commutes with multiplication by $t$.
No convergence of this series is needed. Apply this same
map to all coefficients in (2). Multiplying a harmonic by
$p_i$ gives its harmonic part plus $t$ times a harmonic of
one lower degree. For instance the latter harmonic is
$\partial_iP_\ell/(2\ell+2)$ in four dimensions. This
proves commutation with **every** momentum component.
The map respects all constant tensor operations and
rotations. In particular
\[
                  U=\Pi(C-H),\qquad A(d)U=\Pi b=b .
\]
The budget assertion follows by projecting each row through
degree $h$. Real structures and finite permutation symmetries
can equivalently be imposed by averaging the final solution
of the joint equations when the system is invariant.

The choice on $E_0$ is noncanonical. Neither positivity of
the local numbers nor a spectral inverse moment is being
used. A scalar function $1/t$ with the equation $t C=1$
would invalidate (3) without the restriction on the cone.
We do not extend this two-point construction to several
independent momenta by acting separately on the legs.
