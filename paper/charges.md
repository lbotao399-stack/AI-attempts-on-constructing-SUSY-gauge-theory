# The charge limit on Schwartz words

[Steps 20 and 28](main.tex) · [`IsChargeSequence` and `Supersymmetry.charge`](../formal/overlay/Paper/Target.lean)

The two questions in Step 28 have different answers. A **finite**
graded commutator puts the charge of a local word in the target field
space. To identify the charge by integrating the current with a fixed
time profile, the remaining vacuum term needs an estimate. In three
space dimensions its matrix element between fixed Schwartz words is
bounded by a constant divided by the radius.

This is a conditional implication in a single sector. Here are the
inputs, so that one can check it without a construction of the sector.

* The vacuum $\Omega$ is translation invariant and even. Translations
  are strongly continuous. Use the convention
  $U(t,\mathbf x)=\exp(\mathrm i tH-\mathrm i\mathbf x\cdot\mathbf P)$
  with Hamiltonian $H\ge0$ and spatial momenta $\mathbf P$.
  The fields and their adjoints act on the common smooth domain
  $\mathcal D_\infty=\bigcap_{k\ge0}D(H^k)$. They are translation covariant
  and graded local. Two odd fields anticommute at spacelike separation.
* Use [the energy estimate (5)](../n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md).
  For each smeared field $\varphi_V(h)$ it bounds
  $\|(1+H)^k\varphi_V(h)\psi\|$ by a constant times
  $\|h\|_{(k+m)}\|(1+H)^{k+2m}\psi\|$. The norm of $h$ integrates in
  time the sum over unit spatial cubes of the suprema of finitely many
  derivatives. The integer $m$ and derivative orders are fixed for each
  field. Both this estimate and the following identity are needed for
  **every target field**, including the other components of $F\lambda$.
* The global charges $Q_\alpha,Q_\alpha^*$ annihilate $\Omega$. Use
  their energy form identity and the [local implementer identity (9)](../n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md).
  For a homogeneous local polynomial $A$ let $|A|$ be its fermion parity.
  The graded commutator is $[Q,A\}=QA-(-1)^{|A|}AQ$. If $A$ is supported
  in $|t|+|\mathbf x|<\varrho$ and the time smearing is supported in
  $[-\tau,\tau]$ with integral one, the charge localized with a spatial
  cutoff equal to one on a ball of radius greater than $2\varrho+\tau$
  obeys
  $[Q_\alpha(R,\eta),A\}=[Q_\alpha,A\}$ on $\mathcal D_\infty$.
  Use the corresponding identity for the adjoint current. The currents
  must be linear combinations of the target fields with the same
  normalization as the global charges.

[The sector argument](../n1/research/overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md)
uses these inputs after vacuum-energy selection. We do not assume any
estimate on the spectral density of the current, any mass gap or any
strong convergence of the localized charges.

## The cyclic space

Restrict the Hilbert space to the closed span of products of the target
fields applied to $\Omega$. For compactly smeared $A$ in this algebra,
choose one sufficiently large radius. Then

$$
Q_\alpha A\Omega
=Q_\alpha(R,\eta)A\Omega
 -(-1)^{|A|}A Q_\alpha(R,\eta)\Omega .
$$

Both terms are vectors made with target fields. This also works for
$Q_\alpha^*$, using its own localized current. Taking a weak limit
against a dense set would not suffice for this conclusion.

The trace of the mixed anticommutator gives, for a smooth vector $\psi$,

$$
\sum_{\substack{\alpha=1,2\\\text{spin components}}}
 \big(\|Q_\alpha\psi\|^2+\|Q_\alpha^*\psi\|^2\big)
=4\langle\psi,H\psi\rangle
\le4\|\psi\|\,\|H\psi\| .
$$

Multiply each Schwartz test by a smooth compact cutoff equal to one
on $|t|+|\mathbf x|\le L$ and supported in $|t|+|\mathbf x|<2L$,
obtained by dilation of a single function. Denote the resulting word
by $A_L$. In every fixed test norm above the discarded part is bounded
by $C_M L^{-M}$ for every positive integer $M$ and $L\ge1$.
Indeed the product rule gives a factor $L^{-j}$ on a cutoff derivative
of order $j$, and the remaining tail is bounded by integrating
$C_M(1+|t|+|\mathbf x|)^{-M-5}$ outside the ball, allowing for the
unit cubes. Telescoping the product and applying the energy estimate
from left to right gives

$$
\|(1+H)^k(A-A_L)\Omega\|\le C_{A,k,M}L^{-M}.
$$

The same estimate holds for adjoints in reversed order and products
of words. Applying the trace identity to $(A-A_L)\Omega$ proves
$Q_\alpha A_L\Omega\to Q_\alpha A\Omega$ and the adjoint assertion.
The limits lie in the closed target space. The span of Schwartz words
on $\Omega$ there is dense and invariant under the target fields and,
by covariance, under Poincaré transformations. This is an allowed
choice for the common domain in the target. The charges map that domain
into the Hilbert space. Their products need only be read as forms.

## A bound on the localized vacuum vector

Fix the charge component and the time function $\eta$. Write $J(f)$
here for the time component smeared with $\eta(t)f(\mathbf x)$.
The spatial profile $b$ and $\eta$ in `IsChargeSequence` are real.
They are smooth even though the definition only specifies that their
product is Schwartz. Evaluate the product at $\mathbf x=0$, then at
one time where $\eta$ is nonzero. Write $R$ for the actual radius,
which is the natural-number parameter plus one in Lean. Put
$b_R(\mathbf x)=b(\mathbf x/R)$, so $Q_\alpha(R,\eta)=J(b_R)$.
If $b=1$ on a ball of radius $c>0$, apply the local identity with
radius $cR$. Any difference of cutoffs further out is spacelike to
the local word and has zero graded commutator with it.

We first prove, for **any** fixed real smooth compact spatial profile $f$,

$$
\|J(f_R)\Omega\|^2+\|J(f_R)^\dagger\Omega\|^2\le C_f R ,
\qquad R\ge1 .
$$

Here $\dagger$ is the adjoint on the common domain. Use the real
symmetric positive form

$$
K(f,g)=\operatorname{Re}\langle\Omega,
 \{J(f)^\dagger,J(g)\}\Omega\rangle .
$$

For the spatial partition of unity choose translates $\chi_n$ of one
real smooth function supported in $[-1,1]^3$, with
$n\in\mathbb Z^3$. One obtains it by dividing a bump positive on
$[-1/2,1/2]^3$ by the sum of its translates. Graded locality gives
$K(\chi_n,\chi_m)=0$ for $|m-n|>2\sqrt3+2\tau$. Every row has sum zero.

$$
\sum_{\substack{m\in\mathbb Z^3\\\text{spatial cells}}}K(\chi_n,\chi_m)
=\operatorname{Re}\langle\Omega,
   \{J(\chi_n)^\dagger,Q_\alpha\}\Omega\rangle=0 .
$$

Indeed replace the sum of the profiles by a large cutoff identically
one throughout the causal range of the fixed cell. The difference
contributes zero by locality. Apply the local identity to the odd field
$J(\chi_n)^\dagger$, then use both vacuum equations. No infinite
constant smearing of a field has been taken.

For $c_n=f(n/R)$ the row sum and symmetry therefore give the exact formula

$$
\begin{aligned}
K\left(\sum_{\substack{n\in\mathbb Z^3\\\text{cells}}}c_n\chi_n,
       \sum_{\substack{m\in\mathbb Z^3\\\text{cells}}}c_m\chi_m\right)
&=-\frac12\sum_{\substack{n,m\in\mathbb Z^3\\\text{cell pairs}}}
     K(\chi_n,\chi_m)(c_n-c_m)^2 .
\end{aligned}
$$

At most $C_f R^3$ neighboring pairs contribute. Translations bound every
matrix entry by $K(\chi_0,\chi_0)$ in absolute value, and
$|c_n-c_m|\le\|\nabla f\|_\infty|n-m|/R$. The right side is bounded
by $C_f R$. The remaining profiles $\chi_n(f_R-c_n)$ and each of their
fixed derivatives are bounded by $C_f/R$. For order zero use the mean
value theorem on the cell. For positive orders use the product rule.
The energy bound on each cell gives a vacuum norm at most $C_f/R$ for
the field and its adjoint. Again only neighboring pairs contribute to
$K$, so the remainder has squared norm at most $C_f R^3/R^2$. The triangle
inequality for $K^{1/2}$ proves the claim.

In particular, $\mathbf P^2$ is the positive spatial Laplacian generator.
Differentiating the translated spatial tests twice gives

$$
(1+R^2\mathbf P^2)Q_\alpha(R,\eta)\Omega
=J((b-\Delta b)_R)\Omega,\qquad
\|(1+R^2\mathbf P^2)Q_\alpha(R,\eta)\Omega\|\le C_b R^{1/2},
$$

where $\Delta$ is the ordinary spatial Laplacian. This second use of
the estimate is why the profile $f$ did not have to be one at the origin.

## Odd words at small spatial momentum

Let $C$ be odd and supported in $|t|+|\mathbf x|<\varrho/2$.
For the spatial translate $C_{\mathbf x}$ of $C$, the operators
$C_{\mathbf x}^\dagger$ and $C_{\mathbf y}$ anticommute whenever
$|\mathbf x-\mathbf y|>\varrho$. Add a second nonnegative norm to
the square of a spatial average. For $h$ in both $L^1$ and $L^2$ of
three-space this gives

$$
\begin{aligned}
&\left\|\int h(\mathbf x) C_{\mathbf x}\Omega\,d^3x\right\|^2+
 \left\|\int\overline{h(\mathbf x)} C_{\mathbf x}^\dagger\Omega\,d^3x\right\|^2\\
&=\iint\overline{h(\mathbf x)}h(\mathbf y)
 \langle\Omega,\{C_{\mathbf x}^\dagger,C_{\mathbf y}\}\Omega\rangle
 \,d^3x\,d^3y\\
&\le\big(\|C\Omega\|^2+\|C^\dagger\Omega\|^2\big)
      \frac{4\pi\varrho^3}{3}\|h\|_2^2 .
\end{aligned}
$$

Interchange $\mathbf x,\mathbf y$ in the second norm. For a fixed
displacement the integral of $|h(\mathbf x)h(\mathbf x+\mathbf y)|$
is at most $\|h\|_2^2$. Integrate this bound only over the ball of
radius $\varrho$. The sign in the anticommutator is essential.

Use the spatial kernel $h(\mathbf x)=e^{-|\mathbf x|/R}/(4\pi R^2|\mathbf x|)$.
For $p=|\mathbf p|>0$ its Fourier multiplier and squared norm are

$$
\begin{aligned}
\int h(\mathbf x)e^{-\mathrm i\mathbf p\cdot\mathbf x}\,d^3x
&=\frac1{R^2p}\int_0^\infty e^{-r/R}\sin(pr)\,dr
=\frac1{1+R^2p^2},\\
\|h\|_2^2&=\frac1{4\pi R^4}\int_0^\infty e^{-2r/R}\,dr
=\frac1{8\pi R^3}.
\end{aligned}
$$

The multiplier at zero is one by integration. The spatial translations
therefore give

$$
\boxed{\displaystyle
\|(1+R^2\mathbf P^2)^{-1} C\Omega\|^2
\le\frac{\varrho^3}{6R^3}
       \big(\|C\Omega\|^2+\|C^\dagger\Omega\|^2\big).}
$$

For an odd Schwartz word use the compact truncations above. Write
$C\Omega$ as $C_1\Omega$ plus the successive differences
$(C_{2^{j+1}}-C_{2^j})\Omega$, $j\ge0$. In each difference take
$\varrho=2^{j+3}$ and use the norm and adjoint bounds with $M=3$.
The sum of the resulting constants is bounded by a constant times

$$
1+\sum_{\substack{j\ge0\\\text{dyadic differences}}}
 2^{3j/2}2^{-3j}=1+\frac1{1-2^{-3/2}} .
$$

Thus the inverse applied to $C\Omega$ has norm at most $C' R^{-3/2}$
for the whole Schwartz word. This argument does not extend to arbitrary
vectors smooth for $H$. The support and the odd parity of each piece
were used before summing.

## One cutoff and both words

For compact words $A,B$, once the localized charge acts exactly on $A$,

$$
\langle B\Omega,(Q_\alpha(R,\eta)-Q_\alpha)A\Omega\rangle
=(-1)^{|A|}\langle A^\dagger B\Omega,Q_\alpha(R,\eta)\Omega\rangle .
$$

For Schwartz words choose $L=cR/8$ and apply this identity to
$A_L,B_L$ for $R$ large enough that $4L+\tau<cR$. Replacing them
by $A,B$ on both sides costs at most $C_M(1+R^3)L^{-M}$.
Indeed the energy estimate for the localized field costs at most
$C R^3$ since its spatial support meets at most that many cubes,
and its fixed derivatives are bounded independently of $R$. The
global charges cost just one energy graph norm by the trace identity.
Use the same product estimate for $A^\dagger B$. Taking $M=5$ bounds
the replacement error by $C R^{-2}$.

When $A^\dagger B$ is even the vacuum term vanishes by parity.
Otherwise place the inverse spatial operator on the left vector and
its inverse multiplier on the right. The two bounds above give

$$
\begin{aligned}
|\langle A^\dagger B\Omega,Q_\alpha(R,\eta)\Omega\rangle|
&\le\|(1+R^2\mathbf P^2)^{-1}A^\dagger B\Omega\|\,
     \|(1+R^2\mathbf P^2)Q_\alpha(R,\eta)\Omega\|\\
&\le C_{A,B,b,\eta}R^{-3/2}R^{1/2}
=\frac{C_{A,B,b,\eta}}{R}.
\end{aligned}
$$

Linearity proves the required limit on the span of Schwartz words.
The proof for the adjoint uses the same real profiles and the adjoint
current. No product of matrix-element limits occurs.

This supplies the two domain implications from hypotheses (5) and (9)
and the global algebra. It leaves the identification of the normalized
current, the vacuum equation and the construction of these inputs for
the two-link lattice to the preceding steps. In particular it cannot
be used to prove that the vacuum energy vanishes.
