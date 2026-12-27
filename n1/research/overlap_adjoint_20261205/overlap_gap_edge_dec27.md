# The exact mass threshold from two finite Euclidean times

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap after D08, D09 and F05.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **4ffdc6654be6dd5a322e5f9e842ac3e6d8c8425d**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Take the cutoff limit at fixed period before the selected period
limit. Retain the joint selection and zero energy density in Application
and the hypotheses of the cited adjoint results, including
[November, Lemma 125.5](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf),
pp. 1020–1022,
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

The first missing identification is the bottom of the
positive spectrum in terms of the **original** reflected
correlations when the invariant space need not be a line.
No scoring change.

* [Application (1)–(7)](overlap_gap_application_dec27.md)
  **73c0755ff6ccb44c5aed0196ce2dcff814558b8f**.
* [Uniform (1)–(6)](overlap_gap_ward_uniform_dec27.md)
  **a2a80e3ffc7dbffc004a23dcb4d8cdf2b03a9052**.
* [Sector (4)–(9)](../mass_gap_20261227/gap_sector_dec27.md)
  **83446d92ef8b538238f644477c7d1870041ae275**.
* [Generation, Theorem 2 and Corollary 2](overlap_schedule_generation_dec26.md)
  **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.
* [Cone (28)–(30)](overlap_forward_cone_dec26.md)
  **d62c681a43badce702f3eccd0bf1cf00f0b3b70a**.
* [Operators (1)–(9), (24)–(25)](overlap_schedule_operators_dec26.md)
  **5fdc4007b02847b5bae766d53876d553a19fee4e**.
* [Sectors (1)–(6), Theorems 1–5](overlap_schedule_sectors_dec26.md)
  **6796a9758621aeedf3eb7ae0f3dc992f681d19de**.
* [Older fields (10), Corollary 2](overlap_schedule_older_fields_dec26.md)
  **9619a59c52f07cfea9d24405b46bfa1a675e0575**.
* [Limits §§1–5](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations (1), (10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.

## 1. Threshold and parities

Write $H,\mathbf P$ for the translation generators in the
selected theory and $\mathsf E$ for the projection onto the
invariant vectors. Let $m$ be the least invariant mass in
the joint spectral support with the origin removed, in the
physical units of [Stress (11)](overlap_stress_generators_dec26.md).
The bare mass parameter remains zero. Then
$$
 \begin{gathered}
 0<d\le m=\min\big(\operatorname{spec}H\setminus\{0\}\big)
 =\min_{\substack{p\in\operatorname{supp}(H,\mathbf P)\\p\ne0}}
                     \sqrt{(p^0)^2-|\mathbf p|^2}<\infty,\\
 1_{[0,m]}(H)=\mathsf E,\qquad
 \operatorname{spec}H=\{0\}\cup[m,\infty) .
 \end{gathered} \tag{1}
$$
Here $d$ is the common lower bound in Uniform (1).
Both parities have the same joint spectral support off
the origin. The positive energy measure class in **each**
parity is Lebesgue measure on $[m,\infty)$.

**Proof.** The two parities are the eigenspaces of the
central full spin rotation, with eigenvalues $+1,-1$,
respectively. They are nonzero by Sectors, Theorem 5.
Every invariant vector is even by Theorem 1 there.
In particular the odd space has nonempty positive spectrum.
For the original supercharges $Q_\alpha$ and positive
coefficient $a$ of Cone (28)–(30), taking the two-component
spin trace cancels the traceless momentum term and gives
$$
 \sum_{\substack{\alpha\in\{1,2\}\\\mathrm{spin\ trace}}}
   \big(\|Q_\alpha\psi\|^2+\|Q_\alpha^*\psi\|^2\big)
   =2a\langle\psi,H\psi\rangle .
 \tag{2}
$$
Use a vector $\psi$ in either parity in the range of a joint
spectral projection on a bounded Borel set away from zero.
All charge products are defined on it. The charges and
adjoints commute with the joint spectral projections there.
Indeed on a bounded energy band their restrictions are bounded
by Cone (28), preserve the band by part (c) of its Theorem 3
and commute with all translations. Generation, Corollary 2
transfers these assertions to the whole space. If $\psi\ne0$
one of the four terms is positive. Its vector has the other
parity and lies in the very same spectral subspace. Exhaustion
by bounded annuli gives equality of the null Borel sets off
zero, hence equality of the two supports there.

By Uniform (1) all nonzero momenta in the support are future
timelike with invariant mass at least $d$. A sequence tending
to the infimum of their energies has a convergent subsequence
by $|\mathbf p|\le p^0$. The limit belongs to the support
away from zero. A boost to rest would lower its energy unless
its spatial momentum vanished. The rest energy of every other
supported momentum is also supported. This proves both minima
in (1), by the joint spectral theorem. The orbit of the rest
point $(m,\mathbf0)$ has energy range $[m,\infty)$.

**Endpoint.** For a vector $\psi$ write $\nu_\psi$ for its
joint spectral measure. For a Borel set $B\subset(0,\infty)$
let $U(u)$ implement a boost of rapidity $u$ in the first
direction, choosing the sign so that
$$
 \|1_B(H)U(u)\psi\|^2
 =\int 1_B(p^0\cosh u+p^1\sinh u)\,d\nu_\psi(p).
 \tag{3}
$$
For nonzero supported $p$ the argument is
$\sqrt{(p^0)^2-(p^1)^2}\cosh(u+\operatorname{arctanh}(p^1/p^0))$.
Off its single minimum it has a smooth inverse on each branch.
The preimage of a Lebesgue null set has measure zero, by
exhaustion away from this minimum. The origin contributes
nothing. Integrate (3) over bounded rapidity intervals and use
Tonelli's theorem. Strong continuity makes the left side zero
also at $u=0$. In particular $1_{\{m\}}(H)=0$.

Conversely, if $B\cap(m,\infty)$ has positive Lebesgue measure,
take an interval $(r,s)$ with $m<r<s<\infty$ and
$|B\cap(r,s)|>0$. In either parity take a nonzero vector
supported at $0<p^0<r$, using the rest point in the support.
Both monotone branches in (3) cover $(r,s)$ for each such
$p$, with a strictly positive inverse Jacobian there. The
rapidity integral of (3) is positive. Since boosts preserve
parity the energy projection is nonzero in that parity.
This proves the measure assertion and (1). The endpoint
statement is about **energy**. It permits an atom in the
spectral measure of invariant mass.

The same reasoning applies in almost every sector with
its own minimum. The full minimum is the essential infimum
of those minima. Indeed for rational $r>0$ the projection
$1_{(0,r)}(H)$ vanishes precisely when the fiber projection
vanishes almost everywhere, by Sectors (4). The sector
minima are measurable by this family of decomposed projections
and a countable total family of measurable sections. There
need not be a positive measure of sectors attaining the
essential infimum.

## 2. Two finite Euclidean times

Fix **any** nonempty open ball with compact closure in
$x_4>0$. Let $F$ range over finite linear combinations
of odd Euclidean words of the six bilinears and the images
of the older conserved supercurrents of Generation, Theorem
2(b), with smooth compact supports inside this ball, pairwise
separated within each word. Let $\mathbf\Theta$ be the
antilinear order-reversing reflection of Operators §1 and
$T_{te_4}$ translation by positive Euclidean time $t$.
For every fixed $t>0$,
$$
 \boxed{\displaystyle
 m=-\frac1t\log
    \sup_{\substack{F\ \mathrm{as\ above}\\
          \omega((\mathbf\Theta F)F)>0}}
      \frac{\omega((\mathbf\Theta F)T_{te_4}F)}
           {\omega((\mathbf\Theta F)F)} .}
 \tag{4}
$$
One ball works for all $t$. The numerator includes the full
ordered product with the reflection of the *entire* word.

**Density in the ball.** Globally the stated fields generate a
dense subspace by Generation, Theorem 2(b). The orthogonal odd
projection therefore gives density of the odd words in the odd
space. Fix a list of their field labels and let $[F(x)]$ be the
word vector at a tuple $x$ of pairwise distinct points in the
positive half-space, as in Operators, Lemma 2(c). The function
$$
 \langle[F(x)],[F(y)]\rangle
    =\omega((\mathbf\Theta F(x))F(y))
$$
is jointly real analytic in the two independent tuples by part
(b) there, including at $x=y$. Indeed every point of the reflected
tuple is strictly below the plane and all points of the second
tuple are strictly above it.

Here are details of the passage from this kernel to vectors.
At a tuple $x_0$ form divided differences of the vectors for a
derivative of multi-order $\alpha$, divided also by $\alpha!$.
For two step sizes the mutual scalar product tends to
$$
 \left.
 \frac{\partial_x^\alpha\partial_y^\alpha}
      {(\alpha!)^2}\langle[F(x)],[F(y)]\rangle
 \right|_{x=y=x_0}
$$
as both go to zero, by smoothness of the kernel. Both squared
norms have the same limit. Hence these differences are Cauchy
in norm. The scalar products of the resulting Taylor coefficients
of orders $\alpha,\beta$ are the corresponding bivariate
coefficients of the kernel. Absolute convergence of its power
series on a smaller polydisc gives convergence of the vector
series there by the squared norm of a tail. Its squared distance
to $[F(x)]$ is zero by expanding both scalar products and
the cross term at $(x_0,x_0)$. This proves vector analyticity.

A vector orthogonal to the word smears in the ball annihilates
all corresponding point vectors there by norm continuity and
local mollification. Its scalar product with the point vector
is analytic on the connected configuration space of distinct
positive-time points. Connectivity follows by moving one point
at a time through temporary distinct positions, avoiding a finite
set in dimension four. The scalar product thus vanishes on the
whole space. Integrate the profiles and use global density.
This proves the required density inside the ball. Each list is
finite. The word lengths in the supremum are unrestricted.

**Evaluation.** The quotient in (4) is precisely
$$
   \frac{\langle[F],e^{-tH}[F]\rangle}{\|[F]\|^2}
   \ \le\ e^{-tm}
$$
by Operators §1 and (1), since $\mathsf E[F]=0$.
Given any $\epsilon>0$, the odd energy projection on
$[m,m+\epsilon)$ is nonzero by §1. Approximate a unit
vector in that range by normalized word combinations
in the ball. The operator $e^{-tH}$ is bounded, so the
supremum is at least $e^{-t(m+\epsilon)}$. Let $\epsilon$
decrease to zero. This proves (4). By (3) no nonzero word
vector attains the supremum. A single fixed interpolating
field need not have spectral weight arbitrarily close to $m$.

**Finite matrices.** Choose successive finite spans from
a countable dense family of these odd words, starting with
a non-null word. In each span use the two Hermitian matrices
with entries
$$
 \omega((\mathbf\Theta F_i)F_j),\qquad
 \omega((\mathbf\Theta F_i)T_{te_4}F_j)
 \tag{5}
$$
for the word labels $i,j$. Quotient by the kernel of the
first. The second has the same kernel since $e^{-tH}$ is
injective and positive. The largest generalized eigenvalue
of the second relative to the first increases, allowing
equality, to $e^{-tm}$. Its negative logarithm divided by $t$
gives decreasing upper bounds with limit $m$.

All entries use separated products. Older fields (10) and
Corollary 2 identify them in the original integration, including
the reflection and the translation. Use Limits and Translations
to take the A cutoff and then the A period limit in each fixed
entry of (5). Compute the quotient and exhaust the family
**after** those limits. Thus (4) uses neither an auxiliary
magnetic correlation as its observable nor a spectral fit to a
finite-spacing transfer operator. It gives no finite truncation
error rate or decimal value of $m$.

## 3. Endpoint of the compressed tensor test

Use the real tensor $D$ of Sector (4) and $P_E=1_{[0,E]}(H)$.
The point compressions $P_E D_I(0)P_E$ of its components $I$
are bounded forms on the band, by Operators (24) and the
bounded translation generators there. They disintegrate by
first smearing as in Sectors, Theorem 3 and then removing an
approximate identity on the band. The removal is in operator
norm by translations with bounded generators. For the full
theory,
$$
 \boxed{\displaystyle
 \{E>0:\ P_E D_I(0)P_E=0\ \text{for every component }I\}
       =(0,m].}
 \tag{6}
$$
In particular the proof in Uniform §4, with its starting energy
$e$ and $d=e/4$, gives **$m\ge e/2=2d$**.

If $E\le m$, use (1). Every term in $D$ is a derivative,
so its matrix element between invariant vectors vanishes.
Conversely suppose all compressions vanish at $E$. By translation
invariance of the band the same holds for every translate
and therefore for the operators $L_R(e_0)$ of Application (6)
and their adjoints. Here $e_0$ is the future time vector.
Fix any $0<r<E$. Intermediate energies from $P_r$ can only
lie above $E$. For clarity the tail argument of Sector §3
with fixed transfer margin gives
$$
 \|L_R(e_0)P_r\|+\|L_R(e_0)^*P_r\|
 \le C_{E,r,N}R^{4-N}\qquad(R\ge1)
 \tag{7}
$$
for arbitrarily large integers $N$. Indeed on the first band
$(E,2E]$ cut the Fourier transform of the time test to
transfers of modulus at least $(E-r)/2$, keeping it unchanged
from $E-r$ on. On $(2^\ell E,2^{\ell+1}E]$ for $\ell\ge1$
use $2^{\ell-1}E$ in place of $E-r$. This does not change
the matrix elements by the joint spectral theorem. After
dilation the $L^1$ norm of the inverse transform on the latter
band is bounded by $C_N R^4(1+R\,2^{\ell-1}E)^{-N}$ by the
Schwartz bounds on the fixed test and its Fourier derivatives.
For example use the integrals of the multiplier and of its
derivatives through order six to bound the kernel times
$(1+|x|^2)^3$ in the dilated variables. The point norms
on the two bands grow at most polynomially in $2^\ell E$
by Operators (24), with one further power for the derivative.
Take $N$ above that degree and sum the geometric series.
The adjoint test satisfies the same estimates.

For $\psi=P_r\psi$ and any compact real-time local polynomial
$A$, Application (6) now gives
$$
 \langle H\psi,A\Omega\rangle
  =\langle L_R(e_0)^*\psi,A\Omega\rangle
       -\langle A^*\psi,L_R(e_0)\Omega\rangle
  \longrightarrow0 .
$$
The vacuum $\Omega$ lies in $P_r\mathcal H$ and
$A^*\psi$ is fixed. By Operators, Theorem 3(c), $H\psi=0$.
Taking $r$ up to $E$ through smaller values gives
$1_{(0,E)}(H)=0$, hence $E\le m$. This proves (6).
Uniform §4 has vanishing at $E=e/2$ in almost every sector
with the same $e$, so the assertion on $2d$ follows.
This improves the guaranteed interval for that starting
energy without identifying $e/2$ with the minimum.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
