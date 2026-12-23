# A nonzero ordered second variation of the Wilson action

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana E08
at E07, E15 and E16. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC.

## 1. Ordered physical test

Use $E_u(f),E_{\mathcal Ju}(f)$ from
[the two-equation test (1)](wilson_repeated_pole_dec23.md),
including its original equation correction, fixed common
external color, real $f$ and compact cutoff $\chi$ equal to
one near the support of $f$. Here $\mathcal J$ is the same
antiunitary with square $-1$. For this test take $u$ unit
and $v=\gamma_\tau u$ with $\tau$ the temporal axis.
More generally $v$ may be any fixed unit spinor. Specify
the two commuting spinor profiles by
$$
       \xi^TC=\chi v^\dagger,\qquad
       \zeta^TC=\chi(\mathcal Jv)^\dagger .
$$
Write $S$ for the full Euclidean action and use
$q_\xi=a^{-1/2}Q_\xi$ for its original physical variation,
and likewise for $\zeta$. Keep terminal multiplier one.
The variation in the following formula acts **only**
on the preceding action derivative. Use the order
$q_\zeta(q_\xi S)$. With
$$
   L_\mu(v,u)=|v^\dagger\gamma_\mu u|^2+
                    |v^\dagger\gamma_\mu\mathcal Ju|^2 ,
$$
the result before any action-derivative subtractions is
$$
 \boxed{\begin{aligned}
 &a^2\left\langle E_u(f)E_{\mathcal Ju}(f)\,
                        q_\zeta q_\xi S\right\rangle_{0}\\
 &\quad=\left(\sum_{\mu\ {\rm axes}} A_\mu L_\mu(v,u)\right)
                        \int_{\mathbb R^4}f(X)^2\,d^4X+o(1).
 \end{aligned}}                                                     \tag{1}
$$
On the [bare-zero Wilson cubes](wilson_repeated_target_dec23.md)
these numbers are
$$
                A_0=\frac92,\qquad A_1=A_2=A_3=\frac32 .
$$
In particular (1) has lower limit at least
$(9/2)\int f^2$ for the indicated temporal choice of $v$.
Reversing the two variations with the **same** spinors
negates this leading term. Thus the symmetric bracket
cancels at this order while each ordered response has
a real pole for $f\ne0$ at $v=\gamma_\tau u$.
This is an action Hessian with the variations of the
field-dependent tangents included. It is distinct from
the product of two first derivatives.

## 2. Which differentiated terms contribute

Keep the exact first derivative
[Wilson (15)–(18)](../stage30_20261124/wilson/ward/current_and_ward.md). It has the linear part
$$
 \frac1g\sum_{x\ {\rm sites}}\xi_x^TC
    \left[-\gamma^\mu E_\mu\cdot\lambda_x+
              \gamma(F_x)\cdot(D\lambda)_x\right]
$$
before the physical factor $a^{-1/2}$, and the full
cubic of that reference. Here $D=D_W(0)$,
$E_\mu$ is the actual gauge force and the dots use the
adjoint metric. In $Q_\zeta$ the link variation acting
on a coefficient gives one gluino and a factor $g$.
A gluino variation gives a curvature divided by $g$
with coefficient $-1$. Resolve the two equations first.
The contributions are as follows.

1. Terms without gluinos from varying the linear factors
   vanish by the equation correction. Those with two
   gluinos have both slots hit. From the link derivatives
   of the first term retain the derivative of **all**
   force coefficients. From the kinetic term retain
   the link derivative of the clover. Differentiating
   its Dirac kernel leaves an extra undifferentiated
   clover. Acting on any one of the three gluino slots
   of the cubic also leaves such a clover, with the
   left derivative signs.
2. The link derivative of the cubic, including the
   incoming rotation and the ordered second marked
   Dirac derivative, has four gluinos. Two are hit
   in all possible ways and the last pair is integrated.
   Its explicit prefactor costs $C g^2$ after extracting
   the physical powers.
3. The total site power in the displayed measurement is
   $a^2 a^3 a^{-1}=a^4$ before the anchor sum. Hence
   there are no inverse powers of $a$ left to charge
   against the bounds below.

All offsets from the anchor are bounded by a fixed
number of steps. Use the undivided replacement of
[polynomial (3)](wilson_current_products_polynomial_dec23.md)
after the exact equation contacts in the four-slot
terms. By [the row bound (4)](wilson_repeated_trace_dec23.md)
each remaining block has first absolute moment bounded
by $C(1+\log\beta)^{1/2}$, uniformly in its offsets.
Thus the four-slot sector costs
$C g^2(1+\log\beta)^{1/2}+o(1)=o(1)$.
For the two-slot terms containing an explicit curvature
use [the positive bare-zero bound (9)](wilson_mixed_bracket_equation_limit_dec09.md).
It gives $\mathbb E_0\|1-U_f\|^2\le
C(1+\log\beta)/\beta$ on every elementary face $f$.
All other coefficients in these terms are bounded, so
they too give $o(1)$. This treats the derivative of
the transported incoming generator wherever it occurs.

For the remaining two-slot terms consider the actual
two assigned sites. Discard anchors within
$5\lceil\beta^5\rceil+20$ steps of cell faces at cost
$C a\beta^D$ for some fixed $D$. If the spatial columns
differ, select time bonds between depths
$3\lceil\beta^5\rceil$ and $2\lceil\beta^5\rceil$
below the first assigned site on its column. No other
path or local coefficient uses these bonds. There is
no terminal multiplier to avoid. The argument of
[the exclusive cut in §3](wilson_repeated_pole_dec23.md)
applies directly, with only fixed-length local factors.
Thus these placements are negligible. If the spatial
coordinates agree, the two paths coincide up to a
bounded temporal segment. Choose an ordered tree gauge
in a fixed box around the anchor containing this segment
and all the local terms. By the same elementary face
moves as in [the reflected row §4](wilson_mixed_bracket_equation_limit_dec09.md),
the expected maximum departure from identity of the
finitely many transformed bonds tends to zero. The
common part of the paths just supplies a common unit
color vector in this gauge. The flat coefficient is
color diagonal, so its pairing is independent of this
vector. The error in replacing the local smooth coefficient
and relative transport by their flat values is bounded
in first moment by the preceding face estimate times
a fixed Lipschitz constant, with the square root taken
for the norm.

The two tests may now be evaluated at the anchor with
$O(a)$ error. Both profiles are constant there on the
support after removing the cutoffs. The $a^4$ quadrature
gives $\int f^2$. The surviving offset sum is precisely
equality of the two spatial positions with **no**
restriction on their temporal difference. For any two
finite stencils, integrating their two symbols at $k,-k$
over spatial momenta with $k_0=0$ imposes exactly this
constraint by Fourier orthogonality. Thus in (4) below
$d\nu=d^3k/(2\pi)^3$ on $[-\pi,\pi]^3$ at $k_0=0$.
No thermal zero Fourier mode is being inserted into the
fermion measure.

## 3. The two linear symbols

Use dimensionless site momentum $k$ and edge and face
Fourier phases at the midpoints and centers. Put
$t_\mu=2\sin(k_\mu/2)$, $c_\mu=\cos(k_\mu/2)$ and
$s_\mu=\sin k_\mu=t_\mu c_\mu$. The color coefficients
at the trivial field are diagonal. Suppress the fixed
color and write $l_\mu=\zeta^TC\gamma_\mu\lambda$ with
the constant value of the spinor on the support. This
equals $\lambda^T C\gamma_\mu\zeta$ since $C\gamma_\mu$
is symmetric. The link tangent divided by $g$ is the
two-end average, giving $c_\mu l_\mu(k)$ at the midpoint.

In exponential coordinates $U=\exp(A^i T_i)$ at identity
the quadratic term in $2(2-\operatorname{Tr}U)$ is
$|A|^2/2$ for $T_i=-\mathrm i\sigma_i/2$.
The first plaquette derivative is zero. Its linearized
curl on plane $\rho,\mu$ has symbol
$\mathrm i(t_\rho A_\mu-t_\mu A_\rho)$. Thus the Wilson
force contribution, with the **minus** of the linear
action term and the transpose endpoint average, is
$$
 -\frac{Q_\zeta E_\mu(k)}g\Big|_{\rm Wilson\ part}
     = c_\mu\sum_{\nu\ {\rm axes}}
         \left[\delta_{\mu\nu}\sum_{\rho\ {\rm axes}}t_\rho^2
                       -t_\mu t_\nu\right] c_\nu l_\nu(k).
                                                                    \tag{2}
$$
Here and below the displayed symbols evaluate the
linearizations at the trivial field. The four clover
leaves average the center phases to $c_\rho c_\mu$.
For $\rho\ne\mu$ the resulting derivative is
$$
   \frac{Q_\zeta F_{\rho\mu}(k)}g
       =\mathrm i\big[s_\rho c_\mu^2 l_\mu(k)
                         -s_\mu c_\rho^2 l_\rho(k)\big].            \tag{3}
$$
In the kinetic term the other field has momentum $-k$.
Write its Dirac multiplier as an even scalar minus
$\mathrm i h(k)\sum_{\nu\ {\rm axes}}\gamma_\nu s_\nu$.
Here $h=1$ by the original Wilson shifts.
Reflection in individual axes kills the off-diagonal
terms of (2), the scalar in the kinetic term and all
spin terms of (3) except a sine times the same sine.
For the first term of (3) use
$\gamma^{\rho\mu}\gamma_\rho=-\gamma_\mu$.
The second term supplies the reversed ordered-axis
contribution since $\gamma^{\mu\rho}=-\gamma^{\rho\mu}$.
Each increasing plane was used only once. Thus the
coefficient in the field order
$(\zeta^TC\gamma_\mu\lambda)(\xi^TC\gamma_\mu\lambda)$ is
$$
      A_\mu=\int c_\mu^2
          \sum_{\substack{\rho\ne\mu\\\mathrm{axes}}}
              (t_\rho^2-h(k)s_\rho^2)\,d\nu(k).            \tag{4}
$$
For each spatial direction the averages of $t_\rho^2$
and $s_\rho^2$ are $2$ and $1/2$, and the average of
$c_\mu^2$ on a distinct spatial axis is $1/2$.
At $k_0=0$ the temporal sine factors vanish and $c_0=1$.
For $\mu=0$ this gives $3(2-1/2)=9/2$ and for each
spatial $\mu$ it gives $(1/2)\,2(2-1/2)=3/2$.

## 4. Exterior sign

With $w=\mathcal Ju$ the two corrected equations acting
on these slots give minus the determinant in the columns
$u,w$. The two positive mixed signs multiply to plus.
For one axis that negative determinant is
$$
 -\det\begin{pmatrix}
  (\mathcal Jv)^\dagger\gamma_\mu u&
  (\mathcal Jv)^\dagger\gamma_\mu w\\
  v^\dagger\gamma_\mu u&v^\dagger\gamma_\mu w
 \end{pmatrix}
     =|v^\dagger\gamma_\mu u|^2+|v^\dagger\gamma_\mu w|^2 .
$$
Here $\mathcal J$ commutes with each gamma, and
$\mathcal J^2=-1$. The two color inputs at the trivial
field give the unit norm of the selected external color.
Exchanging $\xi,\zeta$ exchanges the rows. This proves
(1), including its sign. In particular at $v=\gamma_\tau u$
one has $L_\tau=1$ since $u^\dagger\mathcal Ju=0$.
The factor $a^2$ in (1) measures the singularity with
the original physical weights intact. No stress or
supercharge identification follows from the cancellation
in the symmetric sum at this single order.

## 5. The same test sees the product pole

Take $p=(0,1)$ and $\gamma_1u=u$.
Then $\gamma^p u=\gamma_\tau u$ by the Clifford relations.
The test in (1) can therefore be chosen **identical** to the
spin test of [the two-breaking lower bound (2)](wilson_repeated_pole_dec23.md).
In that lower bound we may replace
$B_v(\chi)B_{\mathcal Jv}(\chi)$ by
$(q_\xi S)(q_\zeta S)$, in this order. Indeed each
difference term has a current tested by a physical central
difference of $\chi$, supported at a fixed positive physical
distance from the two equations for small $a$. Its single
gluino cannot receive an equation. Both equations would
then have to reach the other insertion, necessarily a
cubic. This forces a remaining pair between the two
insertions, impossible at that separation after the
localizations of §2 and [the residual polynomial estimate](wilson_current_products_polynomial_dec23.md).
The replacement error is negligible even with all site
sums. Thus the ordered product and ordered second variation
have opposite real signs at the inverse-square scale.
This comparison alone gives no equality of their residues.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
