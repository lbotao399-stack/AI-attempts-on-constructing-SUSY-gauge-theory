# A nonzero ordered second variation of the overlap action

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E08 at E07, E15 and E16.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.

## 1. Ordered physical test

Use $E_u(f),E_{\mathcal Ju}(f)$ from
[the two-equation test (1)](overlap_repeated_pole_dec23.md),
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
                        q_\zeta q_\xi S\right\rangle_{m}\\
 &\quad=\left(\sum_{\mu\ {\rm axes}} A_\mu L_\mu(v,u)\right)
                        \int_{\mathbb R^4}f(X)^2\,d^4X+o(1).
 \end{aligned}}                                                     \tag{1}
$$
On the [positive bare interval](overlap_repeated_target_dec23.md)
the coefficient (4) is the same for all axes and satisfies
$$
             \frac94+\frac{3m}{4}\ \le\ A_\mu\ \le\ 3 .
$$
In particular the temporal choice gives a lower limit at
least $(9/4)\int f^2$, uniformly on this interval.
Reversing the two variations with the **same** spinors
negates this leading term. Thus the symmetric bracket
cancels at this order while each ordered response has
a real pole for $f\ne0$ at $v=\gamma_\tau u$.
This is an action Hessian with the variations of the
field-dependent tangents included. It is distinct from
the product of two first derivatives.

## 2. Which differentiated terms contribute

Keep the exact first derivative
[overlap (11)–(16)](ward20_current_and_defect.md). It has the linear part
$$
 \frac1g\sum_{x\ {\rm sites}}\xi_x^TC
    \left[-\gamma^\mu E_\mu\cdot\lambda_x+
              2\gamma(F_x)\cdot(D\lambda)_x\right]
$$
before the physical factor $a^{-1/2}$, and the full
cubic of that reference. Here $D=D_m$,
$E_\mu$ is the actual gauge force and the dots use the
adjoint metric. In $Q_\zeta$ the link variation acting
on a coefficient gives one gluino and a factor $g$.
A gluino variation gives a curvature divided by $g$
with coefficient $+2$. Resolve the two equations first.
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

The differentiated kernel at a fixed link has summable
bounds over both site indices. With two derivatives the
sum over the second mark is also bounded by
[segments (1)](overlap_edge_segments_dec23.md). These apply
to both incident bonds and to the term differentiating
their relative rotation. The remaining propagator in
a four-slot term costs at most $1/m$. Thus the four-slot
sector costs $C g^2/m=o(1)$. For the two-slot terms
containing an explicit curvature the first absolute
moment of that curvature tends to zero uniformly by
[the face bound (1)](overlap_exponential_collar_dec23.md)
applied at every fixed threshold, or by translation and
[clovers (3)](overlap_edge_clovers_dec23.md). The same
kernel summability then makes their contributions $o(1)$.
The non-Wilson terms of the force derivative have an
extra $g^2/2$ and uniformly bounded first and second
logarithmic derivative moments by the same collar
estimate (7). These terms include the variation of
the incoming rotation. Hence they also cost $o(1)$.
All derivatives on zero gauge density are interpreted
with their original weight as in the Ward reference.

For the remaining two-slot terms the force and clover
derivatives have fixed finite stencils. In the undifferentiated
$D_m$ first keep only $K$ terms of the polarity series of
[marked locality §2](marked_locality.md) for fixed $K$.
The error in the sum of absolute kernel entries per row
is bounded by $C\sum_{n\ge K}(1+n)^4(1023/1024)^n$ since
a term uses only sites within $2n+1$ steps. This is
uniform in the mass and remains sufficient after the
$a^4$ quadrature. At each fixed $K$ discard the anchors
within $10P+10K+20$ of any cell face at cost
$C_K a(P+K+1)$, with $P=\lceil\beta^{14}\rceil$.

Both assigned sites are now at fixed offsets in the same
interior cell. If the $y,z$ coordinates differ, their final
time runs are on disjoint lines. If those coordinates agree
and $x$ differs, the final time run at larger $x$ is beyond
the other path. If only time differs, the last $x$ runs
are at distinct positive times. Thus unequal sites supply
an exclusive subsegment of length at least $cP$ after
excluding the local neighborhoods. Their contributions
are negligible by [segments §3](overlap_edge_segments_dec23.md).
At equal sites the common transport just places the same
unit color vector on both slots. In an ordered tree gauge
on the fixed box around the anchor every local link tends
to identity in first moment. Indeed its distance to identity
is at most a fixed sum of face chords by the ordered tree
moves of [diagonal §3](overlap_repeated_diagonal_dec23.md).
The fixed local polynomial can be replaced by its flat
value with vanishing error independently of the common
color vector, since the latter has unit norm and the
flat coefficient is color diagonal.

Evaluating both copies of $f$ at the anchor now costs
$O_K(a)$ and both profiles have constant spinors there
after removing $\chi$. The $a^4$ quadrature gives
$\int f^2$. The remaining sum over **equal sites** of
two flat stencils is exactly the integral of their
symbols at $k,-k$ by Fourier orthogonality. Take the
cutoff limit first, then $K\to\infty$ by the stated
tail bound, also valid for the flat symbols. Thus
$d\nu=d^4k/(2\pi)^4$ on $[-\pi,\pi]^4$ in (4).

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
By [the literal free symbol (12)](ward20_current_and_defect.md),
$$
  h(k)=\frac{1-m}{2\sqrt{1+2\sum_{\substack{\rho<\sigma\\
        \mathrm{axis\ pairs}}}(1-\cos k_\rho)(1-\cos k_\sigma)}} .
$$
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
              (t_\rho^2-2h(k)s_\rho^2)\,d\nu(k).            \tag{4}
$$
There are three distinct axes other than $\mu$, with
$0\le2h(k)\le1-m$. The separate means of $t_\rho^2$
and $s_\rho^2$ are $2$ and $1/2$ and that of $c_\mu^2$
is $1/2$. Hence
$(3/2)(2-(1-m)/2)\le A_\mu\le3$. This uses the
original half overlap, with the factor two in the
variation, on the entire stated positive interval.

## 4. Exterior sign

With $w=\mathcal Ju$ the two corrected equations acting
on these slots give minus the determinant in the columns
$u,w$. The two negative mixed signs multiply to plus.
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

Take $p=(1,4)$ and $\gamma_1u=-u$.
Then $\gamma^p u=\gamma_\tau u$ by the Clifford relations.
The test in (1) can therefore be chosen **identical** to the
spin test of [the two-breaking lower bound (2)](overlap_repeated_pole_dec23.md).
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
localizations of §2 and [the residual polynomial estimate](overlap_edge_segments_dec23.md).
The replacement error is negligible even with all site
sums. Thus the ordered product and ordered second variation
have opposite real signs at the inverse-square scale.
This comparison alone gives no equality of their residues.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
