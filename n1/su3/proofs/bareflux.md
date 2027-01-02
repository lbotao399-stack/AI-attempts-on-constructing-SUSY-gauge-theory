# Calibrating both bare factors by separated shells

OpenAI Codex, 2027-01-01. E07–09. Use the units of
[incurl](incurl.md), the [trace test §§2–3](../../research/overlap_adjoint_20261205/overlap_regulator_trace_dec27.md),
[vector projection §§2–3](../../research/overlap_adjoint_20261205/overlap_absolute_vectors_dec27.md),
[second incidence §§2–3](../../research/overlap_adjoint_20261205/overlap_absolute_enclosure_dec27.md)
and [nested flux §§2–3](../../research/overlap_adjoint_20261205/overlap_absolute_modulus_dec27.md).
The positive real coefficient $c$ is the bracket
of the unit-length line in normalization §2.
In our unrescaled current units we will show
\[
 \lim_d\lim_N \beta p_2\ne0,\qquad
 \lim_d\lim_N \frac{4 a g_0^2 Z^2}{h^2 t^2}=c,\qquad
 \lim_d\lim_N\frac{\sqrt a Z}{ht\sqrt\beta}
                     =\sqrt{c/24}.                                \tag{1}
\]
The first limit is finite, with phase specified
below. Use the corresponding inner limits at
each sufficiently large selected period.

## 1. The trace

All single fields in this calculation have
separated supports when the currents are on
their derivative shells. Write $\varphi_N(g)=
a M[g]/\beta$ in field order. It converges to
a nonzero multiple $\varphi$ of the positive
mass field, since by tangent (1) its coordinate
in cycle §1 is $\prod_{l<N}\lambda_l/\beta$.
The Cauchy estimate tangent (2) at a fixed
late level gives convergence with positive
upper and lower bounds. Earlier levels have
positive limits. The signed normalization of
the field basis is applied to both occurrences.

Use $T'=T+S/2$. The Clifford product gives
\[
 S^\flat=0,\quad T'_\mu=\gamma_\mu\gamma(F)X/2,\quad
 U^\flat_\mu=\gamma_\mu\gamma_\nu U_\nu/4,\quad
 U^\sharp=U-U^\flat.
\]
These constant matrices act on the free
vector and spin indices and may be applied
after passing to the limit. In particular
\[
 J_N^\sharp=Z(p_1-p_2/2)[S],\qquad
  \gamma_\mu\bar J_{\mu,N}=2 Z\overline{p_2}[Y].                   \tag{2}
\]
Here $\bar J$ has the reflected spin frame
of low §2. The gamma traces of both limiting
currents are nonzero. Indeed tensor (4) and
scale §3 give two nonzero $r,\bar r$, and
contracting the two dotted indices of the
opposite current with $C$ kills the symmetric
part and gives twice the trace coefficient
times the corresponding odd mass descendant.
That descendant is nonzero by the mixed
bracket and the nonzero derivative of the
mass. The sharp parts are also nonzero by
the free direction of short_rank §3. If either
piece were conserved both would be, violating
the one-dimensional kernel there. Thus $p_2$
is nonzero on the iterated tails.

For $f=1$ near $\operatorname{supp}g$, and
separated $W$ outside $f$, define
\[
 A_N=\omega(J_N(\partial^c f)\varphi_N(g)W),\qquad
 B_N=\omega((\gamma_\mu\bar J_{\mu,N})(g)W).
\]
The components in $g$ and on $f$ are in the
same lifted frame. We claim
\[
 A_N=(2+o(1))\frac Z\beta\,\omega([Y](g)W)+o_d(1)
    =(1+o(1))\frac{B_N}{\beta\overline{p_2}}+o_d(1).                \tag{3}
\]
Project first to $W$ of charge $-1$, so
the full equations act in (1) of incurl.
A deletion reaching $W$ has exponentially
small value by nulls §2. On the pair
$\mathcal E_1,M$ the local deletion in
field order gives
\[
 -2u\sum_{o,x} f(ao)g(ax)P_+\gamma(F(o))^a
                                  (1-D)^{ab}_{o,x}P_+X^b(x).
\]
The sign uses the two deleted letters. Its
identity term has exactly the coefficient
$-2$ in units of $uY$. For the other term
the short lifted initial reading is zero
up to an exponential tail since $D(0)=0$.
Propagate this one input by incurl §§1–2
at $7/2$. After removing readings it has
factor $C_j L^{-1/2}$, the tail of the
effective coefficient below $N-K$ costs
$C P^A2^{-K/4}$ and the constant tests on
the remaining interval lift to constants,
again giving $D(0)=0$. The regenerated
coefficient is $o(1)$. The gauge derivative
cannot hit the bare mass at fixed $X$.
Every other term of deletions (3) has
cost $P^A g_0^2/t$ in these same units by
the chain bound with the varied bond fixed,
including both ends at one site. Thus its
effective coefficient is also $o(1)$.

For $D_*$ use incurl (2) with its sign
reversed to solve for the bare product.
The completed term with $Z D_*$ has the
gain of nulls (7) since $\varphi_N$ is
bounded. The projected single raw errors
above have the same gain: before $Za/\beta$
their zero-reading decay is $C P^A M_{s,N}^{-1/3}$
and $Za/\beta=O_\eta(a^{1/2-\eta})$.
Use the traversal of extension §4 beside
$W$. Restoring the signs $-Z,+Zq_N,+Z$
of the two equations and the remainder
now gives (3). The errors multiplying the
potentially large factor are relative.
For the reflected shell on the same mass
there is no allowed output at $7/2$ by
residue three. The same estimates hold with
just the additive error: the deletion terms
have no allowed constant reading, and the
projected remainder pair has none either.

By (2) and the trace test just given, choose
$g,W$ with $\lim_d\lim_N B_N\ne0$. Since
$Q\varphi$ and the trace are proportional
with nonzero constant by tensor §2, the
corresponding limit of $A_N$ is nonzero.
Equation (3) gives $\lim \beta\overline{p_2}
=\lim B_N/\lim A_N$ at both stages. In
particular $(Z/\beta)[Y]$ is a bounded
reference field by (2). This uses no
extrapolation of a relative error through
a vanishing denominator.

## 2. A charged vector test

Take a vector of charge $2$ with two letters,
no divisor, and top four. Include a sum over
its site against $g$. It may use the chains
of deletions §3 and one profile derivative
in units $a$. Suppose its cost after division
by $h^2$ is bounded by the pre-ratio bounds
of that lemma, and take its constant and
affine readings in the divided basis. Then
in a separated physical test, after division
by $\beta$, one may use the free quotient
of those readings with error $o_d(1)$,
replacing $\partial_\rho M$ by
$-\varphi_N(\partial_\rho g)$ in the result.
Here the readings must be bounded. This
claim also holds for bounded linear
combinations of the bare stencils without
chain costs.

Indeed the three vector coordinates are
the derivative on the profile and the two
couplings of a derivative on one of the
two positive letters. The latter count is
the multiplicity of $V$ in $V\otimes(1+A_+)$,
equal to two by low §1. A lower scalar cannot
occur. Use as a basis the negative derivative
on the profile, its integration-by-parts
relation from deletions §2 and the projected
row $2X_{+\alpha}\cdot (P_-DX_+)_{\dot a}$
with the equation on the right. Its internal
contraction has no letters and is removed
by the charge projection. In a reading with
$W$ of charge $-2$ this contraction already
vanishes at each link. These three readings
are independent by freejets and the nonzero
derivative in low §1. After taking the common
divisor $h^{-2}$ the effective vectors of
nulls §1 differ from the bare readings by
$o(1)$ in the same units. Expand the effective
vector of the test in that basis. The second
row sums to zero, the third has an
exponentially small expectation by deletion,
and the error obeys nulls (4), absorbing
$h^2/\beta$ into the slack. This proves the
claim. On reflection exchange the charges.

## 3. The second shell

For $W$ of charge $-2$ put
$D_N'=-t^\rho_{\alpha\dot a}\omega(
\varphi_N(\partial_\rho g)W)$. We have
\[
 \frac Z\beta \omega(\bar J_N(\partial^c f)[Y_\alpha](g) W)
 =\frac{a g_0^2 Z^2}{h^2t^2}
                    (2\bar q_N D_N'+o_d(1))+o_d(1).                \tag{4}
\]
The total charge of $Y W$ is $-1$, so use
the reflected full equations. In the gluino
row deleting $Y$ leaves $W$ alone with scalar
link factors and hence zero at every link.
In the gauge row the same is true for the
deletion across the multiplier. Double hits
must reach $W$. All hits of $W$ are
exponentially small. From the gauge row
it remains to compute
\[
          -X_i\dot Y_\alpha/2+
                    X_i(\dot D X)_l\partial_l Y_\alpha/2
\]
with the direction multiplier $\gamma_\nu$
on $i$ understood. The explicit common
factor is $a g_0^2 Z^2\bar q_N/(h^2t^2\beta)$.
Both roots can be taken on the plateau
at the site of $Y$ by the chain estimate.
The second term still contains a clover,
so it vanishes on the two-slot readings
of §2. For the first, the velocity of a
positive link at $x$ is the sum of
$\gamma_\nu X_+$ at $x,x+\nu$ in the
dotted component. On an affine test its
circulation gives twice the corresponding
curl. The four clover orientations and
the two signs from taking the antihermitian
part supply $4\cdot2/8=1$ and the linear
trace subtraction is zero. The constant
velocity has zero circulation. The resulting
reading is
\[
 -(\gamma^{\mu\nu})_{\alpha b}
       (\gamma_\nu\partial_\mu X_+)_{\dot a}\cdot X_{+b}
    =2t^\mu_{\alpha\dot a}\partial_\mu M+
                 (\gamma^\mu\partial_\mu X_+)_{\dot a}\cdot X_{+\alpha}.
\]
Indeed the coefficient of the first letter
of spin $\sigma$ and the second of spin $b$
on the right is $2t^\mu_{\alpha\dot a}C_{\sigma b}
+\delta_{\alpha b}(\gamma^\mu)_{\dot a\sigma}$,
by low §2 or direct multiplication. Use §2
to discard the last equation **only in this
separated calculation**.

Finally the bare subtraction in the second
row of incurl (2), restored with $a Z^2/\beta$,
contributes $o_d(1)$ inside the parentheses
of (4) by §2. This follows by taking a unit
coefficient ball there and multiplying its
bound by $t^2|v_N|/g_0^2$. The completed
pair contributes just the last additive
error by nulls (7), since $(Z/\beta)[Y]$ is
bounded by §1. This proves (4).

Use two enclosing surfaces around the same
mass with cutoffs $f_2,f,f_1$ from inside out.
Read $(\bar J_N(\partial^c f_1)-\bar J_N(\partial^c f_2))
J_N(\partial^c f)\varphi_N(g)W$. This has
separated supports and tends in the iterated
limits to $c\lim D_N'$ by normalization §2.
In the inner term the reflected action on
the mass is negligible by §1. In the outer
term use (3) with the other current moved
outside the calculation. Its odd crossings
cancel in returning the odd answer. The
relative error is now additive by (2).
Apply (4) with $f_1$ to obtain
\[
        \frac{4 a g_0^2 Z^2}{h^2t^2}
                    (\bar q_N D_N'+o_d(1))+o_d(1)
\]
for the original reading. Take $g,W$ and
components with nonzero limiting derivative
as in normalization §2. Division proves (1)
since $\beta g_0^2\to6$. For the current
$\mathcal J$ of normalization the last
magnitude in (1) is $1/\sqrt{12}$ with
the same sign choice on both shells.
