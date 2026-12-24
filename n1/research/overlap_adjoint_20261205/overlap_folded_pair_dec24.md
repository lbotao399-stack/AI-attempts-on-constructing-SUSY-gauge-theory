# The cancellation between a short and a long differentiation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. C14.1 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the operators and domains (1)–(5)](overlap_folded_iteration_dec24.md)
at **7ed2d597b899a4d0882ec5d083a048f79c85b776**.
Only the scalar bound $A_0$ on $G$ there will be used.
Throughout take a fixed number of successively smaller analytic
domains as in that proof. Each of the forces may use a different
subset of the bands of lengths at most $R$.

Let $I$ have length parameter $r\le R^{1/50}$ and $J$ length
parameter $u\ge R^{49/50}$, $u\le CR$. Then
$$
 \boxed{\displaystyle
             |\mathcal L_I\mathcal L_J G|
                        \le C\ell^C A_0 R^{29/10}.}                  \tag{1}
$$
This holds already at initial smoothing one. We may take $R$
sufficiently large for the time separations below, since
iteration (2) suffices for bounded $R$. The estimate uses the
order of the two derivatives, with the shorter time on the left.

## 1. Keeping only an early part of the long mean

Use $b=R^{1/8}$, $v=b^2-1$ and a time $s\in J$, so $s>2v$.
At the initial field of the long evolution take
$\widehat M_v$ of [force (5)](overlap_folded_force_dec24.md)
with only the terms of (1) there at lengths at most $b$,
retaining the collar if present. Write
$$
                 N_v=\widehat M_v-\widehat M_v^{(1)}
$$
for the nonlinear part of this **shorter** quantity.
At time $s$ use all the terms assigned to $\mathcal L_J$.
For any initial field in the length-$R$ domain at smoothing one,
$$
 \|\partial^j(\widehat M_s-K_{s,v}N_v)\|_\infty
       \le C\ell^C u^{-j}\big(q u^{-5/2}+q^2/b^2\big),
                           \qquad 0\le j\le2 .                       \tag{2}
$$
Indeed with all force lengths retained at $v$ the bound for
$j=0$ is force (5). The omitted nonlinear part at $v$ is at
most $C\ell^C q^2/b^2$. To see this, the initial nonlinear
force at $h>b$ costs $C\ell^C q^2/h^2$ by the radial estimate
in force §1. Its linear part costs $C\ell^C q h^{-5/2}$.
The difference of the relative and free propagators through
$v$ has sum norm at most $C q\sqrt b$ by heat §3.
Sum on dyadic lengths. For $j=1,2$ use
[contracted (8)–(9)](overlap_folded_trace_dec24.md)
from time $v$ with the full linear term. The remaining nonlinear
source on the last half of $[0,s]$ costs $C\ell^C q^2 u^{-4}$
and its difference costs $C\ell^C q^2 u^{-5}$.
Restart the difference bound at $s/2$ just as in contracted §3.
The early term at $v$ uses heat (6) over a time comparable
to $u^2$. The smoothed linear term has the first bound in force (5).
This proves (2).

For the scalar at a single time $s\in J$ the following identity
is understood as an equality of analytic functions in the
**specified initial frame**. Write $\bar U_v$ for the reference
field in that frame at $v$, and $G_1=G\circ\Phi_{s-v}$. Then
$$
 \begin{aligned}
   D_{\rm H}(G\circ\Phi_s)
        &=G_1'(\bar U_v)[N_v]+E_s,\\
   |E_s|&\le C\ell^C A_0
       \big(R/u^3+R q u^{-5/2}+R q^2/b^2\big)
                      \le C'\ell^C A_0 R^{-1/4}.                    \tag{3}
 \end{aligned}
$$
Use force (4) and (2) here. The Gaussian part uses iteration
(4) at $u$, where $w_R(\min(R,u))\le C$. In the retained
direction the first variation transported from $v$ to $s$ acts
on $G$ by precisely the derivative of $G_1$ at $\bar U_v$.
The possible additional site transformation is immaterial
to this invariant scalar. Both terms of (3) need not separately
be invariant as functions of the initial links.

## 2. Differentiating at the early time

For $t\in I$ use the reference field after time $t$ as the
initial field of §1. Write it as $U_0$, with logarithms $X_0$.
Perturb it to $U_z=e^{zY}U_0$, with $Y=K_t Z$ from the
**outer** relative flow and its one contracted standard Gaussian.
For the reference evolution from $U_z$ write its time-$v$ value as
$e^{\eta(z)}\bar U_v$, with $\eta(0)=0$. Put
$\zeta=\eta'(0)$ and $\xi=\eta''(0)$. Write $\dot N,\ddot N$
for the derivatives of $N_v(U_z)$ at zero in the fixed axes.
We need the following bounds, where the norm without a smoothing
length on a link array is the maximum component norm,
$$
 \begin{aligned}
 (\mathbb E\|\zeta\|_1^{\,2})^{1/2}
                       &\le C\ell^C b^{-3/2},&
 \|\mathbb E\xi\|_\infty&\le C\ell^C q b,\\
 \|N_v\|_\infty&\le C\ell^C q^2,&
 (\mathbb E\|\dot N\|_\infty^2)^{1/2}&\le C\ell^C q,&
 \|\mathbb E\ddot N\|_\infty&\le C\ell^C q b .
 \end{aligned}                                                       \tag{4}
$$
On $\zeta$ alone the subscript $1$ denotes the **domain norm at
initial smoothing one** of iteration §1, not a sum norm.
We give the details since taking an absolute second moment
before the two final color cancellations would lose the gain.

For $\zeta$ the linear kernel consists of $K_t$, a bounded
sitewise initial chart map, the linearized reference evolution
over $v$ and a bounded sitewise final chart map. The product
has a block bound $C b^{-4}e^{-c\,\mathrm{dist}/b}$ by heat (6),
since $r\le b$. This is enough for all segments by heat §4,
and the two unscaled differences cost bounded shifts. Thus
the first estimate in (4) holds.

Scale the initial logarithms **before** the outer evolution
by a single complex variable through radius
$c/(q b\ell^P)$ with sufficiently small fixed $c$. This is
larger than two for large $R$ after choosing the original domain
constant small. Up to time $t+v$ one only needs the supremum
ball of radius $c/(b\ell^P)$, exactly as in contracted §1.
The band terms of $N_v$ have length at most $b$.
On this disk $|\mathbb E\xi_e|\le C\ell^C$ at every bond.
In detail the initial second logarithm variation is bounded
in first probability mean by $C$ by the local chart and the
bounded variance of $Y$. At elapsed time $w\le v$ the first
logarithm variation and its difference have component second
norms bounded by $C l^{-2}$ and $C l^{-3}$ for
$l=\sqrt{1+w}$. Use the last heat kernel of length $l$ in
the product above and bounded sums for the earlier factors.
The second variation of the reference equation has the
linearized propagator of heat §3 and a quadratic forcing
with the second bound of heat (4), by the same constant-array
test on the reference equation. The force in first mean is at
most $C l^{-5}$. Integrating and applying the final bounded
chart derivatives proves the bound. At zero **background**
the expectation is zero by simultaneous adjoint rotation of
all Gaussian variables. Cauchy on the disk therefore gives
the second estimate of (4).

For $N_v$ itself one has, on a supremum ball
$\|\log U\|_\infty\le c/(b\ell^P)$,
$$
               \|N_v(U)\|_\infty\le C\ell^C\|\log U\|_\infty^2 .
                                                                    \tag{5}
$$
On the outer ball the integral in contracted (8) is bounded
by $C\ell^C/b^2$ as follows. For each $\lambda\le b$ use
the local supremum ratio $C\ell^2\lambda\|\log U\|_\infty$
in (6) there. This bounds the nonlinear local source by
$C\ell^C\lambda^{-3}\|\log U\|_\infty^2$. The evolved reference
has size $C\|\log U\|_\infty$ and first difference at most
$C\|\log U\|_\infty/\lambda$, by the heat proof with the free
supremum bound and the smallness through length $b$.
The linear term and its first difference cost
$C\ell^C\lambda^{-2-j}\|\log U\|_\infty$ for $j=0,1$ by the
linear one-norm kernels in contracted §2 and force (3), also
bounding their row sums by translation. Their product in
$\mathcal A$ has the same integrated cost. The initial force
remainder uses the supremum ratio for every $h\le b$ in (2)
of the force proof. This proves (5), also on smaller balls.

On the original field $\|X_0\|_\infty\le C q$. Cauchy at that
size proves the bound on $\dot N$ using
$(\mathbb E\|Y\|_\infty^2)^{1/2}\le C\ell^C$.
On the larger scaling disk use Cauchy on a further increment
of size $c'/(b\ell^P)$ in the supremum norm. This bounds the
second directional derivative in mean by $C\ell^C$, using (5)
and the chart. Its expectation is an analytic function
of the original scaling variable, since the two Gaussian
slots are contracted bilinearly. At zero background it vanishes
by color rotation, including for the subtracted linearization.
Cauchy on this disk gives the last estimate in (4).

## 3. Completing the two derivatives

Use the outer identity force (4) on $\mathcal L_J G$.
For its mean term the scalar $\mathcal L_J G$ on the initial
smoothing-one domain has size $C\ell^C A_0 R^2$ by iteration
(2) and $u\ge R^{49/50}$. Force (5) bounds the outer mean
direction in maximum norm by $C\ell^C q$. A unit maximum norm
costs at most $C\sqrt R$ in the smoothing-one domain norm.
Thus this differentiated term integrated over $I$ costs
$C\ell^C A_0 R^{5/2}r^2$.
For the outer Hessian use the chart $U_z$ in §2. This is
valid even though the two terms on the right of (3) need
not be invariant separately, since their sum at **every**
$U_z$ near zero is the desired scalar. The error of (3)
costs, after the two integrations, at most
$$
       C\ell^C A_0 u^2 r^2 R^{-1/4} R/r^3
                                    \le C'\ell^C A_0 R^{11/4}
$$
by Cauchy and heat (7).

For the retained term apply derivatives at $(0,0)$ of
$G_1(e^{Y_1}e^{Y_2}\bar U_v)$. This analytic function has
absolute value bounded by $C A_0$ in two balls of domain
norm $c q$ at smoothing one, by heat (2) through $s-v$ and
the bounded terminal weight at $u$. The expression to
differentiate is its first derivative in $Y_1$ at zero
on $N_v(U_z)$ with $Y_2=\eta(z)$. The four types of terms
have inputs
$$
       (N_v,\zeta,\zeta),\qquad (N_v,\mathbb E\xi),\qquad
       (\dot N,\zeta),\qquad \mathbb E\ddot N
$$
with the two random first derivatives averaged after pairing.
By Cauchy and (4), their total absolute mean **after contraction**
is bounded by
$$
 C\ell^C A_0\big(R b^{-3}+\sqrt R b+
                         R b^{-3/2}+\sqrt R b\big)
        \le C'\ell^C A_0 R^{13/16}.
$$
Indeed a maximum norm costs $C\sqrt R/q$ in a Cauchy slot
and $\zeta$ costs $C\ell^C\sqrt R b^{-3/2}$ in second mean.
Multiplying by $C u^2 r^2$ gives an exponent at most
$2+1/25+13/16<29/10$. This proves (1).

## 4. Three arbitrary time intervals

For any three intervals of the stated type with length
parameters at most $C R$, the scalar size of the composition
in (1) of iteration is at most
$$
                \boxed{C\ell^C R^{9/2-1/25} A_0 .}                 \tag{6}
$$
Indeed for any parameter $d$ in $[R^{1/50},R^{49/50}]$,
the weighted factor $D(d,a)w_R(\min(d,R))/w_R(a)$ is at most
$C R^{3/2-1/25}$ by expansion of the two terms. If two
consecutive parameters are both shorter, their product
with the intermediate weight cancelled is at most $C R^{5/2}$
since both $D$ factors are bounded by $C R$.
If both are longer it is at most $C R^{3/2}R^{1+1/50}$
by taking the second input smoothing length at least $R^{49/50}$.
In all three cases the remaining factors cost at most
$C\ell^C R^{3/2}$ each. In any alternating triple a shorter
one occurs immediately to the left of a longer one, giving
(1) with an even larger saving. Constants can be removed
between applications because $\mathcal L_I$ kills constants.
No estimate of a higher gauge derivative by the unweighted
dimension of the torus occurs in (6).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
