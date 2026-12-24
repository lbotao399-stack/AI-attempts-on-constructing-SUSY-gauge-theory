# Current insertions and the full chain of retained fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C18 and E13.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the tests and norm](overlap_current_split_entire_dec24.md)
and [the two choices of subtraction](overlap_current_split_separated_dec24.md)
through **3ac3fe777495715564066796cbee19ba0173ad35**.
Keep the original physical row weights and arbitrary
$i\ge j+c_0$. Throughout this note $m>0$ and the same
mass is used in every insertion and the vacuum. The
[zero-mass comparison](overlap_current_split_saturation_dec24.md)
uses a different norm.

## 1. Exact contacts and a criterion on just two blocks

Take the ordering equations, ordinary tags, currents.
At given fine links let $H$ be the entire [elementary
exponential](overlap_joint_kernel_dec24.md) with the actual
shared noise. Thus it includes the ordinary fine block
$a v_i^T D_m^{-1} C^{-1} v_j$, the mixed block
$v_i^T C^{-1}v_j$, and no equation–equation term after
the original correction. Denote by $H_0$ the exponential
without the fine ordinary block. Put
$$
             B=\sum_{\substack{i\ {\rm equations}\\j\ {\rm currents}}}
                          \theta_i\theta_j a^{-2}v_i^T C^{-1}v_j .
$$
This contact is fixed by the equation and has the plus
sign in left-source order. In field order it has the
minus sign. The logarithm of the current contribution
after separating $B$ is quadratic at each field. In
particular with $m>0$ define the quadratic $T_b$ whose
only upper entries are
$$
 \begin{array}{ll}
   a^{-3} v_i^T b(M)D_m^{-1}C^{-1}v_j
          &\text{two currents},\\
   a^{-1} v_i^T b(M)D_m^{-1}C^{-1}v_j
          &\text{ordinary first and current second}.
 \end{array}                                                        \tag{1}
$$
Here $M=\Gamma D_m$ and $b$ is either choice in filter (2).
The full ordered product always restores the factor $e^B$.
Let $X$ denote the normalized coefficient polynomial with
the original equation correction and the given current
counterterm, after **factoring out** $e^B$. Then
$$
 \boxed{\begin{aligned}
 X&=e^E e^{T_b} H ,\\
 (X,E)&=
   \begin{cases}
     (e^{-B-J(P_\tau)}\mathcal Z/p_m,\ Q(K_\tau)-J(P_\tau))
                                   & b=b_\tau,\\
     (e^{-B-Q(P_\lambda)}\mathcal Z/p_m,\
             Q(K_\lambda)-Q(P_\lambda))& b=b_\lambda .
   \end{cases}
 \end{aligned}}                                                      \tag{2}
$$
At fixed degree this is a sum over disjoint partial
matchings. In a selected pair only its own endpoints
and assigned Taylor operation are removed. Interchanging
two whole pairs has even sign, while two edges using
the same odd tag give zero. Hence choosing one set of
labels first and continuing with the other possible
pairs gives the same answer also on intersections of
diagonals. The polynomial on a sublist is obtained by
setting the other sources to zero. These facts concern
the indicated pair operations and their common fine
source terms. They do not specify any independent stress
tensor or Ward variation of a new local operator.

For either choice and all $a/\sqrt\ell\le m\le1$, the
following two uniformity statements are equivalent on
any subdomain of these parameters.

1. $X$ is bounded in $\|\cdot\|_{r,p}$ at all finite
   radii and all fixed finite moments.
2. The exponential of just the two blocks (1) has
   that property.

For fixed degrees only the moments of the **entries**
of (1) are required: the corresponding statement is
equivalent to uniform moments of the coefficients
of $X$ through each fixed degree (including degree two).
The same equivalences hold with the fine ordinary–ordinary
pair list retained for $H$ and $X$, other pairs unmarked.
As usual the list is summed before forgetting any labels
in the absolute norm. The claim here is for positive
mass, irrespective of how the marked coefficients would
behave under a different limit at fixed cutoff.

To prove these assertions we verify that $H,H^{-1}$
obey the uniform bounds on this whole interval. On
$a/\sqrt\ell\le m\le a$ this is the proof of
[fibers (1)](overlap_joint_fibers_dec24.md) at level
zero, in the sum of the scalar moment norms. Indeed
negating the quadratic only changes a coefficient
of degree $2k$ by $(-1)^k$. For $a\le m\le1$ repeat
[joint series (4)–(5)](overlap_joint_series_dec24.md).
The only inputs needed for these inequalities are
$a/m\le1$, the charge action, noise square sum and
$\|\|v_i\|_2\|_{L^p}\le C\sqrt p$ for $p\ge2$.
The latter follows from [roots §3](overlap_joint_roots_dec24.md)
by gauge invariance on every prescribed root sum.
For compact clovers use [upper heights (2)–(3)](overlap_current_flow_upper_dec24.md)
with the exponential-in-$\beta$ failure probability
of [tiles (4)](overlap_current_flow_tiles_dec24.md)
and the deterministic norm $C\sqrt\beta$ on failure.
The polar and ray norms are bounded deterministically.
The skew-pair determinant argument of joint series §3
thus gives $[C\sqrt{pk}]^{2k}$ on every $2k$ tags,
including list variation, summable against
$(2R)^{2k}/(2k)!$. The same proof controls $H_0$
at every mass. For $m\ge a$ the cost of the removed
fine ordinary pair in any fixed moment is at most
$C_p a/m$ by the row estimate and projection
orthogonality. Differentiating its coefficient as in
joint series §4 gives
$$
                     \|H-H_0\|_{r,p}\le C_{p,R}a/m .               \tag{3}
$$
All statements concern the same physical kernel chain.

Now multiply by either direction of (2). Apply Hölder
with, for example, exponent $4p$ on the right, using
[entire (1)](overlap_current_split_entire_dec24.md) for
$e^{\pm E}$ or [separated §1](overlap_current_split_separated_dec24.md)
for its deterministic version. This proves equivalence
for the entire test. For the fixed-degree claim, the
degree-two entries are obtained directly by (2), and
the converse uses Hölder on each finite product. An
uncontrolled exponential series does not follow from
the fixed-degree criterion.

## 2. Intervals with no remaining current inverse

On $\tau=a^{1/5}\beta^{-1/3}\le m\le1$ with the
third- and first-order Taylor terms, or on
$\Lambda=2a\beta\ell^2\le m\le1$ with the entire
shrinking-range subtraction at $\lambda$, (1) is
identically zero. In particular on all the periods,
for arbitrary retained levels simultaneously and every
finite $R,p$,
$$
 \boxed{\begin{aligned}
 \|X-H_0\|_{r,p}&\le
     \begin{cases}
        C_{p,R}\ell^C\beta^{-1/3} &\text{Taylor rule},\\
        C_{p,R}/(\beta\ell^2) &\text{entire shrinking-range rule}.
     \end{cases}
 \end{aligned}}                                                      \tag{4}
$$
In fact apply (3) and the estimate on $e^E-1$ to (2).
For degrees from $n$ up one may insert $2^{-n}$ and
double the radii. The estimate holds for any bounded
gauge multiplier of modulus at most one, as well as
the original noise marks, since the same proof controls
the sum before gauge integration.

For clarity on the physical contact cost, for one
equation tag with a local clover and a current tag of
that plane the original mixed coefficient is exactly
$a^{-2}v_i^T C^{-1}v_j$ in this source order. The
[measured response (1)](overlap_clover_current_dec23.md)
forces a nonzero inverse-square divergence on suitable
tests. Equation (4) describes the factor after those
known contractions have been extracted. In particular
one cannot multiply its vanishing error by an unbounded
number of inverse powers of $a$ and retain (4) for
the raw product. On disjoint fine supports for all
equations and currents the factor $e^B$ is one.

For $p\ge2$ the bounds on the difference in (4) also
apply to the maximum and the square function over the
whole decreasing tower of retained gauge coordinates,
with a constant depending on $p$. Use exactly
[fibers §1](overlap_joint_fibers_dec24.md): for each
coefficient first test its list by any fixed bounded
function of modulus at most one, possibly depending
on the fine field. Condition that same scalar at
each level. The scalar Doob and martingale transform
bounds, followed by the triangle inequality in the
square function and the sum in $\|\cdot\|_{r,p}$,
give this statement. In particular these are estimates
in the original normalized gauge probabilities after
all fermions have been integrated.

Both intervals in (4) still have $m/a\to\infty$.
At $m=a/\sqrt\ell$ the equivalence of §1 and the
absolute errors on separated tests apply, but (1)
has no uniform bound from the present proof. At zero
the undivided comparison keeps additional histories
not measured by any conditional ratio in (2).
The physical content of the local difference of the
two rules, and the critical two-block estimate, are
separate outstanding requirements.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
