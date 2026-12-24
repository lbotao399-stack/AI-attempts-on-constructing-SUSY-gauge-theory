# The estimates when the heat time or force length increases

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. C14.1 at C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [locality (1)–(7)](overlap_folded_locality_dec24.md)
at **b0fd698f78246be8dbb3458dfea949d4b4c93fc5** and
[iteration (1)–(5)](overlap_folded_iteration_dec24.md).
All fields in the estimates are on the same auxiliary torus.

## 1. Sizes of a family

For a centered family $G_x$ of length $d$ use a majorant $A$
for the two estimates
$$
 \begin{aligned}
 \max_x |G_x|&\le A d^{-4}w_d(a),\\
 \max_e \sum_{x\ {\rm sites}}|\partial_e G_x|
                          &\le A d^{-3}w_d(a).
 \end{aligned}                                                       \tag{1}
$$
Each axis is included in the second bound. It is equivalent
to testing the derivative of every sum with fixed complex
site weights of modulus at most one. Also keep $A_{\rm s}$ with
$$
                \max_x |G_x|\le A_{\rm s}d^{-4}
                             \qquad\text{at }a=d .                  \tag{2}
$$
Always $A_{\rm s}=2A$ suffices. The initial band in locality
(1) has $A,A_{\rm s}\le C\ell^C$, with both bounds in (1)
even omitting $w_d(a)$. Use
[the band calculation (5)](overlap_thermal_flow_bands_dec24.md)
for arbitrary site weights, also on the auxiliary period
as in [force §1](overlap_folded_force_dec24.md). At length one
the fixed contours and differentiated Wilson hops suffice.
The subtraction at identity has zero derivative.

Let $d\le r\le\beta^{4/5}$ and $c r^2\le u\le C r^2$ with
$c>0$. On all length-$r$ domains the family
$G_x\circ\Phi_u$ satisfies
$$
 \boxed{\begin{aligned}
       \max_x |G_x\circ\Phi_u|&\le C\ell^C A_{\rm s} r^{-4},\\
 \max_e\sum_{x\ {\rm sites}}|\partial_e(G_x\circ\Phi_u)|
                        &\le C\ell^C A_{\rm s} r^{-3}.
 \end{aligned}}                                                     \tag{3}
$$
Indeed in the reference frame [heat (2)](overlap_folded_heat_dec24.md)
gives the smooth hypotheses of locality §3. The proof of locality
(5) uses the scalar bound **only at $a=d$** after cutting off
the transformed logarithms. The comparison in that proof uses
(2) of locality and costs $O_M(\beta^{-M})$. Thus (2) suffices
for the scalar on the entire smooth ball, also in the direct
case $r\le d\ell^8$. Majorants here and below may be enlarged
by an arbitrarily small inverse power to absorb such errors.
Use the relative heat kernel $K_u$ on one unit input at $e$
to take the derivative. By heat (6) its output in counting
one-norm after $j$ differences costs $C_j r^{-j}$ for each
$j\le6$. Inserting in locality (7) proves (3).
In particular both estimates are uniform in the initial
smoothing parameter at length $r$.

## 2. An interval and the first child

Let $I$ have length parameter $r$ as in iteration §1, and
$k=\max(d,r)$, with dyadic lengths. For $r>1$ suppose
$t\ge c r^2$ throughout $I$. Write
$$
 \begin{aligned}
       H_x&=\mathcal K_I G_x,\qquad V_{x,e}=\partial_e H_x,\\
       J_x&=\mathcal L_I G_x=\Delta_{\rm Haar}H_x+B\cdot\nabla H_x .
 \end{aligned}
$$
Here $V_{x,e}$ stands for the three components when paired
with a gradient. Use the collar polynomial and all bands
through $k$ with coefficient $p$ in $B$. The same estimates
hold for the subsets in force (1). On the length-$k$ domains
one has
$$
 \boxed{\begin{aligned}
 \max_e\sum_{x\ {\rm sites}}|V_{x,e}|&\le C\ell^C A/k,\\
 \max_x |J_x|&\le C\ell^C A k^{-4} D(r,a)w_k(r),\\
 \max_e\sum_{x\ {\rm sites}}|\partial_e J_x|
       &\le C\ell^C A k^{-3}(D(r,a)+\sqrt{kr})w_k(r),\\
                 D(r,a)&=k/r+r^2/a .
 \end{aligned}}                                                     \tag{4}
$$
For $r\le d$ use iteration (2) on each scalar and separately
on each weighted sum for the gradient lines. In the first
line use $r^2 w_k(r)\le C k^2$.
For $r>d$, write the integrand as
$$
                  (G_x\circ\Phi_{t/2})\circ\Phi_{t/2}.
$$
For the outer scalar $G_x\circ\Phi_{t/2}$ use (3) with $r=k$.
In the proof of iteration (2) at the input time $t/2$, keep
this scalar fixed while differentiating the field. All bounds
there hold before time integration, with the factor $r^2$
for integration removed. Thus integrate these bounds in $t$
to prove (4). One can even use $A_{\rm s}$ in that case.
This splitting applies to the invariant scalars in the moving
frame by the original semigroup identity on the real domain
and analytic continuation on the heat domains.

At the flat field, take $a=k$ in (4). The right hand side
then bounds $|J_x(1)|$ on every domain since $D(r,k)\le D(r,a)$.
After subtracting that constant the new family satisfies (1)
at length $k$ with majorant $C\ell^C k^{3/2} A$ by iteration (5).
The constant subtraction does not change any gradient.
All fields, including flat fields at subsequent steps, are
still on the same periodic torus.

There is an improvement in the first line of (4) at real
or complex inputs with smaller segment and difference parameter
$q_0$ at initial smoothing one. When $q_0\sqrt k\,\ell^P$
is sufficiently small, the bound there is
$$
                       C\ell^C A q_0/\sqrt k .                     \tag{5}
$$
Indeed each translated vector vanishes at the identity by
simultaneous color rotations. Apply Cauchy on the scaling
line of the logarithms to each weighted sum. The same
reasoning applied to a centered scalar gives the square of
this radial ratio by vanishing of its first derivative.

## 3. A force longer than the interval and the incoming density

For a dyadic $h>k$ put
$$
        J_{h,x}=p\sum_{\substack{e\ {\rm bonds}\\
                                    {\rm start}(e)=x}}
           B_{h,e}\cdot\left(\sum_{y\ {\rm sites}} V_{y,e}\right).
                                                                    \tag{6}
$$
Use the unmasked gradient of the full band on the auxiliary
torus. This family already vanishes at the identity. On the
length-$h$ domains it satisfies (1) **without** $w_h(a)$
with majorant
$$
                         C\ell^C A\,h/k .                          \tag{7}
$$
The scalar bound follows from $|B_{h,e}|\le C\ell^C h^{-3}$
and (4). For the weighted gradient use arbitrary fixed weights
$c_e$ of modulus at most one. When the derivative hits the
force, [force (2)](overlap_folded_force_dec24.md) in counting
one-norm gives $C\ell^C h^{-2} A/k$. The change between link
logarithm and translated derivatives is bounded at the base.
For the derivative of the other factor, commute the two
translated derivatives on $\sum_y H_y$, holding $c_e B_{h,e}$
fixed at this field. The commutator is supported only at
the given differentiated bond and costs at most
$C\ell^C h^{-3} A/k$ by the bounded Lie bracket.
In the new order use (4) for one gradient, on length-$k$
domains at smoothing one. A perturbation in the fixed direction
$(c_e B_{h,e})_e$ has supremum at most $C\ell^C h^{-3}$.
Its directional Cauchy cost is at most $C\ell^C k h^{-3}$:
the run bound divided by the square root of length costs
at most $\sqrt k$ times the supremum and the allowed radius
is $c_0/(\sqrt k\,\ell^P)$. Differences at smoothing one
cost bounded shifts, and the chart is iteration §2.
Thus this term costs $C\ell^C A h^{-3}$. The domain needed
for this last differentiation of the velocity is only that
of length $k$; the force is a fixed vector there. This proves
(7), including the sum over sites after optimizing the weights.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
