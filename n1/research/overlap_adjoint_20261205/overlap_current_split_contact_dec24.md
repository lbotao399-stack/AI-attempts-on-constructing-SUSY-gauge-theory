# A four-field contact at the physical powers, including zero sea mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap C14.2, D01.2,
E10.2 and E13.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [root bounds (1)–(5)](overlap_current_split_roots_dec24.md)
through **58bef5a909e67329cab6b3aab6c3218f0dbc6b59**.
Take the same [thermal law](overlap_joint_pressure_dec24.md),
all periods $i\ge j+c_0$, the original compact lift and
$\ell=1+\log\beta$. In this calculation the equation and
ordinary data have **empty** transports on the fine grid.
Take the unmodified [current](overlap_current_flow_residue_dec24.md)
and retain the original equation self-contact correction.

## 1. Test and result

At site $x$ with $X=ax$, use the following counting columns
and fields, ordered as displayed, with both chiralities.
The three lists have distinct odd tags $\theta_i$ on the left.
$$
 \begin{array}{lll}
 \text{equation}&v_i(x)=a^2 e_i(X)
                      &a^{-1/2}v_i^T D_m\lambda\\
 \text{ordinary}&v_i(x)=a^2 f_i(X)
                      &a^{1/2}v_i^T\lambda\\
 \text{current}&v_j(x)=a^2
       \displaystyle\sum_{p\ {\rm planes}}h_{j,p}(X)\otimes F_p(x)/g
                      &a^{-3/2}v_j^T\lambda .
 \end{array}
$$
Here $e_i,f_i$ are spin-color profiles, $p$ ranges over the
six increasing planes, and a current spin component with
test $f_j$, axis $\mu_j$ and component column $\zeta_j$
uses $h_{j,p}=(\gamma^p\gamma_{\mu_j})^T\zeta_j f_j$.
Take the unit compact $C^{40}$ balls, also allowing
independent spin profiles on the planes. There is no
independent noise at this finest level. The adjoint metric
and spin charge are unchanged. Write $e_{i,k}$ for the
spin column in adjoint coordinate $k$.

Take the fixed finite polygonal graph with products $W$
and probability Haar $dW$ of [massless contacts §2](overlap_massless_contacts_dec23.md),
identifying inverses, subdivision and repeated readings as there.
Use $I_0=K(p,p;0)>1/14$ of [residue §§3–4](overlap_current_products_residue_dec23.md).
Define the following exterior quadratics in the indicated tags,
and the quartic $Q$:
$$
 \begin{aligned}
 M_*&=\sum_{\substack{i\ {\rm equations}\\j\ {\rm ordinary}}}
                \theta_i\theta_j\int e_i(X)^T C^{-1} f_j(X)\,d^4X,\\
 z_p^k(X)&=\sum_{\substack{i\ {\rm equations}\\j\ {\rm currents}}}
                \theta_i\theta_j e_{i,k}(X)^T C^{-1} h_{j,p}(X),\\
 Q&=\frac{I_0}2\int
    \sum_{\substack{p\ {\rm planes}\\k\ {\rm adjoint\ metric}}}
                        z_p^k(X)z_p^k(X)\,d^4X .
 \end{aligned}                                                       \tag{1}
$$
The last product is bilinear without complex conjugation.
Below the sum on coordinates of the adjoint metric uses
its orthonormal frame.

Use the radii of [entire §1](overlap_current_split_entire_dec24.md)
and sum coefficient variations on the graph with those weights.
For $a/\sqrt\ell\le m\le1$ take from the normalized product all
matchings with **no current paired to another current**. For
this component of the polynomial the limit in that norm is
$$
                 \boxed{\displaystyle e^{M_*+Q}\,dW .}             \tag{2}
$$
The error tends to zero uniformly for every fixed finite radius
and the indicated profiles, masses and periods. With at most
one current this is the full unmodified word. It is also the
full word whenever the number of equations is the total
number of other fields. In the latter degrees (2) holds
throughout $0\le m\le1$ in the original vacuum units.
More equations give zero. In field order apply
$(-1)^{d(d-1)/2}$ to total degree $d$.

There are two more versions on the **whole** polynomial.
Apply [the Taylor subtraction](overlap_current_split_jets_dec24.md)
to current pairs only when $m\ge\tau=a^{1/5}\beta^{-1/3}$,
or the [shrinking-range subtraction](overlap_current_split_separated_dec24.md)
to current pairs only when $m\ge\Lambda=2a\beta\ell^2$.
In both cases (2) holds without dropping any matchings.
Only these last two statements require a large physical mass.

## 2. Reduction to the equation contacts

Write $M_a$ for $M_*$ with the integrals replaced by the
$a^4$ lattice sums, $B$ for the quadratic with entries
$a^{-2}v_i^T C^{-1}v_j$ on equation–current pairs and
$T$ for the quadratic on ordinary–current pairs of
[roots (1)](overlap_current_split_roots_dec24.md). At positive
mass the component in (2), after division by $p_m$ but
before gauge integration, is exactly
$$
                       e^{B+T}H ,
$$
with $H$ the elementary exponential of
[joint §1](overlap_current_split_joint_dec24.md). This follows
by expanding that factorization with the entire original
ordinary–current contraction, including the high spectrum.
At equal numbers of equations and other fields the undivided
formula is simply
$$
                         p_m e^{B+M_a} .                            \tag{3}
$$
Each equation must consume a distinct other tag. This
identity for those coefficients holds at fixed links at
$m=0$ by polynomial continuity before division. In particular
there is no missing charged term on a vacuum zero in (3).
No deletion of selected pair types on a kernel is used.

Here are details that give uniformity on the positive
interval. The fine columns in the first two lists have
bounded norm and root weights $d_i\le1$ for unit site data.
Any constant enlargement of the square-sum ball, from
the support volume, is absorbed in the radii. Let $L_a$
denote the fine ordinary quadratic of $H=e^{M_a+L_a}$.
For $a/\sqrt\ell\le m\le a^{1/2}$,
$t=m/\sqrt{1-m^2}$ lies in the range of
[pressure (2)](overlap_joint_pressure_dec24.md) for suitable
fixed endpoints $B_0>b_0>0$ of the exponential interval.
For a fine ordinary column $v$,
$$
 \begin{aligned}
 \mathbb E_m\|m D_m^{-1}C^{-1}v\|_2^2
 &=\mathbb E_m\langle C^{-1}v,B_t C^{-1}v\rangle\\
 &\le \|v\|_2^2\,V^{-1}\mathbb E_m\operatorname{Tr} B_t
                  \le C\beta^{-4-2\epsilon},\qquad\epsilon=10^{-8}.
 \end{aligned}
$$
The off-site blocks have zero mean by separate site
rotations, and the diagonal traces agree by signed translations.
Here $V=N^4$. Each $L_a$ entry is thus at most
$C\sqrt\ell\,\beta^{-2-\epsilon}$ in the second moment
norm and $C\sqrt\ell$ deterministically. For $m>a^{1/2}$
use $Ca^{1/2}$ deterministically. For every fixed $u\ge2$,
interpolation gives
$$
 \|H-e^{M_a}\|_{r,u}
   \le C_R e^{C_R\sqrt\ell}
       (\sqrt\ell\,\beta^{-(4+2\epsilon)/u}+a^{1/2})=o(1).
$$
Indeed expand the difference, paying for one ordinary
entry in $L^u$ and all others in the supremum norm.
The bound holds also for smaller moments by monotonicity.
Since $M_a-M_*$ has weighted absolute norm $O_R(a)$ by
the first derivative bound, [roots (5)](overlap_current_split_roots_dec24.md)
with $\epsilon=1$ there and Hölder imply
$$
                 \|e^{B+T}H-e^{B+M_*}\|_{r,u}=o(1).               \tag{4}
$$
The symbols $B,T,H$ refer to unmarked entries throughout.
For (3) only the $M_a$ replacement is needed.

In the two other versions following (2), the remaining
low current–current multiplier vanishes identically by
$|D_m|\ge m$. Thus the additional factor is the exponential
of just the current–current error in
[entire (1)](overlap_current_split_entire_dec24.md) or
[separated §1](overlap_current_split_separated_dec24.md).
It tends to one in every fixed moment at all radii.
This proves (4) there as well.

## 3. Independent rotations at the fine sites

At fixed $U$ average over independent site gauges with
adjoint matrices $O_x$. The law including $p_m$ is unchanged.
In this average $B$ becomes the sum over sites of
$$
        B_x=a^2\sum_{\substack{p\ {\rm planes}\\
                               k\ {\rm adjoint\ metric}}}
                   z_p^k(ax)\big(O_x F_p(x)/g\big)^k .
$$
All $B_x$ commute. The entries of $O_x$ have mean zero,
and their second moment in this frame is
$\int O_{ki}O_{lj}=\delta_{kl}\delta_{ij}/3$ by invariance
and orthogonality. With $J_{pq,0}=F_p\cdot F_q/(3g^2)$,
the logarithm at one site in the exterior algebra is
$$
 \log\int e^{B_x}\,dO_x
  =\frac{a^4}2\sum_{\substack{p,q\ {\rm planes}\\
                               k\ {\rm adjoint\ metric}}}
            z_p^k(ax) z_q^k(ax)J_{pq,0}(x)
       +O_R(a^6\beta^{3/2}).                                       \tag{5}
$$
The error bound is deterministic in the sum of weighted
absolute coefficients. In fact $\|B_x\|_{r,\infty}\le
C_R a^2\sqrt\beta$ even with a componentwise supremum
on all fields and rotations. In the exponential the linear
term integrates to zero. Its terms starting at the third
power meet the displayed remainder. The logarithm corrections
start at the fourth power of that bound. There are at most
$C a^{-4}$ relevant sites.

On adding (5) the error costs $C_R a^2\beta^{3/2}$.
By [upper heights (3)–(4)](overlap_current_flow_upper_dec24.md)
and the zero-displacement [clover covariance (1)–(2)](overlap_edge_clovers_dec23.md),
the leading sum converges to $Q$ in $\|\cdot\|_{r,u}$
for every fixed finite $u$. Indeed expand the four tags,
apply the weighted quadratic limit to their deterministic
profiles, and sum the products of radii, at most $C R^4$.
The Riemann error is $O_R(a)$. Distinct planes vanish,
and each equal plane yields $I_0$. These sums are bounded
in the same norms by the absolute estimate there.

For a graph test of modulus at most one, hold the
rotations at the finitely many graph endpoints fixed
while averaging all the others. Graph interiors cancel
by telescoping, including at repeated edges. The missing
sites in (5) cost $O_R(a^4\beta)$ per endpoint. Their
unaveraged $B_x$ cost $O_R(a^2\sqrt\beta)$ each.
For every fixed total degree, exponentiate the summed
logarithm using only finitely many powers, with Hölder
on their coefficients. The result tends to the corresponding
coefficients of $e^Q$ in integrated absolute error, uniformly
in the endpoint rotations. Thus after averaging also
those rotations, the graph multiplier contributes its
vacuum mean times $e^{M_*+Q}$ with a vanishing error.
The same argument allows a different unit graph test
for each coefficient, giving variation. Replace the graph
vacuum law by $dW$ by [massless contacts (2)](overlap_massless_contacts_dec23.md)
uniformly on $0\le m\le1$.

For the entire series the estimates of §2 and roots (5)
already bound the original absolute sums at doubled radii.
The limit is bounded there by $\exp(CR^2+CR^4)$, with
the doubling included in $C$. Both tails from degree $d$
therefore cost $C_R2^{-d}$ at the original radii.
This completes (2) without exponentiating an uncontrolled
quadratic clover sum on exceptional fields. For fixed
degree $d$ the same limit applies to joint compact tests
of class $C^{46d}$. On a containing box extend by zero
and take each Fourier mode times a smooth cutoff equal
to one on the support projections. Integrate by parts
46 times in a largest frequency direction in each nonzero
slot. After the $C^{40}$ prices the sums of
$(1+|k|)^{-6}$ converge in four dimensions per slot.
All diagonals in (1) use the corresponding joint test
restriction.

## 4. A nonzero unmodified coefficient

Take two equations in the same fixed adjoint coordinate
with spin components $\alpha,\beta'$ and two full currents
of the same axis $\mu$ with components $\sigma,\tau'$.
All four profiles have the same nonzero real scalar part
$f$. Write $A_p=C^{-1}(\gamma^p\gamma_\mu)^T$ in the
given spin basis. In this order (1)–(3) give the limit
$$
 -I_0 \int f^4\,d^4X
  \sum_{p\ {\rm planes}}
     \big[(A_p)_{\alpha\sigma}(A_p)_{\beta'\tau'}
             -(A_p)_{\alpha\tau'}(A_p)_{\beta'\sigma}\big].         \tag{6}
$$
The displayed subscripts are matrix row and column labels.
The minus is the crossing of the second equation with
the first current in the first term. The field-order
factor at degree four is positive. Contract the two
equation slots with $C$ in this order. For
$M_p=\gamma^p\gamma_\mu$, charge reversal and unitarity give
$M_p^T C M_p=-C$, hence
$A_p^T C A_p=-M_p C^{-1}M_p^T=C^{-1}$.
The alternating minor supplies twice this matrix and
there are six planes. The contracted limit is
$$
                   \boxed{\displaystyle
             -12 I_0 C^{-1}\int f^4\,d^4X .}                       \tag{7}
$$
No powers of $a$ were applied to the correlator after
insertion. This includes $m=0$ on every lattice with the
original denominator. The nonzero term is supported on
one fourfold diagonal. It comes from two equation hits.
It gives neither a separated interaction nor the stress
tensor in the current–current product. For $m=a/\sqrt\ell$
with two available currents left over, (4) has yet to be
combined with control of their low inverse. At $m=0$
the general unmatched list also requires the saturated
words on vacuum-null fields.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
