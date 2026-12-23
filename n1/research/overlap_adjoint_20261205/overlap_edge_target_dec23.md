# The bare overlap force and first variation with physical elementary rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap E10.1 and E07.1 at D02, C14 and C18. Li Botao,
operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the target, input main and November pins](overlap_collar_energy_target_dec23.md)
and [the separate gauge force bounds](overlap_exponential_collar_dec23.md)
at **1fd0a6ca0b68c8df5166c93a4c55983ae533b95d**.
The questions are the two elementary criteria in
[map 1.8](../../milestones/physical_suppliers_1_8.md).
Retain the convolution and Majorana derivatives in every product,
the complete physical Ward variation and the true normalization
in all estimates. Determine the first inverse-spacing contact
and test whether a local subtraction is sufficient.

## 1. Same regulator at positive bare masses

Keep the original [positive exponent, four-component spinor and charge](measure_and_chiral.md),
[all six clovers, current and variation (1)–(20)](ward20_current_and_defect.md),
blob **b329e53892664337843c780a5750c964309e57af**.
In particular the action, up to a field-independent term, is
$$
 S=S_{\rm gauge}-\tfrac12\lambda^T C D_m\lambda,\qquad
 S_{\rm gauge}=\sum_{p\ {\rm faces}}
                    [\beta E_p-\log w(U_p)],\qquad g^2=4/\beta .
$$
Use $Z_m$, with the same $m$ in the action, equations, contact
correction and denominator. The spatial periods are periodic
for the spinor and true time antiperiodic. The lift of each fixed
physical support can be kept clear of the spin seam.

For integers $j\to\infty$ take
$$
 b=3^j,\quad a=(32 b)^{-1},\quad
 d=3^{\lfloor\log_3(1+\log(1+j))\rfloor},\qquad
 N=32bd,\qquad \beta=\frac{3}{\pi^2}\log(1/a)+\xi e^{-(32b^2)^8}.
$$
Use an allowed $0<\xi<1$ from [the fixed-distance prescription](fixed_distance_ward_volume.md).
The physical side $aN=d$ diverges, $V=N^4$ and $\beta/\log N$
lies in a compact positive interval. The slow volume increase
allows an extensive pressure error to be paid on each physical
support. Use throughout
$$
                         \beta^{-1/4}\le m\le1 .
$$
This includes one simultaneous bare limit $m=\beta^{-1/4}\to0$.
In this entire estimate $m/a\to\infty$. It does **not** approach
a finite physical gluino mass at the level of bare engineering
dimensions. The fixed-distance massless fit, an estimate down to
$m=O(a)$ and the identification of an interacting trajectory are
separate questions. In particular no convergence theorem here is
transferred to the massless vacuum by continuity in $m$.

## 2. Elementary insertions and observed links

Use the positive physical grid of width $b$, with lower corners
at $b\mathbb Z^4$ in fine steps. Each physical edge has length
$ab=1/32$. Observe any fixed finite list of distinct positive edges
by their straight products $W$. Let $h(W)$ be a bounded measurable
test, and use product probability Haar $dg$ on that list. Where a
derivative hits this test use a $C^1$ test with the same list enlarged
by the edges of differentiation. Use the supremum norm plus the
suprema of the first derivatives in the original generator frame
as its $C^1$ norm.

For the **inserted probes** specify the following monotone path.
It leaves the action, the straight grid and their subdivision unchanged.
In cell coordinates $(x,y,z,t)\in\{0,\ldots,b-1\}^4$ let
$P=\lceil\beta^{14}\rceil$, and move from the common corner by
the ordered positive runs
$$
        y,\quad z,\quad (x-P)_+,\quad(t-P)_+,\quad
                      \min(x,P),\quad\min(t,P)
$$
in directions $y,z,x,t,x,t$, respectively, with
$v_+=\max(v,0)$. Write $R_v$ for the adjoint transport to the
corner at site $v$, with the prescribed extra spin sign on odd
rows. This changes the order of the final $x,t$ displacements
relative to a time-last path. It tests whether the two short final
runs retain a different contact. All displacements lie inside the
cell. The final two lengths in physical units tend to zero.
There is no assertion that the result is independent of this
choice. The inserted path can be specified at any width in the same
way. It is not used as a substitute for the coisometry of the
original blocking kernel.

For a smooth joint compactly supported test $\Phi$ sum over the
independent fine sites of $k$ equations, $l$ ordinary gluinos and
$n$ curvatures with factors, respectively,
$$
       a^{3/2}R_v(D_m\lambda)(v),\qquad
       a^{5/2}R_v\lambda(v),\qquad a^2 R_v F_p(v)/g .              \tag{1}
$$
Each $p=\rho\sigma$ is an independently chosen positive plane.
Use all components and the original four leaves
$F_p=\sum_{f\ {\rm clover\ leaves}}(U_f-U_f^{-1})/8$.
These are unmarked fine fields tested in a common frame.
They do not contain auxiliary coarse Gaussian fields.
For a current or breaking, insert between the odd fields and the
explicit curvatures a single additional label of the form
$$
                  a^{1/2}S_\nu(x)/g,\qquad
                    \text{or}\qquad a^{-1/2}B(x)/g ,              \tag{2}
$$
respectively, with its own fine site sum and no external color.
The powers include one $a^4$ quadrature per site.

Take the ordered Berezin **field** product in (1) and (2).
Use the entire equation–equation subtraction of
[the positive-source identity (1)](physical_gluino_equation_contacts.md),
blob **300320df98048a49fc8316a4abe5372381745765**, with $D_m$
and our transported site rows. More explicitly if $F$ stacks the
rows before $D_m$, including their powers, then in the exterior
source exponential with odd left sources $\xi_i$ multiply by
$\exp(-\xi^T F D_m C^{-1}F^T\xi/2)$.
Convert the coefficient of $u$ ordered odd variables to field order
by $(-1)^{u(u-1)/2}$. Thus in field order the bare pair of an
equation with a gluino is **minus** $C^{-1}$ at equal sites.
No equation can pair with another equation. The correction is a
polynomial multiplier, so every derivative of it is retained.
Products containing further fermion polynomials are evaluated
by expanding those polynomials with their actual order.

Use the supremum norms of $\Phi$ and its partial derivatives up
to order $8(k+l+n+2)+4$ on a fixed enlarged physical support box,
denoted by $\|\Phi\|_{C^M}$ with this order $M$. Support size and
the fixed numbers of labels and observed links may enter constants.
Neither cutoff nor physical volume may enter them.

## 3. Ordered gauge lifts

For a grid edge $e=h_1\cdots h_b$ write $P_j$ for the product
of the first $j$ links, $P_0=1$. Use
[ordered lifts (1)–(8)](ordered_physical_edge_equations.md),
blob **1e77f5a6ad3302cd3fa3fa78e171d5c94c016b5f**:
$$
 L_e(v)=\frac1b\sum_{\substack{1\le j\le b\\{\rm bonds}}}
        X_{h_j}(\operatorname{Ad}_{P_{j-1}^{-1}}v),\qquad
 L_e(v)S=L_e(v) S_{\rm gauge}
              -\tfrac12\lambda^T C(L_e(v)D_m)\lambda .             \tag{3}
$$
The direction $v$ is anti-Hermitian at the initial corner, of
norm at most one in $(v,w)=-2\operatorname{tr}_{\mathbf2}(vw)$,
with orthonormal basis $T_i=-\mathrm i\sigma_i/2$.
The fine vector field is left multiplication by $\exp(t v)$.
Every prefix omits its differentiated link. Thus the Haar
divergence is zero, subdivision is exactly that of the cited
calculation, and the induced terminal derivative is $X_e(v)$.
The rightmost derivative acts first. The derivative on an
inner direction is part of $L_1L_2 S$. In particular
$L_e(v)P_j=(j/b)vP_j$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
