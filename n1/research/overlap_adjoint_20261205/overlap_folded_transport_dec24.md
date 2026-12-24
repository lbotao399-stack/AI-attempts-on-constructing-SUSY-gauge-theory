# Returning a local change of variables to the original thermal integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.1 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [local bands (1)–(5)](overlap_folded_bands_dec24.md)
at **39e8b46ba93e8a0687697ecda51b8ce117afb108**,
on main **e83e3c34c00a9a8dab7eb83c2b98f9b35fdb4e46**.

## 1. A sufficient estimate involving only a local scalar

Keep $F,W_s,J,q$ and $\ell$ of the local bands.
Write $dU$ for product probability Haar, $g_\beta=d\mu_\beta/dU$
for the original gauge density and
$\mathbb P_{\rm g}=g_\beta\,dU/Z_{\rm g}$.
Use the positive Majorana mass range
$e^{-B\beta}\le m\le e^{-b_0\beta}$, $0<b_0<B$ fixed,
and $v=e^{-b_0\beta/2}$. As in
[physical mass comparison (1)](overlap_thermal_flow_comparison_dec24.md),
$d\nu_s=e^{W_s}\,d\mathbb P_{\rm g}/\mathbb E_{\rm g} e^{W_s}$.

Suppose $\Psi$ is a bi-Lipschitz change of links from the open
positive gauge support onto itself. Let $J_\Psi$ be its absolute
Haar Jacobian. The chord norm below is the maximum over bonds.
Assume for some scalar $c_\beta$ independent of the field and
numbers $\epsilon_\beta\ge0$,
$$
 \begin{aligned}
 \|\Psi U-U\|_\infty &\le\beta^{-1}\ell^{-3},\\
 R(U)&=F(\Psi U)+\log\frac{g_\beta(\Psi U)J_\Psi(U)}{g_\beta(U)}
                                                          -c_\beta,\\
 |R(U)|&\le V\epsilon_\beta
                    +o(\ell^{2D_1-1})J(1/2;U)
                         \quad\text{almost everywhere}.
 \end{aligned}                                                       \tag{1}
$$
A uniform upper bound on $R$ as in (1) and the lower bound
on the pure event used below suffice. The rejected-cube count
may include any fixed number of additional families with the
same last estimate of local bands (5), provided all those
counts are zero on that pure event. The constant $c_\beta$
can be extensive and no approximation to its value is required.

For the event $\mathcal G$ of
[segment averages §1](overlap_path_frames_dec20.md)
with a sufficiently large fixed chord constant and sufficiently
small fixed length constant,
$$
 \boxed{\begin{aligned}
  -V^{-1}\log\nu_s(\mathcal G)
   &\le 2\epsilon_\beta+C\ell^9\beta^{-4},\\
  0\le V^{-1}\log(Z_v/Z_m)
   &\le 2\epsilon_\beta+C\ell\,\beta^{-76/25}.
 \end{aligned}}                                                       \tag{2}
$$
In particular $\epsilon_\beta\le C\beta^{-3-\delta}$ for
any fixed $\delta>0$ is sufficient for the ordinary surplus
in C14.1 by [the physical trace test](overlap_thermal_flow_target_dec24.md)
and [positive (6)](overlap_thermal_probe_positive_dec24.md).
Equation (2) is conditional on (1).

Take the same coarse length $r$ for two pure events, the largest
ternary power through $\delta_0\beta/\ell^2$. First choose a
permitted rectangle constant $K$ of segment averages, use $2K$
for $\mathcal G$, and choose $\delta_0>0$ small enough for
[the relative form](overlap_path_form_dec20.md) and
[removal of the floor](overlap_path_floor_dec20.md) with $2K$.
Let $\mathcal G_0$ use $K$. Its pure probability is at least
$\exp[-C(V/r^4)(1+\log\ell)]$ by segment averages (1).
All rectangles of longer side at most $9\max_h D_0$ have
chord at most $C K\sqrt{L_I\ell/\beta}$ on $\mathcal G_0$.
Indeed $9\max_h D_0<r$ eventually and the rectangle can be
cut at coarse hyperplanes, cancelling opposite interior runs
in the ordered products up to conjugation. Hence $J(1/2)=0$
there for large $\beta$.

For any such rectangle the chord change through $\Psi$ is at
most $4L_I\beta^{-1}\ell^{-3}$ by a product telescope.
It follows that $J(1;\Psi U)\le J(1/2;U)$ **everywhere**.
For the defining rectangles of $\mathcal G_0$ use instead
$L_I\le r$. The same telescope costs
$o(\sqrt{L_I\ell/\beta})$ there. For its oriented coarse edges
use $r\beta^{-1}\ell^{-3}=o(\sqrt{r\ell/\beta})$. Thus
$\Psi(\mathcal G_0)\subset\mathcal G$ with the actual coarse
edge conditions, without any subsequent gauge fixing.

Apply the Haar area formula on the positive support, using
local bands (5) and then (1) with $P=6$. The full integral satisfies
$$
 \begin{aligned}
 \mathbb E_{\rm g} e^{W_s}
 &\le e^{c_\beta+V(\epsilon_\beta+C\beta^{-6})}
       \mathbb E_{\rm g}
        \exp\left((C\ell^{16}+o(\ell^{2D_1-1}))J(1/2)\right)\\
 &\le e^{c_\beta+V(\epsilon_\beta+C'\beta^{-6})}.
 \end{aligned}
$$
For the lower integral keep just the image of $\mathcal G_0$.
Both rejection counts vanish in the relevant coordinates, so
$$
 \mathbb E_{\rm g}[\mathbf1_{\mathcal G} e^{W_s}]
 \ge \exp[c_\beta-V(\epsilon_\beta+C\beta^{-6})]
                                      \mathbb P_{\rm g}(\mathcal G_0).
$$
Divide and use $(1+\log\ell)/r^4\le C\ell^9\beta^{-4}$.
Apply physical mass comparison (1). This proves (2) in the
original unsquared vacuum units.

## 2. A differential version

For $0\le p\le1$ let $\mathcal V_p$ be a time-dependent smooth
right-translated velocity on the compact product, continuous
in $p$ with continuous first link derivatives. Suppose the
normal velocities vanish on every boundary face of the support.
It suffices, and avoids regularity of the intersection of those
faces, to set all four velocities of a plaquette equal to zero
whenever its chord lies in a fixed neighborhood of the boundary
of the collar. Use this latter condition below.
Write $E_{\rm tot}$ for the sum of fundamental plaquette deficits,
$w$ for the smooth collar factor and $\operatorname{div}$ for the
product Haar divergence. Set
$$
 \begin{aligned}
 \dot U(p)&=\beta^{-1}\mathcal V_p(U(p)),\qquad U(0)=U,\\
 R_p&=F-\mathcal V_p E_{\rm tot}
       +\beta^{-1}\left(\operatorname{div}\mathcal V_p
              +\mathcal V_p\log\prod_{f\ {\rm faces}} w(U_f)
              +p\,\mathcal V_p F\right).
 \end{aligned}                                                       \tag{3}
$$
Assume the maximum bond speed of $\mathcal V_p$ is at most
$\ell^{-3}$. Suppose for some integrable scalar $c(p)$
and a uniform small coefficient,
$$
       |R_p-c(p)|\le V\epsilon_\beta+
                        o(\ell^{2D_1-1})J(3/4)                       \tag{4}
$$
almost everywhere. Then $U(1)=\Psi U$ satisfies (1) with
$c_\beta=\int_0^1c(p)\,dp$.

Indeed the time maps and inverse time maps exist with finite
Lipschitz constants at each fixed cutoff. A plaquette sufficiently
near any wall is stationary, including under reverse evolution.
Thus positive support is preserved both ways. The chord displacement
up to every time is bounded by the integrated speed. Consequently
$J(3/4;U(p))\le J(1/2;U)$ by the preceding rectangle estimate.
Differentiate $pF(U(p))$ plus the logarithms of the gauge density
and the Haar Jacobian of the time map. The derivative is
$R_p(U(p))$ by the product divergence formula, since
$\log g_\beta=\mathrm{const}-\beta E_{\rm tot}+\log\prod_f w(U_f)$.
For the Lipschitz function $F$ this chain rule holds for almost
every initial field and almost every time by preservation of
null sets under the inverse maps and Fubini. The compositions
are absolutely continuous in time on each trajectory inside
the positive support. Integrate (4) to obtain (1).

The estimates in [the gauge flow (6)–(7)](overlap_thermal_flow_heat_dec24.md)
concern the directional term in (3) on passing fields. Closing
(4) requires the remaining divergence and density derivatives at
the same precision, including at intermediate values of $p$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
