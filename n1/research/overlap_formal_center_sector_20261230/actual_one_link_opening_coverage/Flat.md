# Four AP seams and commuting holonomies close to resonance

Issue [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655),
D11 adjoint overlap. Human operator Renko6626, calculation by
OpenAI Codex (subagent /root/flat). The input is main
2132234d97c878a75827fbc268fe8642d228f42d. Use the
[four-axis prescription](../../overlap_adjoint_20261205/overlap_spin_regulator_dec25.md#L19-L65)
and [D11 anchors](../../overlap_d11_nonexact_center_flux_20261226/anchors.md#L3-L80).
See also the local suppliers first_quartet_integral/local.md (L1)
at 4f99f0a73f2802cf541fdeafbdfb56ce7f72b9bf and
actual_higher_saturation_budget/Opening.md §1 at
16d3c3388c4ee82517a573a7b65eded3f7df2d18 for the deletion convention.
The [thermal flat determinants](../../overlap_adjoint_20261205/thermal_flat_determinants.md#L5-L39)
already use a cutoff and shifted Fourier sums. The
[thermal resonance calculation](../../overlap_adjoint_20261205/resonant_holonomy_spectral_review.md#L5-L40)
removes two charged waves for a time detuning. Their respective main-tree
blobs are 66e82c6e734ad47f53eb0d8c0e66c2bbf4b2ea8f and
15fc4e952d61ec7ef59ef970f9d330518371896c.
We give an independent four-AP estimate with a uniform twice differentiable
limiting log ratio and an explicit $O(N^{-2})$ error.

## 1. The field and four soft skew pairs

Use even equal sides $N\ge2$, $V=N^4$ and $B=0$. For
$\theta\in\mathbb R^4$, $\|\theta\|_\infty\le1/16$, set every
positive link in direction $\mu$ to
$$
 U_\mu(x)=\exp[-i(\pi+\theta_\mu)\sigma_3/(2N)]
$$
with $\sigma_3$ the third Pauli matrix. All fundamental faces are
identity. The original gauge density is $W_\beta(1)^{6V}>0$.
The cycles commute in $SU(2)$ and the changes are in holonomy at
fixed zero flux. Use one Majorana field in site, spin, color order,
positive exponent, $C=\mathrm{spinJ}^{-1}\Gamma$,
$\operatorname{Pf}C=1$, $D_m=D+m(1-D)$. Write $p_{\rm AP}$ for
$\operatorname{Pf}(CD)$ at **identity links**, a field value.
For comparison with the wrap convention of [Local](Local.md) §2,
take $g(x)=\prod_\mu U_\mu^{x_\mu}$ with representatives $0,\ldots,N-1$.
Then $g(x)U_\mu g(x+e_\mu)^{-1}$ is identity off the outgoing wrap
and $U_\mu^N$ on it. This periodic site change preserves the AP
seams and acts by real adjoint rotations with determinant one.

In the adjoint the axis color is neutral and the charged eigenphases
per hop are $\pm(\pi+\theta_\mu)/N$. The AP Fourier labels on each
axis contribute $(2k_\mu+1)\pi/N$. Thus the three grids, up to
relabeling, are
$$
 p=(2\pi k+t)/N,\qquad k\in(\mathbb Z/N)^4,\qquad
 t=\tau=(\pi,\pi,\pi,\pi),\quad \theta,\quad -\theta .
$$
In particular the neutral grid stays AP even at $\theta=0$. With
$u_\mu=1-\cos p_\mu$, $b=\sum_\mu u_\mu-1$, the actual mass-one
Wilson stencil gives
$$
 E^2=b^2+\sum_\mu\sin^2 p_\mu=1+2\sum_{\mu<\nu}u_\mu u_\nu,\qquad
 D(p)=\frac12\left(I+\frac{b I+i\sum_\mu\gamma_\mu\sin p_\mu}{E}\right),
 \qquad D(p)^\dagger D(p)=G(p)I,\quad G(p)=\frac{1+b/E}{2}.
$$
This follows by pairing the two hops with the complementary spin
projections and using the Euclidean Clifford relations. The opposite
Fourier convention negates every sine. The full index is zero because
$\operatorname{tr}_{\rm spin}\Gamma=\operatorname{tr}_{\rm spin}\Gamma\gamma_\mu=0$
in each block.

For momentum distance $\rho$ from zero modulo $2\pi$,
$$
 \min(\rho/\pi,1/\sqrt2)\le\sqrt{G(p)}\le\rho/\sqrt2 .
 \tag{F1}
$$
Indeed at $b\le0$, $G\ge(1+b)/2\ge \rho^2/\pi^2$, while
$G=\sum\sin^2 p_\mu/[2E(E-b)]\le\rho^2/2$. At $b\ge0$ use
$1/2\le G\le1$ and $\rho^2/2\ge\sum u_\mu\ge1$.
Exclude the label $k=0$ in each charged grid. The remaining distances
are at least $(2\pi-1/16)/N$ for charged colors and $2\pi/N$ for
the neutral color. Thus every remaining singular value is at least
$1/N$. The omitted height $s=\sqrt{G(\theta/N)}$ satisfies
$$
 \frac{|\theta|}{\pi N}\le s\le\frac{|\theta|}{\sqrt2 N}
 \le\frac1{10N},\qquad
 s=\frac{|\theta|}{2N}\big(1+O(|\theta|^2/N^2)\big)
 \tag{F2}
$$
with Euclidean $|\theta|$. The expansion uses $G(p)=\rho^2/4+O(\rho^4)$.
When $\theta_\mu=\alpha$ on every axis, setting $t=\alpha/N$ gives
$s^2=t^2+\frac23 t^4+O(t^6)$.

Each of the two omitted waves has four complex spin slots. In the
increasing singular list counted once per skew pair, exactly four
slots have height $s$. The rank-eight projection has site trace $8/V$
by the constant modulus of each Fourier wave, also after the change of
gauge. The slots account for two quartet factors
$(s^2+(1-s^2)m^2)^2$ in the signed mass polynomial, including
$m^4$ at exact resonance. Each remaining four-spin block contributes
$G(p)$ to the complementary product. This square-root determinant
count uses the orientation by continuation from $m=1$ in the anchors.
For $H_j$ the product after the first $j$ skew slots,
$$
 H_0=c_0=s^4H_4,\qquad H_1=s^3H_4,\qquad H_2=s^2 H_4,\qquad
 H_3=s H_4,\qquad H_4>0.
 \tag{F3}
$$
At resonance $H_4=[m^4]\operatorname{Pf}(CD_m)$, while $H_2=0$.
In particular the exact center of this family is outside the open
set requiring $H_2>0$.

## 2. Ratio with the identity-link field, including the zero

Uniformly throughout the closed angle cube,
$$
 \boxed{\quad
 \log\frac{H_4(\theta)}{N^4p_{\rm AP}}
 =\mathcal L(\theta)+O_{C^2}(N^{-2}),\qquad
 \left|\log\frac{H_4(\theta)}{H_4(0)}\right|\le C|\theta|^2 .
 \quad}                                                             \tag{F4}
$$
All constants are absolute. In particular $N^{-4}H_4$ is comparable
to $p_{\rm AP}$ on **both** sides. The factor $N^4$ for the deleted
product matters when weighting near-resonant sets.

Use $\eta(y)$ radial on $\mathbb R^4$, zero for $|y|\le1$, one
for $|y|\ge2$. In the annulus use the integral of $x^8(1-x)^8$
from $0$ to $(|y|^2-1)/3$ divided by its integral over $[0,1]$,
so $\eta$ is $C^8$. On the momentum torus take
$$
 f_N(p)=\eta(Np)\log(N^2 G(p))
$$
with zero extension at zero, using the principal cube. The cutoff
is constant near the cube boundary. Write
$S_N(t)=\sum_k f_N((2\pi k+t)/N)$. By (F1) and the grid distances
the cutoff acts only on the two omitted labels, replacing those
logarithms by zero. Reflection gives $S_N(\theta)=S_N(-\theta)$.
The neutral grid cancels one copy at identity links. The difference
of two missing $\log N^2$ terms gives the exact relation
$$
 \log\frac{H_4(\theta)}{N^4p_{\rm AP}}
 =2(S_N(\theta)-S_N(\tau)).
 \tag{F5}
$$

Let $g_N(y)=f_N(y/N)$ on $Q_N=[-\pi N,\pi N]^4$ and set
$g(y)=\eta(y)\log(|y|^2/4)$ on $\mathbb R^4$ with the same zero
extension. For the Euclidean Laplacian $\Delta$, the fourth iterate
$\Delta^4 g$ is supported on $1\le |y|\le2$, since in four dimensions
$\Delta^2\log |y|^2=0$ away from zero. We claim
$$
 \|\Delta^4(g_N-g)\|_{L^1(Q_N)}\le C_1 N^{-2}.                       \tag{F6}
$$
Indeed $\log(4G(p)/|p|^2)$ has derivatives of order $j=0,\ldots,8$
bounded by $C_j|p|^{2-j}$ on $0<|p|\le1$. To check this,
$4G(p)-|p|^2$ is smooth with Taylor terms of degree at least four.
Differentiating its quotient by $|p|^2$ gives those bounds, and the
ratio inside the log stays bounded below by (F1). On $1\le|y|\le N$
the scaled difference before cutoff thus has derivatives bounded by
$C_j N^{-2}|y|^{2-j}$. Cutoff derivatives are confined to $1\le|y|\le2$.
The eighth derivative integral costs at most
$C N^{-2}(1+\int_1^N r^{-3}\,dr)$. On the rest of the cube
$\Delta^4g=0$ and the scaled periodic log has eighth derivatives
$O(N^{-8})$ on volume $O(N^4)$. This proves (F6).

Use the Fourier convention
$\widehat f(l)=(2\pi)^{-4}\int f(p)e^{-il\cdot p}d^4p$ on the torus.
For $m\in\mathbb Z^4\setminus\{0\}$ periodic integration by parts
gives
$$
 \begin{aligned}
 V\widehat f_N(Nm)
 &=\frac1{(2\pi)^4|m|^8}
     \int_{Q_N}\Delta^4g_N(y)e^{-im\cdot y}\,d^4y\\
 &= a_m+O\big(N^{-2}|m|^{-8}\big),\\
 a_m&=\frac1{(2\pi)^4|m|^8}
     \int_{\mathbb R^4}\Delta^4g(y)e^{-im\cdot y}\,d^4y .
 \end{aligned}
$$
The integral for $a_m$ is absolutely convergent. The finite grid
sum kills all frequencies outside $N\mathbb Z^4$ and the constant
mode cancels in (F5). Since $\sum_{m\ne0}|m|^{-6}<\infty$, (F4)
follows through two derivatives with
$$
 \mathcal L(\theta)=2\sum_{m\ne0}a_m
       (e^{im\cdot\theta}-e^{im\cdot\tau}).
$$
For explicit uniform bounds take
$D_*=(\|\Delta^4g\|_1+C_1)/(2\pi)^4$ with the constant in (F6).
Then the absolute log ratio in (F5) is bounded by
$4D_*\sum_{m\ne0}|m|^{-8}$, and its Hessian norm by
$2D_*\sum_{m\ne0}|m|^{-6}$. Evenness gives the second bound of
(F4) with $C=D_*\sum_{m\ne0}|m|^{-6}$.

Combining (F2)–(F4), for $j=0,1,2,3$,
$$
 H_j(\theta)=N^j p_{\rm AP}
 \left(\frac{|\theta|}{2}\right)^{4-j}
 \exp\big(\mathcal L(0)+O(|\theta|^2+N^{-2})\big).
 \tag{F7}
$$
The equality at zero is understood by continuity. In particular,
on the equal-angle diagonal $H_1$ has cubic vanishing with scale
$N p_{\rm AP}$. These are fieldwise statements on actual admitted
links. They give no positive Haar mass for the flat submanifold,
no comparison of different flux laws and no lower bound on the
integrated ordinary coefficient.

## 3. Exact checks

Run `python3 -I -B flat_checks.py` with SymPy. It checks the four-spin
characteristic polynomial, paired mass polynomial, equal-angle series,
radial biharmonic identity away from zero and cutoff jets. Separately
it encloses the actual products on three even lattices using rational
arithmetic and integer square roots with outward rounding. Each
charged color omits one label, retaining both missing factors of
$N^2$ in the comparison. The following are closed enclosures of
$10^7 H_4/(N^4 p_{\rm AP})$, with diagonal detuning
$\alpha=2N\arctan(1/(32N))$ in the last column.

| $N$ | Resonance | Detuned |
|---:|---:|---:|
| 2 | [10347688, 10347689] | [10250589, 10250590] |
| 4 | [1267274, 1267275] | [1264842, 1264843] |
| 8 | [899290, 899291] | [898024, 898025] |

The finite checks test the normalization independently of the quadrature
proof. Uniformity in $N$ and in the four angles follows from §2.
