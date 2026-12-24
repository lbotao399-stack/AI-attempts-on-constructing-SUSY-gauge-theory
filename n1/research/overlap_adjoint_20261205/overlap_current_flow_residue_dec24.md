# The current pole for polynomially smaller masses on every thermal period

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, D01.2 and E13.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the lower heights (1)](overlap_current_flow_projection_dec24.md)
and [upper heights (1)–(4)](overlap_current_flow_upper_dec24.md)
at **81ead070effbadcba65b5fbd2d8bf5e2ed14b329**.
Take [the physical data](overlap_current_flow_target_dec24.md)
on all the periods $i\ge j+c_0$. Keep the [residue (1)](overlap_current_products_residue_dec23.md)
of main **ecbd69174f58de0c81351b4601b8668d4b899e75**,
namely its integral $I_m$ and the gamma-traceless spin projection
$\mathcal P_{\mu\nu}=\delta_{\mu\nu}1-\gamma_\mu\gamma_\nu/4$
in the orthonormal Euclidean frame. For $p=\rho\sigma$
increasing, $\gamma^p=\gamma_\rho\gamma_\sigma$.
Use the same $M_\mu$ with color block
$\sum_{p\ {\rm positive\ planes}}\gamma^p\gamma_\mu F_p^i$
in color $i$, and
$$
         S_\mu(f)=\frac{a^{1/2}}{g}
             \sum_{x\ {\rm sites}} f(ax) M_\mu(x)\lambda(x).
$$

## 1. The absolute cost of the bottom interval

Write $E$ for the projection-valued measure of $|D|$,
using the entire eigenspace at coincidences. For columns
$v,w$ of the lower-height estimate, let $T$ commute with
these spectral projections and have norm on each nonzero
slot at $s$ at most $1/s$. Let its restriction including
zeros through $t_*=\beta^{-1/2}$ have norm at most $B$.
The map can depend on the gauge field. In particular for
$m>0$ one may use $T=D_m^{-1}$ with $B=1/m$.
Denote by $|(v,E T w)|$ the total variation of the scalar
measure in the Hermitian pairing, taken **before** gauge
integration. With profile norms at most one and $0<\delta<1/8$
fixed, for $1\le r<\infty$,
$$
 \boxed{\displaystyle
 \left\| |(v,E T w)|([0,2\delta])\right\|_{L^r(\mathbb P_m)}
   \le C_r\left[\delta(1+|\log\delta|)^2+
                  \ell^C(t_0^3+B\beta^{-2})\right],
      \qquad t_0=(\ell/\beta)^{1/4} .}                              \tag{1}
$$
Here $B$ is a deterministic bound, and $j$ is large enough
that $t_0<\delta$. On any interval $(t/2,t]$ Cauchy–Schwarz
across an arbitrary partition bounds the variation by
$2\|\Pi_t v\|_2\|\Pi_t w\|_2/t$. Use Hölder with exponent
$2r$ for each column. Double from $t_0$ up to $2\delta$
with a possible shortened last interval. The upper estimate
gives the sum of $C_r t(1+|\log t|)^2$, bounded by the first
term of (1). Double from $t_*$ to $t_0$ similarly. Now the
sum costs $C_r\ell^C t_0^3$ by the two powers in each column.
On $[0,t_*]$ use the operator bound and both projections
at $t_*$. This proves (1), including any partial end intervals.

## 2. The full unmodified ordered product

For any fixed $0<\epsilon<2$ and
$\beta^{-2+\epsilon}\le m\le1$, take the conditional
fermion expectation at $U$ with the original positive
exponent. Uniformly on this interval and in all the
specified volumes,
$$
 \boxed{\displaystyle
 \left\|a^3\langle S_\mu(\bar f)S_\nu(h)^T\rangle_{m,U} C
    -24 I_m\,\mathcal P_{\mu\nu}
        \int_{\mathbb R^4}\overline{f(X)}h(X)\,d^4X
           \right\|_{L^r(\mathbb P_m)}
                \le o(1)\|f\|_{C^1}\|h\|_{C^1}.}                  \tag{2}
$$
Indeed $D_m$ is normal, with singular value
$\sqrt{m^2+(1-m^2)s^2}\ge\max(m,s)$. Its conditional
covariance is $-D_m^{-1}C^{-1}$. Since
$C^{-1}(\gamma^p\gamma_\nu)^T C=-(\gamma^p\gamma_\nu)^\dagger$,
the left matrix before subtraction is exactly
$$
  \frac{a^4}{g^2}\sum_{x,y\ {\rm sites}}
         \overline{f(ax)}h(ay)M_\mu(x)D_m^{-1}(x,y)M_\nu(y)^\dagger .
$$
Each entry is a fixed sum of the pairings in (1), with
$B\beta^{-2}\le\beta^{-\epsilon}$. Remove heights near
zero with the continuous cutoff of the cited residue §2.
At fixed $\delta$ the cutoff inverse on $|2z-1|=1$
is continuous jointly in $z,\bar z,m$ through mass zero.
Polynomial approximation on that compact set and the
uniform Wilson polarity series leave only fixed finite
paths, with error bounded by the operator error times
$\|v\|_2\|w\|_2$. The latter product is uniformly bounded
in all fixed moments by upper heights (1) at $t=1$.

Apply the return-path estimate and (4) of upper heights
to each path displacement. The replacing of $h(a(x+e))$
by $h(ax)$ costs at most $C_e a$ for unit profiles.
Consequently each plane pair contributes the free
matrix multiplier integrated against three times its
clover symbol of [clovers (1)](overlap_edge_clovers_dec23.md).
Undo the fixed approximations. The free inverse is bounded
by $D_{\rm sc}(k)^{-1/2}$, integrable in four dimensions
as proved in residue §4. Send $\delta$ to zero using (1)
for the actual measure. The odd vector part integrates to
zero, distinct planes disappear by reflection, and the
remaining scalar integral is $I_m$. The six equal-plane
spin products sum to $6\,1$ on a diagonal axis and
$-2\gamma_\mu\gamma_\nu$ off the diagonal. This gives
$3\cdot 8\mathcal P_{\mu\nu}$ with $I_m\ge I_0>1/14$.
The factor $a^3$ in (2) measures the inverse cubic pole.

For $2l$ unmodified ordered current labels, multiply the
original normalized integral by $a^{3l}$. For any bounded
gauge multiplier of modulus at most one, the leading
term is its vacuum mean times the alternating sum over
pairings with entries $24I_m\mathcal P_{\mu\nu}C^{-1}$,
restricting the joint test to each pair diagonal and
integrating one physical four-volume per pair. The
ordering sign is the sign of moving matched odd slots
together in their original pair order. The error tends
to zero on the unit $C^{16l}$ ball of compact joint tests.
For product tests apply the conditional Pfaffian formula,
telescoping and Hölder with (2). For a joint test, on a
fixed larger physical box apply $(1-\Delta)^4$ in each
argument in the Fourier coefficient formula, with $\Delta$
the ordinary sum of second derivatives. Smooth compact
cutoffs in those arguments preserve the support margin.
The cost per Fourier mode is bounded by
$C(1+|k|)^{-8}(1+|k|)$, summable in four dimensions.
This is the same test extension as in
[products §1](overlap_current_products_extension_dec23.md).
Odd numbers vanish. No polynomial replacement of the
inverse remains in the result.

## 3. Exact zero and the remaining height

At $m=0$ the Hermitian part of (2) with $h=f$, taken
in all vector and spin slots before any gauge multiplier,
still holds on every stated period. On invertible fields
$\operatorname{Re}D^{-1}=1$. The kernel on singular fields
has at least four complex directions by the untwisted
adjoint index and real pairing used in residue §5, so
the undivided two-source coefficient is zero there.
Thus the Hermitian part reduces exactly to
$$
           \frac{a^4}{g^2}
                \sum_{x\ {\rm sites}} |f(ax)|^2 M_\mu(x)M_\nu(x)^\dagger .
$$
Apply upper heights (4) at zero offset. In addition the
full pair with inverse restricted to $|D|>t_*$ obeys
(2) at *every* $0\le m\le1$, by (1) at $B=0$ and the
same high-height argument. This last assertion concerns
a spectral restriction of the inverse only. For example
the unrestricted mass $m=a/\sqrt\ell$ leaves the cost
$\ell^{C+1/2}\beta^{-2}/a$ in (1), which does not tend
to zero. At mass zero the inverse on the remaining
positive slots has no supplied bound. Nor does two-row
vanishing on singular fields extend to four-row saturation.
The original physical current products at that trajectory,
their stress tensor and the full contact problem are open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
