# The subtracted logarithm and the physical count on every larger torus

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C18 and C14.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Output [adjoint overlap](./). Input main **de619ffb6088beeed9f2a84cd8be372024c080c2**.
Map 1.11.0, ledger **07af087eb41a8178346ff6de3d4ce44caab6a7a1**,
assessment **834493ba045fb3cce9bbf225aa5f0ca0dd3bdc36**.
All previous repository inputs in this packet use this main.

[The physical means (3)–(6)](overlap_folded_means_dec24.md)
use a bounded number of cells per profile, a finite set
of fixed physical scales, no independent noise and an upper
bound on the volume. Test the normalized joint source
polynomial of the [actual kernel chain](uv20_exact_blocking.md)
with the number of resolutions, cells and ambient periods
unrestricted. The first missing bound is for the physical
resolvent on a descending cell when the side of the torus
can be arbitrarily large at fixed spacing.

## 1. Extensive terms

Keep the [thermal prescription §2](overlap_thermal_rows_target_dec23.md)
with its allowed $\xi$, original smooth collar, periodic
links and spatial spin, antiperiodic temporal spin. For
integers $i\ge j$ take
$$
 \begin{aligned}
 b&=3^j,\quad a=(32b)^{-1},\quad N=32\cdot3^i,\quad V=N^4,\\
 \beta&=4/g^2=3\log(1/a)/\pi^2+\xi e^{-(32b^2)^8},
 \qquad\ell=1+\log\beta .
 \end{aligned}
$$
Use the [November half overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64)
with Hermitian Wilson kernel $H$, chirality $\Gamma$,
[charge $C$ and positive exponent](measure_and_chiral.md)
$+\lambda^T C D_m\lambda/2$ and gauge density
$d\mu_\beta$ including product probability Haar. Thus
$$
 \begin{aligned}
 D&=(1+\Gamma\operatorname{sign}H)/2,\quad A=\Gamma D,\quad
 D_m=m+(1-m)D,\quad D_m^\dagger D_m=m^2+(1-m^2)A^2,\\
 p_m&=\operatorname{Pf}(CD_m)=|\det D_m|^{1/2},\quad
 Z_m=\int p_m\,d\mu_\beta,\quad d\mathbb P_m=p_m\,d\mu_\beta/Z_m .
 \end{aligned}
$$
The pure probability $\mathbb P_{\rm g}$ and integral
$Z_{\rm g}$ use $p_1=1$. Keep fixed $B>b_0>0$ and
$e^{-B\beta}\le m\le e^{-b_0\beta}$. Constants in bounds
may depend on these two numbers. They are uniform for
$j$ large and **all** $i\ge j$.

Take $s=1/h_*$, with $h_*$ the largest dyadic integer
at most $\beta^{19/25}$, and $\epsilon=10^{-8}$.
For a nonnegative singular value $x$ use
[comparison (2)](overlap_thermal_flow_comparison_dec24.md),
$$
 b_s(x)=\frac{s^2}{x^2+s^2},\quad
 f_s(x)=\frac14\left[\log(x^2+s^2)-b_s(x)-\frac{b_s(x)^2}2\right],
 \qquad F_s=\operatorname{Tr} f_s(|D|).
$$
With $D_{\rm KL}$ the divergence from the second probability,
$$
 \boxed{\begin{aligned}
 \frac1V\log\frac{\int e^{F_s}d\mu_\beta}{Z_m}
          &\le C\ell^C\beta^{-3-3\epsilon},\\
 \frac1V D_{\rm KL}(\mathbb P_m\Vert\mathbb P_{\rm g})
          &\le\frac1V\log\mathbb E_{\rm g}
                          (Z_{\rm g}p_m/Z_m)^2
           \le C\ell^C\beta^{-9/5}.
 \end{aligned}}                                                     \tag{1}
$$

First take $i=j$. By [vacuum (4)](overlap_folded_vacuum_dec24.md)
the $F_s$ tilt gives its event $\mathcal G$ probability at least
$\exp(-CV\ell^C\beta^{-3-3\epsilon})$. The field-independent
subtraction $F_s(1)$ cancels in this probability. The lower
integral comparison in [comparison §1](overlap_thermal_flow_comparison_dec24.md)
gives
$$
 \int_{\mathcal G} e^{F_s}\,d\mu_\beta
             \le e^{CV\ell s^4} Z_0\le e^{CV\ell s^4} Z_m .
$$
Use $s^4\le16\beta^{-76/25}$. The second estimate follows
from [density pressure (1)](overlap_thermal_density_pressure_dec24.md)
at moment two by $p_m\le C_m(\beta^{-1})$ with its singular
floor. Jensen gives the divergence inequality.

For the transfer use [box pressure (2)–(3)](overlap_thermal_boxes_pressure_dec23.md)
with tile side $n=16\cdot3^j$ and $k=\lceil\beta^2\rceil$.
Both $N/n$ and $1/(an)$ are even. Apply the proof separately
to $Z_{\rm g},Z_m,\int p_m^2 d\mu_\beta$ and
$\int e^{F_s}d\mu_\beta$. Remove $e^{6\beta V}$ in each.
In the first three use the quoted log clip, powers $0,1,2$,
zero filter coefficient and $|\log m|\le B\beta$.
In the last compress the truncated $A$ and use the even
function $f_s(\min(|x|,2))$. Its variation and supremum
are bounded by $C\ell$ and its Lipschitz constant by $C/s$
by comparison (2). This test has the same reflection
invariance since the compressed Hermitian sign changes
by conjugation and a sign. The truncation, deletion and
face-bin joining costs per site are bounded in order by
$$
 C(m^{-1}+s^{-1})e^{-ck},\qquad C\beta k/n,\qquad C(1+\beta)/n .
$$
Thus each log integral per site on the two tori differs
by at most $C_B\beta^3/n$, using its common open integral.
The extensive constants cancel in both ratios of (1).
This proves (1) without a lower bound on $\beta/\log N$.

For $0\le m<e^{-B\beta}$ replace $m$ in the first line of
(1) by $e^{-B\beta}$. By [massless boxes (2)](overlap_massless_boxes_dec23.md)
at $t=n^{1/3}$, passing from $m$ to $\max(m,e^{-t})$
costs $C[N^{-1}+(1+\log n)n^{-1/3}]$ in pressure. To
compare $e^{-t}$ with $e^{-B\beta}$ more directly, use
[massless boxes (3)](overlap_massless_boxes_dec23.md) at
the common floor $e^{-t}$, on $N$ and $2n$, with $q=1$
and $\theta=0$. Together with (2) there this transfers
the pressure at **each** mass, including zero, to $2n$ at
cost $C(1+\log n)n^{-1/3}$. For $q=2$ the same open
comparison applies at $e^{-B\beta}$, and the numerator
at $m$ is no larger. On $2n$ the proof of the first line
uses only $Z_m\ge Z_0$. The added cost in the second line
from using $Z_0$ instead of $Z_{e^{-B\beta}}$ is bounded
by twice the [vacuum ratio (1)](overlap_folded_vacuum_dec24.md)
there with $b_0$ as above. Thus (1) holds down to zero.

## 2. Compression at an independent positive height

For $0\le m\le e^{-b_0\beta}$ and
$e^{-B\beta}\le t\le 2e^{-b_0\beta}$ define
$$
 B_t=\frac{t^2}{A^2+t^2},\qquad
 \Phi(y)=-\log\left(1-\frac{s^6}{(y+s^2)^3}\right),\quad y>0 .
$$
Include all twelve slots at each site of a deterministic
set $I$, also denoting the projection by $I$. The
compression is on its range. We obtain
$$
 \boxed{\begin{aligned}
 V^{-1}\mathbb E_m\operatorname{Tr} B_t
                    &\le C\beta^{-4-2\epsilon},\\
 \mathbb E_m\operatorname{Tr}\Phi(I(A^2+t^2)I)
                    &\le C\,|\mathrm{sites}(I)|\,\beta^{-3-2\epsilon}.
 \end{aligned}}                                                     \tag{2}
$$
Put $z=2e^{-b_0\beta}$. With $y=x^2+z^2$ and
$u=s^2/(y+s^2)$, the scalar comparison is
$$
 \begin{aligned}
 \Phi(y)
 &=\sum_{\substack{k\ge1\\\mathrm{log\ series}}}\frac{u^{3k}}k
 \le3\sum_{\substack{k\ge3\\\mathrm{log\ series}}}\frac{u^k}k
 =12\left(f_s(\sqrt y)-\frac14\log y\right)\\
 &\le12\left(f_s(x)-\frac14\log(m^2+(1-m^2)x^2)\right)+9z^2/s^2 .
 \end{aligned}
$$
Use comparison (2) for the last inequality. The singular
logarithms are finite on $p_m>0$. Jensen gives
$$
 \mathbb E_m(F_s-\log p_m)
 \le\log\left(Z_m^{-1}\int_{\{p_m>0\}}e^{F_s}d\mu_\beta\right)
 \le C V\ell^C\beta^{-3-3\epsilon}.
$$
For $x\le e^{-b_0\beta/2}$ one has
$\Phi(x^2+z^2)\ge\log(s^2/[3(x^2+z^2)])\ge b_0\beta/2$
eventually. Above that threshold $b_t(x)\le4e^{-b_0\beta}$.
This proves the first line. Below the threshold
$\Phi(x^2+t^2)\le\log(1+s^2/t^2)\le C_B\beta$.
Above it, $x^2+t^2\ge(x^2+z^2)/2$ and
$\Phi(y/2)\le C\Phi(y)$ for all $y>0$. Indeed after division
by $s^2$ in the argument, the quotient tends to one at
zero and eight at infinity and is continuous in between.
This bounds the full trace at $t$. For the compression
apply scalar Jensen in each extended eigenvector as in
[compression (1)](overlap_thermal_probe_log_dec24.md).
The function $\Phi$ is convex by its positive power
series in $(y+s^2)^{-1}$. Signed translation invariance
of the diagonal trace gives the second line. Logarithmic
powers are absorbed by $\beta^\epsilon$.

The estimate concerns the positive spectral test, including
the entire kernel. At $m=0$ it gives no bound for an
undivided saturated polynomial on the set $p_0=0$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
