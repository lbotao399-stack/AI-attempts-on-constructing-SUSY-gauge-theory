# Integrated spectral pressure and the tilted count

Use the exact U01 link integral in
[the ordered-word comparison](../mass_gap_u04_actual_ward_gram_20261230/README.md).
In §§1–2 the side $n$ is positive and even, $0\le m\le1$,
$p\ge1$ an integer, $t>0$, and no RG bound is needed. Write
$A_m$ for the ordered $C D_m$ and $g_\beta$ for the original
gauge density on product Haar measure $dU$. With **all** its
singular values $\sigma_i$ and their complex multiplicities set

$$
 \rho_t(m)=\prod_i(\sigma_i^{2p}+t^{2p})^{1/(4p)},\qquad
 h_t(m)=\sum_i\frac{t^{2p}}{\sigma_i^{2p}+t^{2p}},\qquad
 Z_t(m)=\int g_\beta\rho_t(m)\,dU,\qquad
 M_t(m)=\int g_\beta\rho_t(m)h_t(m)\,dU .
$$

We suppress $p$ and often $m$. The subscript on $\rho_t$
distinguishes the determinant weight from the physical mass
parameter $\rho$. On the admitted support
$\rho_0=|\operatorname{Pf} A_m|=\operatorname{Pf} A_m$.
[Quota](Quota.lean) identifies $Z_0$ with the original complex
denominator under the real embedding.

## 1. A necessary cost per pair

Put $d_i=c_i^2$ for the eigenvalues of $D^\dagger D$. By
the circle identity, unitarity of charge and the ordering
permutation, the squared heights of $A_m$ are exactly

$$
                    \lambda_i=m^2+(1-m^2)d_i .
$$

[Native](Native.lean), [Order](Order.lean) and
[Pressure](Pressure.lean) prove this product formula in the
native frame. [Response](Response.lean) and [Count](Count.lean)
give the corresponding trace by the shifted inverse. There
is no eigenvector-matching hypothesis.

Suppose a measurable event $V$ has $\pi_m(V)\ge c$ for the
ordinary vacuum in [Growth §1](growth.md). On its admitted
part suppose a native projection on heights $c_i\le b$
has complex rank at least $2k$. Let $R\ge1$ and
$R^2(m^2+b^2)\le t^2$. Then

$$
                         Z_t\ge R^k c Z_0 .                         \tag{1}
$$

Indeed each of at least $2k$ factors after taking the
$4p$-th power gains at least $R^{2p}$ over its unlifted
value, since $\lambda_i\le m^2+b^2$. All other factors
are nondecreasing. The inequality includes zeros without
division. Integrate the lower bound on $V$ and use
positivity on its complement. See [Aperture](Aperture.lean).
One may alternatively count skew pairs once with exponent
$1/(2p)$ in the weight.

The [profile](../mass_gap_u04_actual_ward_gram_20261230/profile.md)
at endpoint $t$, power $r>0$ and constant $D_*$ requires
$M_{t y^r}\le D_* y Z_{t y^r}$ for all $0<y\le1$.
[Profile](Profile.lean) and the sharp integrated comparison
give the necessary condition $R^k c\le\exp(rD_*/2)$.
In particular a fixed budget per bounded number of cells
cannot accommodate arbitrarily many such pairs at $R=2$.

## 2. A lower bound in the tilted measure itself

Take $0\le s\le t$ with $m^{2p}+s^{2p}>0$. Put

$$
 L_*=\log\left(1+\frac{t^{2p}}{m^{2p}+s^{2p}}\right),
 \qquad D_*'=\frac{1+L_*}{4p}.
$$

[Entropy](Entropy.lean) and [Reference](Reference.lean)
give the pointwise inequality
$\log\rho_t-\log\rho_s\le D_*'h_t$. In fact if
$A=\lambda_i^p+s^{2p}$, $B=\lambda_i^p+t^{2p}$ and
$w=\log(B/A)$, then $0\le w\le L_*$ and

$$
 w\le (1+w)(1-e^{-w})
    \le (1+L_*)\frac{t^{2p}}{B}.
$$

The first inequality is $1+w\le e^w$. Thus for any $H$,
$1+D_*'(H-h_t)\le e^{D_*'(H-h_t)}
\le e^{D_*'H}\rho_s/\rho_t$. Integrate after multiplying
by $g_\beta\rho_t$. [Tangent](Tangent.lean), [Tilt](Tilt.lean)
and [Test](Test.lean) prove

$$
       e^{D_*' H} Z_s \le Z_t
          \quad\Longrightarrow\quad M_t/Z_t\ge H .                 \tag{2}
$$

This derives a constraint on the determinant-tilted law
from a lower bound on its integral. No monotonicity of
a low-rank event under tilting is needed.

At $m=0$ the putative choice $s=0$ in (2) is inadmissible.
For $s>0$ put $\widehat m=s/\sqrt{1+s^2}$. Then
$d_i^p+s^{2p}\le(d_i+s^2)^p
=(1+s^2)^p\lambda_i(\widehat m)^p$. Consequently

$$
            Z_s(0)\le e^{12 n^4 s^2/4}Z_0(\widehat m).              \tag{3}
$$

See [Small](Small.lean) and [Tiny](Tiny.lean). The test mass
is used only to bound the small lifted integral.

## 3. Consequences on the selected law

Now use the analytic inputs and common selection of
[Growth](growth.md), at each fixed physical period.
Write $q=a/x$. If $t\ge q x^\lambda$ eventually for
some fixed $\lambda>0$, then for each $0\le\tau<4\lambda$,

$$
 \inf_{\substack{p\in\mathbb N,\ p\ge1\\0\le z\le\rho}}
           \log\frac{Z_t(az)}{Z_0(az)}\ \ge\ x^\tau                \tag{4}
$$

eventually. Indeed choose
$\tau<\sigma<4\zeta<4\gamma<4\lambda$.
The event of at least $2k$ modes below $b=q x^\gamma$,
$k=\lfloor x^\sigma/2\rfloor$, has probability at least
$1/2$ uniformly in the mass. Here $az\le a\rho=o(b)$.
Use $R=2$ in (1). Then $(k-1)\log 2\ge x^\tau$ eventually.
This is independent of the filter order, even for an order
chosen after the cutoff. [Sequence](Sequence.lean) implements
the divergence and exclusions given these events.

In particular, $t=a$ has $\lambda=1$. A
[PowerProfile](../mass_gap_u04_actual_ward_gram_20261230/WardGramProfile.lean)
with fixed $r$ and bounded budget at this endpoint fails.
So does the sufficient order-four
[SlotSource](../mass_gap_u04_actual_ward_gram_20261230/WardGramSlotSource.lean)
with fixed constant and bounded physical cells. Indeed
$(na)^4=d^4$ meets its geometric condition with a fixed
volume allowance. The same argument applies at a smaller
endpoint if $(nt)^4$ is bounded and the indicated
positive power margin remains.

For $t=B a\beta_N^{-1/p_0}$, fixed $B>0$ and $p_0>1$,
use $\beta_N\le C_J x$ and any
$\lambda<1-1/p_0$ sufficiently close from below. Thus
even this smaller comparison fails, including $p_0=2,3,4$.
This answers the [native low count test](../post100_actual_physical_source43_20261230/NP/U04-actual-soft-pressure-necessary-charged-index-and-native-low-count-source-dec30.md)
under the stated hierarchy assumptions. It uses no positive
lower bound on a particular [charge-four coefficient](../post100_actual_physical_source43_20261230/D01/U04-actual-soft-clip-conditional-charge-four-lower-obstruction-and-hybrid-receiver-dec30.md).
The argument leaves open the endpoint with no power
margin over $q$, and does not test a hybrid weight retaining
the true low-mode charge factors.

For the tilted count take $q x^\lambda\le t\le a x^C$
with $C$ fixed. At $m=a\rho$ take $s=0$ in (2).
Then $D_*'=O(1+\log^+(t/m))=x^{o(1)}$ uniformly in $p$,
since $|\log\rho|=O_J(N^{\theta/2})$ and the comparison
powers can tend to zero. Hence
$M_t(a\rho)/Z_t(a\rho)\ge x^\alpha$ eventually for any
$\alpha<4\lambda$.

For $m=0$ take $s=a^3$ in (3). Here $n^4s^2=d^4a^2$
and $\widehat m/a\le a^2\le\rho$. The original pure mass
numerical scalar in
[Analytic §§2–3](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md)
has **no degree one**. Its absolute sum at physical mass
$z=\widehat m/a$ is at most $C_d P_N z^2 a^{-2}$, by
rescaling the bound at radius $2\rho$ on orders at least
two and summing the geometric series of $a_i^{-2}$.
This tends to zero. The remaining normalized vacuum is
within $P_N\rho$ of one. Thus $Z_s(0)/Z_0(0)\le1+o(1)$.
The positive reference avoids taking the logarithm of
a zero pointwise vacuum. Since $\log(1/a)=O(x)$, here
$D_*'=O(x)$ uniformly in $p$. Equations (2) and (4) give
$M_t(0)/Z_t(0)\ge x^\alpha$ eventually for every
$\alpha<4\lambda-1$. At $t=a$ the two resulting exponents
are arbitrarily close to four and three respectively.
The loss of one power in the massless estimate comes
from this choice of reference, with no claim of sharpness.

## 4. Keeping only a few determinant coefficients

A related proposal is the
[restricted weight in #1837](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/49942a5e9f960c2560bf97f7267d6b66828bf15b/n1/research/mass_gap_u04_chiral_defect_20261230/comparison.md).
To avoid confusion with $q=a/x$ use $k$ for its truncation
degree. Retain all $|S|\le k$ in
$$
 R_{p,k}(t)^{4p}=\sum_{|S|\le k}
 t^{2p|S|}\prod_{i\notin S}\sigma_i^{2p},
 \qquad Z_{p,k}(t)=\int g_\beta R_{p,k}(t)\,dU.
$$
There is no exponential conclusion at a fixed degree from
merely counting slots. There is a power obstruction.

For any $0<\gamma$, $0<\sigma<4\gamma$, let $v=q x^\gamma$
and $L_*=\lfloor x^\sigma\rfloor$. Under the same inputs as §3
all the following statements are uniform on $0\le m\le a\rho$.
For $1\le j\le\min(k,L_*)$, [Growth (1)](growth.md) gives
$$
 \frac{Z_{p,k}(t)}{Z_0}
 \ \ge\ (1-o(1))\binom{L_*}{j}^{1/(4p)}
            \left(\frac{t}{\sqrt{2}\,v}\right)^{j/2}.              \tag{5}
$$
Indeed, with original probability $1-o(1)$ there are at
least $L_*$ heights $\sigma_i\le\sqrt{2}\,v$ since $m\le v$.
At every such configuration of nonzero vacuum, keep just
the choices of $j$ among these heights. Multiply the resulting
inequality by the original weight before integrating. At zero
vacuum the resulting pointwise lower bound is zero and is
valid by positivity. This proof needs no choice of a measurable
eigenframe.

For $t\ge q x^\lambda$ with fixed $\lambda>0$ and fixed
$k\ge1$, (5) gives a lower bound of $x^\alpha$ eventually for
every $\alpha<k\lambda/2$, simultaneously for all integer
$p\ge1$. Take $j=k$ and $\gamma$ sufficiently small.
More generally suppose $1\le j_N\le k_N$ and
$j_N\le x^s$ for $0\le s<4\lambda$. Then
$$
 \log(Z_{p,k_N}(t)/Z_0)\ \ge\ c j_N\log x
 \qquad\left(0<c<\tfrac12(\lambda-s/4)\right)
$$
eventually. Choose $s/4<\gamma<\lambda-2c$ and
$s<\sigma<4\gamma$. In particular a uniform bound on the
positive-degree ratio cannot hold along even a subsequence
with a fixed positive power margin above $q$.

This argument also gives
$\mathbb E_m[N_h^2\mathbf 1_{N_h\ge4}]\ge x^\alpha$
eventually for every $\alpha<8\lambda$ at $h\ge q x^\lambda$,
by choosing $\sigma$ sufficiently close to $4\lambda$ from
below and $\gamma<\lambda$ with $4\gamma>\sigma$.
Here $N_h$ counts the massive heights up to $h$.

The [specific index application](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/49942a5e9f960c2560bf97f7267d6b66828bf15b/n1/research/mass_gap_u04_chiral_defect_20261230/physical.md)
takes $t=a/\beta_N$ with $\beta_N$ comparable to $x$.
That radius has no such power margin. Neither (5) nor the
count bound above decides that application. In particular,
abundance of small **paired** heights gives no lower bound
on the absolute index.
