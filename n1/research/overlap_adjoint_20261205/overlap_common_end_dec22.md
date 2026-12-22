# Low spatial momenta in a difference of two overlap boundary responses

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **d3e828cac66f06aca6209143c9f125992290a936**.

## 1. The two regularizations

Use the [physical law (1)–(2)](overlap_length_sources_dec22.md)
and [prescribed half (1)](overlap_length_boundary_dec22.md) on the
input main. Put $A=N^3$, $V=N^4$, $N=32\cdot3^i$, keep
$\beta/\log N$ in a compact positive interval, and write
$\mathbb P_m$ for the unrestricted one-Majorana probability at
$0\le m\le1$. Keep thermal time, periodic space and gauge links,
the [smooth gauge product](gauge_weight.md), and
$D_m=m+(1-m)D$ for the November half overlap $D$. Take
$$
 \begin{aligned}
 \ell&=1+\log\beta,\quad u_0^2=\log\beta/\beta,\quad
 d=\lceil\beta^{3/4}\rceil,\quad \tau=(\ell^{33}\beta^{-3/2})^{1/4},\\
 \alpha&=1/1000,\qquad \eta=\beta^{-\alpha},\qquad
 H_0=A\beta^{-1-\alpha/3}.
 \end{aligned}
$$
In a time half $X$ cut at opposite links use the same end frames
as in [the split (2)–(3)](overlap_frequency_mixture_dec20.md).
For each of its two $d$-slice ends $I$ put
$$
 f_s(x)=\frac{x}{x^2+s^2}+\frac{s^2 x}{(x^2+s^2)^2},\qquad
 B_s(I)=\mathcal T^\dagger f_s(\mathcal B)\mathcal T
$$
with the Hermitian dilation $\mathcal B$ of $b_{I,m}$ and doubled
end row $\mathcal T$ in [fourth powers §§1–2](overlap_volume_frames_dec22.md).
Write $W_X^{[s]}$ for the direct sum, over these two intervals, of
the **outer** compressions of their lower left blocks. Thus
$f_s(x)$ in place of $1/x$ is the only regularization on the
short ends. The true response $W_X$ uses the whole half.

We give a test on each half of bounded expectation under
$\mathbb P_m$ with the following implication. For any two halves
in like orientation passing the test at a fixed level, with
sum of squared differences of their outer spatial links
at most $C A u_0^2$ in fundamental chord,
$$
 \boxed{\displaystyle
 \|(W_X-W_Y)-(W_X^{[\eta]}-W_Y^{[\eta]})\|_{\rm HS}^2
                                                        \le C H_0 .} \tag{1}
$$
Constants can depend on the level. The single regularization
at scale $\eta$ would by itself cost $A\eta^3$ in the trace
estimate for an individual half. Equation (1) concerns the
difference on the original, common boundary space.

## 2. Free column with a frequency cutoff

For $s=\tau,\eta$ use $z_s=s\zeta$ in the two disks
$|\zeta\mp\mathrm i|\le1/4$, matching $\zeta$ at the two scales.
Let $L_s=(\mathcal B_{\rm f}-z_s)^{-1}\mathcal T_{\rm f}$,
where the subscript denotes the free operator at the same mass.
We use the notation on one copy for the moment. At centered
spatial momentum $p$, write $g_s=s+|p|+1/d$. Then
$$
 \begin{aligned}
  \|L_s(p)\|&\le C g_s^{-1/2},&
  \|L_s(p)\|_{\rm HS}^2&\le C\ell/g_s,\\
  \|L_s\|_4^4&\le C A\ell,&
  \|L_\tau-L_\eta\|_4^4&\le C A\ell\eta .                           \tag{2}
 \end{aligned}
$$
The subscript $4$ on a norm denotes the fourth Schatten norm.
The first bound uses the free gap, $|x-z_s|\ge c(|x|+s)$ on
real $x$, and $\|\mathcal T_{\rm f}^\dagger v\|^2\le
\|v\|\|\mathcal B_{\rm f}v\|$ as in
[end frames §2](overlap_sewing_frames_dec20.md).
For the second bound truncate the input spectral variable at
absolute half-integer frequency $J=\lceil C_1\ell\rceil$.
There are only $C J$ slots at this momentum. The remaining
row of $\mathcal T_{\rm f}$ has squared Hilbert–Schmidt norm
at most $C e^{-cJ}$ by [Fourier trim §3](overlap_frequency_trim_dec20.md)
applied on this fiber. Indeed the Wilson stencil, the gap and
the width of the complex strip for the resolvent are uniform
also at continuous spatial momentum, and the projection per
frequency has bounded fiber dimension. Multiplying this squared
tail by $C s^{-2}$ costs at most one. This proves the first line.
By the inverse difference identity, both norms of
$L_\tau(p)-L_\eta(p)$ are bounded by the respective $\tau$ bounds
times $C\eta/g_\eta$. Use $\|B\|_4^4\le\|B\|^2\|B\|_{\rm HS}^2$.
The momentum sum of $g_\tau^{-2}$ costs $C A$, and with the
factor $(\eta/g_\eta)^4$ it costs $C A\eta$. Indeed the ball
through $\tau\ge1/N$ costs $C A\tau$, and a doubling shell at
radius $v\ge\tau$ costs $C A v\min(1,(\eta/v)^4)$ with this
factor. This proves (2).

On one outer end let $K$ be the free convolution kernel of
$B_\tau(I)-B_\eta(I)$ after that compression. For centered
displacements $x$ on the spatial torus,
$$
                 \sum_{x\ {\rm displacements}}|x|_1^2
                         \|K(x)\|_{\rm HS}^2\le C\ell\eta .         \tag{3}
$$
To prove this, differentiate the difference of the two free
sandwiches $\mathcal T_{\rm f}^\dagger L_s$ at continuous momentum.
Derivatives of the rows are bounded in Hilbert–Schmidt norm and
those of $\mathcal B_{\rm f}$ in operator norm by
[end frames §3](overlap_sewing_frames_dec20.md). A differentiated
inverse gives $-L_s(\bar\zeta)^\dagger(\partial_i\mathcal B_{\rm f})
L_s(\zeta)$. Take the difference in one of the two columns at
a time. By (2) the resulting Hilbert–Schmidt bound, also covering
either differentiated row, is $C\sqrt\ell\,g_\tau^{-1}\eta/g_\eta$.
For each sandwich use half its two values at the disk centers,
and the two $\zeta$ derivatives with coefficients
$1/(4\mathrm i),-1/(4\mathrm i)$. This is exactly $f_s$ by partial
fractions. Cauchy's formula preserves the bound for the difference.
Over a grid step each $g_s$ remains within a fixed factor of its
initial value. The normalized grid sum of
$g_\tau^{-2}(\eta/g_\eta)^2$ is at most $C\eta$ by the same shells.
Parseval on forward momentum differences multiplied by $N$
proves (3), using
$N|e^{2\pi\mathrm i x_i/N}-1|\ge4|x_i|$ on centered coordinates.

## 3. Two errors in the interacting resolvent

Take the color coisometries $F,F_{\rm end}$ in
[fourth powers (2)–(6)](overlap_volume_frames_dec22.md), including
the uniform independent translation in the expectation. Use the same
rows for both scales. Repeat the free maps diagonally on their copy
space. For $R_s=(\mathcal B-z_s)^{-1}$ put
$$
  X_s=F L_s F_{\rm end}^\dagger,\qquad
  G_s=\mathcal T-(\mathcal B-z_s)X_s .
$$
Here $X_s$ is a column, distinct from the half $X$.
By (2) and fourth powers (2)–(5),
$$
 \begin{aligned}
 \|L_s F_{\rm end}^\dagger\|_4^4&\le C A\ell,&
 \|(L_\tau-L_\eta)F_{\rm end}^\dagger\|_4^4
                                                   &\le C A\ell\eta,\\
 \mathbb E\|G_s\|_4^4&\le C A\ell u_0^4,&
 \mathbb E\|G_\tau-G_\eta\|_4^4&\le C A\ell\eta u_0^4 .
 \end{aligned}                                                       \tag{4}
$$
For the first line square the Hilbert–Schmidt norm after
multiplying the column adjoint by the column. The boundary blocks
of this product at $x,y$ have the extra color factor
$F(x)F(y)^\dagger$ of norm at most one on three colors. For the
second line use
$$
 G_s=[\mathcal T F_{\rm end}-F\mathcal T_{\rm f}
             -(\mathcal B F-F\mathcal B_{\rm f})L_s]F_{\rm end}^\dagger.
$$
The row error drops out of its difference and the fourth moment
bound on the other factor uses just the single-copy fourth norm.
In particular the number of copies is absent from (4).

In the exact identity of fourth powers (6) the two terms linear
in the errors are
$$
 (\mathcal T^\dagger F-F_{\rm end}\mathcal T_{\rm f}^\dagger)
          L_s F_{\rm end}^\dagger + X_s(\bar\zeta)^\dagger G_s(\zeta).
$$
Subtract the two scales. For the squared Hilbert–Schmidt norm
of each resulting term use the product of the fourth norms
squared, then Cauchy–Schwarz in expectation. By (4) and fourth
powers (4) the total cost is at most $C A\ell\sqrt\eta\,u_0^2$.
For the last term $G_s(\bar\zeta)^\dagger R_s G_s(\zeta)$ at
either scale use $\|R_s\|\le2/\tau$ to pay $C A\ell u_0^4/\tau^2$.
Integrate the matched circles as in §2. We obtain
$$
 \begin{aligned}
 \mathbb E\|B_\tau(I)-B_\eta(I)
     -F_{\rm end}(B_{\tau,\rm f}(I)-B_{\eta,\rm f}(I))
                                       F_{\rm end}^\dagger\|_{\rm HS}^2
 \le C A\ell(\sqrt\eta\,u_0^2+u_0^4/\tau^2)\le C H_0 .              \tag{5}
 \end{aligned}
$$

## 4. A measurable half test

On each short end take the minimum over the same finite-copy
coisometries of the squared error in (5) divided by $H_0$ plus
the sum of squared errors of the spatial bonds on its outer
slice divided by $A u_0^2$. This is a measurable compact minimum
and has bounded expectation by (5) and
[reflected bands (1)](overlap_sewing_bands_dec20.md).
On two samples passing these tests, compare the two free
compressions using one shortest coordinate path and its translates
as in end frames (6). At displacement $x$ the summed squared
difference of the two color factors is at most
$C A u_0^2 |x|_1^2$ by telescoping both paths, including the
difference of the two actual outer transports. Thus (3) bounds
the cost of the free difference by $C A u_0^2\ell\eta\le C H_0$.

Include in the half test
$\|W_X-W_X^{[\tau]}\|_1/H_0$. To bound its expectation first
pay $C A\tau^3$ for the removal of the middle by
[prescribed half (1)](overlap_length_boundary_dec22.md), since
the two responses are contractions. On each remaining interval
the part through $u_0$ has expected rank at most $C A d u_0^4$
by reflected bands (2). The higher bands cost $C A\tau^3$ in
expected trace norm by the proof of
[transmitted volume (7)](overlap_transmitted_volume_dec22.md),
using $d u_0^4\le C\tau^3$ and the same end bound at every
length. The regular compressed term has norm at most $C\ell$.
Indeed in a band $v<|x|\le2v$ the norm squared of the projected
row is at most $2v$ by the end inequality in §2, and
$|f_\tau(x)|\le C\min(v/\tau^2,1/v)$. Sum the bands, also at
zero where $f_\tau$ vanishes. Thus interlacing gives expected
trace cost at most $C A\ell\tau^3$. To ensure the squared bound
in (1), include also $\|W_X-W_X^{[\tau]}\|_{\rm HS}^2/H_0$,
of expectation at most $C A\ell^2\tau^3/H_0\le C$ by this norm
estimate. This proves (1).

In addition, with $P_J$ the absolute frequency cutoff of §2,
enlarge $C_1$ as needed. Then
$$
             \|\Delta_X-P_J\Delta_XP_J\|_1\le C H_0 ,              \tag{6}
$$
where $\Delta_X=-2\mathrm i E_+ W_X Q_{\rm H}|_{E_+\mathcal H}$
in [trace cancellation §1](overlap_sewing_trace_dec20.md).
Indeed for $W_X^{[\tau]}$ use the exponential row tail of §2
on both sides and $\|f_\tau\|_\infty\le C/\tau$. Its trace tail
costs $C A e^{-cJ}/\tau$. Add the tested trace error. The
projections commute with $E_+,Q_{\rm H}$. No trace estimate
of the same order for $W_X-W_X^{[\eta]}$ has been used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
