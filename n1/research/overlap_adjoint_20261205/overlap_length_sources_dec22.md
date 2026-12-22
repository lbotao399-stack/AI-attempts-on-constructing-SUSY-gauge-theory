# The unrestricted thermal source comparison at inverse coupling order with logarithms

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **dfedeae326fea9ebc0d8294d55fd7dffab122008**.

Use [the prescribed half (1)](overlap_length_boundary_dec22.md)
at **7cf59ac7e24bea29517e329dbf085176440cfe5b** and
[mass increment (1)](overlap_length_increment_dec22.md)
at **e89afb5c6ebfb9432b2d71ce90383c3a39896674**.
Keep the original smooth gauge weight $d\mu_\beta$,
periodic gauge and spatial spin, antiperiodic time, the
November adjoint half overlap $D$, $D_m=m+(1-m)D$,
$p_m=|\det D_m|^{1/2}$ with the positive Majorana orientation,
$Z_m=\int p_m d\mu_\beta$ and $d\mathbb P_m=p_m d\mu_\beta/Z_m$.
Take $N=32\cdot3^i$, $A=N^3$, $V=N^4$, $\beta/\log N$ in a
compact positive interval and $0\le m\le1$. For large $N$ put
$$
 \begin{aligned}
 \ell&=1+\log\beta,\quad u_0^2=\log\beta/\beta,\quad
 d=\lceil\beta^{3/4}\rceil,\quad \tau=(\ell^{33}\beta^{-3/2})^{1/4},\\
 H&=A\ell^2/\beta,\qquad T=1+\log(A/H),\qquad a=H T .
 \end{aligned}
$$
Here $H$ is a size bound, $T$ the logarithmic factor. In particular
$1\le A\tau^3\le H$, $1\le T\le\ell$ eventually.

## 1. Tests on the same half

Use [the original nonnegative split (2)–(3)](overlap_frequency_mixture_dec20.md)
at any pair of opposite time cuts. The two halves $X,Y$ are
in like orientation with identity crossings. Given the full links
draw the shared variables $\xi$ by this split. For a probability
$\rho$ write $D_\rho=D(\rho\mid\mathbb P_m)$ for relative entropy.
We define measurable levels $L_X\ge1$ of one half and $\xi$
with the following bounds. For arbitrary $\rho$ of finite entropy,
$$
 \frac1N\sum_{y\ {\rm cut\ positions}}\mathbb E_{\rho,\xi}
                 (L_X+L_Y)\le C(1+D_\rho/A).                       \tag{1}
$$
For **any** two halves of levels at most $L$ at common $\xi$,
with $\Lambda(v)=(1+|v|)^{1/8}$ on the half-integer frequencies
and $P_J$ retaining $|v|\le J=\lceil C_0 T\rceil$,
$$
 \begin{aligned}
  \|\Lambda W_{X,m}\|_1&\le L A,&
  \|(1-P_J)W_{X,m}\|_1&\le C L H,\\
  \|W_{X,m}-W_{Y,m}\|_{\rm HS}^2&\le C L H,&
  \sum_{i\ {\rm symbol\ entries}}(1+h_i)^{14}
                         |(P_X-P_Y)_i|^2&\le C L A/\beta .
 \end{aligned}                                                       \tag{2}
$$
The symbol is [crossing (2)](overlap_crossing_weight_dec20.md).
Entry $i$ includes an integer Fourier coefficient, the two
spatial sites, and the finite fiber indices. Its $h_i$ is
absolute frequency plus spatial graph distance of the sites.
We use the weighted estimate in place of losing fourteen
powers of $T$ on the low coefficients.

Here are the tests. Use finite slice costs and positive split
support, giving infinite level on the exceptional set.
Take the least $L\ge1$ satisfying the following bounds:

* Use the first two bullets of
  [translated tests §3](overlap_sewing_tests_dec20.md) with this
  $d$ and sufficiently small fixed depth exponent. These include
  the weighted trace, the $\beta$-weighted squared distances to
  the common Gaussian variables on both outside layers and the
  exponentially weighted temporal face deficits from both ends,
  each bounded by $L A$.
* Require $\|W_{X,m}-W^{(d)}_{X,m}\|_1\le L A\tau^3$.
  Here $W^{(d)}_{X,m}$ is the direct sum of the two outer
  compressions on the two $d$-slice ends.
* On each of these ends require the count through $u_0$ and
  the rank plus trace cost in
  [transmitted volume (7)](overlap_transmitted_volume_dec22.md)
  at most $L A\tau^3$. Require the compact minimum of
  [fourth powers §3](overlap_volume_frames_dec22.md), with
  coefficient $H/(A u_0^2)$ on its squared bond errors,
  at most $L H$.

For (1) first take $\rho$ invariant under translation and
time reflection with $D_\rho\le A$. The first two bullets
have the needed expectations by translated tests (2)–(4)
and the prescribed half (1). For the third,
$d u_0^4\le C\tau^3$ controls the count and the rank at
$u_0$. The projected trace estimate in transmitted volume
§4 uses the end band estimate at all lengths. On each doubling
band above $u_0$ up to one it costs at most
$C A\min(v^3,\tau^4/v)$ for lower endpoint $v$ since
$u_0\le\tau$. Its sum is at most $C A\tau^3$ including
the $C A\tau^4$ remainder. In fourth powers (1)–(6) the
free estimate uses $\tau\ge1/N$ and $d\le N$, so the
squared regular error in expectation is bounded by
$$
        C A(1+\log(1/\tau))(u_0^2+u_0^4/\tau^2)\le C H .
$$
The bond errors before multiplication have expected squared
sum at most $C A u_0^2$ from the fourth moment. These are
all the terms of the new minimum. This proves the assertion
for invariant inputs. For general $D_\rho\le A$ average over
translations and time reflection before applying the bound.
Both levels sum to the same translated test after swapping
orientations, with gauge changes acting orthogonally also on
the Gaussian variables. Entropy is convex. For $D_\rho>A$
first mix with $\mathbb P_m$ using weight $A/D_\rho$ on $\rho$
as in [volume sewing (2)](overlap_volume_sewing_dec22.md).
This proves (1) at every finite entropy.

For the trace tail in (2), retain the two short responses,
discard the tested count in each inverse and use the Fourier
row bound of [frequency trim §3](overlap_frequency_trim_dec20.md).
The retained trace tail costs $C A e^{-cJ}/u_0\le C H$ with
$C_0$ sufficiently large, since $T=1+\log\beta-2\log\ell$.
The full projected responses are contractions so the discarded
rank costs at most $C L A\tau^3$ by interlacing. The second
bullet restores the whole half. For the squared difference use
the proof of fourth powers (7) with the new minima. The two
sums of squared outer bond errors are at most $L A u_0^2$.
The two link arrays are within squared sum $C L A/\beta$
by the common Gaussian test and the bounded adjoint conversion.
Thus [end frames (5)–(6)](overlap_sewing_frames_dec20.md)
bounds the free comparison by $C L A u_0^2(1+\log(1/\tau))$.
For the two rank plus trace estimates delete slots of the
trace errors above one and square the remainder. The true
response difference has norm at most two. Interlacing and
the second bullet give the bound $C L H$ on the full halves.

## 2. A weighted comparison for the crossing symbol

In each half set temporal links to identity starting at each
outer layer, stopping at the center with one unmatched array.
The boundary frames remain fixed. Let $a_j$ be the sum of
squared link differences between the two halves at depth $j$
from the nearer outer layer, including the central unmatched
array at its depth. Use fundamental chord distance. For any
sufficiently small fixed $c>0$, choosing the exponent in the
first test smaller still,
$$
                  \sum_{j\ {\rm depths}}e^{-cj} a_j\le C L A/\beta .
                                                                    \tag{3}
$$
Indeed for $j<d$ the squared spatial differences are at most
three times the sum of the outer squared difference and the
two squared changes from the outer layer. Each change costs
at most $2j$ times the sum of the corresponding temporal
face deficits through depth $j-1$, by telescoping in this
gauge. Sum first over $j$ with the exponential weight and use
the first bullet. All layers of depth at least $d$ together
cost $C A e^{-cd}$ by the uniform link bound. Mirror bonds
in the two doubles coincide.

For the difference of the two symbols apply the inverse identity
in crossing (2), then the same contour shift as in crossing (3).
On the narrow complex strip the inverse of
$H_{XX}\cos(\theta/2)-\mathrm i\sin(\theta/2)$, with $H_{XX}$
the doubled Wilson matrix, has entries bounded by $C e^{-c' r}$
at full doubled graph distance $r$. Indeed the stencil
conjugation there works for distance in all four coordinates,
including the reflected crossings. The same holds on $YY$.
For a differing hop $e$ write $\delta_e$ for its fundamental
chord difference, and $r(x,e)$ for the distance of boundary
site $x$ to the nearer endpoint, likewise for $y$. Including
finite spin and copy factors and the adjoint conversion, this
gives at frequency $l$
$$
       |(P_X-P_Y)_l(x,y)|
          \le C e^{-c'|l|}
             \sum_{e\ {\rm hops}}
                  e^{-c'[r(x,e)+r(y,e)]}\delta_e .
$$
The two spin projections at the boundaries are site-local.
The spatial distance between $x,y$ is at most
$1+r(x,e)+r(y,e)$. Squaring by weighted Cauchy–Schwarz
costs a bounded exponential sum over $e$ at fixed $x,y$.
Absorb the polynomial of degree fourteen in half the remaining
exponents. The sum over both boundary sites for each fixed hop
then costs $C e^{-c j}$ by lattice counting, with $j$ its
nearer boundary depth and $c$ sufficiently small. Sum over
frequencies and use (3). This proves the last part of (2).
It also gives $\sup_\theta\|P_X(\theta)-P_Y(\theta)\|_{\rm HS}^2
\le C L A/\beta$ by Cauchy–Schwarz on frequencies.

## 3. The one-power integral

Let $Z,R$ be the averages of the two background and two
response unitaries of [trace cancellation §§2–3](overlap_sewing_trace_dec20.md).
At one common split fiber put
$$
 K_{XY}=\frac{p_m}{\sqrt{p_{XX,m}p_{YY,m}}}
       =|\det(R Z^{-1})|^{1/2}.
$$
At level $L$ the positive singular log sum of $R Z^{-1}$
is at most $C L H$. For two independent samples from **any**
one probability supported on that level in this fiber,
$$
                 \mathbb E K_{XY}\ge e^{-C L a}.                  \tag{4}
$$
Here are the two changes to the proof of
[singular logarithms §1](overlap_sewing_law_dec20.md).

First, in trace cancellation (4)–(5) the squared
Hilbert–Schmidt cost of the symbol difference through frequency
$2J$ is at most $C L J A/\beta\le C L H$ by (2).
The omitted $C A J e^{-cJ}$ fits in $C H$. Thus the same
Gram difference, inverse, diagonal subtraction and mixed
linear trace argument goes through, including the positive
singular log sum in both Gram orders. Second, with the weights
$\eta_i=c_0(1+h_i)^{-6}$ and $\mu_i=2(1+h_i)$ of trace
cancellation §4, (2) directly gives
$$
             \sum_{i\ {\rm symbol\ entries}}
            (\mu_i/\eta_i)^2 |(P_X-P_Y)_i|^2\le C L H .
$$
On $h_i>C_1 T$ the pointwise weighted difference is below
$1/4$ by crossing (3) for $C_1$ sufficiently large. Relative
to one fixed sample there are at most $C L H$ remaining
entries above $1/4$ among at most $C A T^4$ positions. Record
their locations and values in cells of weighted diameter
$1/2$ with $C T^{14}$ choices per entry. The binomial bound
costs $C L H T$ in the log, using all subsets if the allowed
number exceeds half the positions. Within a class all
weighted differences are at most $1/2$. These are exactly the
analytic coordinate estimates there. Use
$p=32+12\lceil\log_2(A/H)\rceil$ for the $(1+|v|)^{1/8}$
weight as in singular logarithms §1, with budgets $L A,L H$.
The diagonal sample estimate and sum of squared class masses
give (4). No division on a mixed zero was made.

With $\nu_\xi$ the internal half measure including the split
factor and $\sqrt{p_{XX,m}}$, put
$Z_\xi=\iint K_{XY}\,d\nu_\xi(X)d\nu_\xi(Y)$. By (4) on
each integer sublevel, $\nu_\xi(L_X\le j)\le e^{C j a}\sqrt{Z_\xi}$.
Geometric summation gives
$(\int e^{-\alpha L_X}d\nu_\xi)^2\le Z_\xi$ for
$\alpha=C_2 a$ sufficiently large. At each cut $y$ use
$B_y$ for the sum of absolute singular logarithms of
$R Z^{-1}$ and $\overline B$ for their time mean. On $p_m>0$,
$B_y/2$ is the positive log sum minus $\log K_{XY}$.
Cancel on that set only and bound by the whole damped
product. By (1) and entropy as in singular logarithms §3,
$$
 \mathbb E_\rho\overline B\le C a+(2+C a/A)D_\rho,\qquad
       \log\mathbb E_m e^{\lambda\overline B}
                         \le C_\lambda a\quad(0\le\lambda<1/2).      \tag{5}
$$
For the second inequality tilt by the truncated random
variable times $\lambda$, then use $a/A\to0$ and monotone
convergence. The same (1) with exponential tilting bounds
the log moment at each fixed multiple of $a$ of the
time-averaged conditional mean of $L_X+L_Y$ by $C a$.

## 4. Source estimates in the original vacuum units

For arbitrary complex maps $Y_1,Y_2$ of $r$ columns into
the fine space, of norms at most fixed $B\ge1$, put
$D'=D+Y_1Y_2^\dagger$, $p'=|\det D'|^{1/2}$. Keep
$\overline B'$ of [source determinant (3)–(4)](overlap_sewing_sources_dec20.md),
the mean over time cuts of the absolute singular log sum of
the full augmented matrix there. Put the bracket below equal
to zero when $p'=0$. With $t\ge1$ and $0\le\lambda<1/2$,
$$
 \boxed{\begin{aligned}
 0\le\log\frac{Z_{e^{-t}}}{Z_0}&\le C[a+V(1+\log t)/t],\\
 \log\frac1{Z_0}\int\sup_{Y_1,Y_2}
       [p'e^{\lambda\overline B'}]\,d\mu_\beta
           &\le C_{\lambda,B}[a+rN(1+\log N)]\qquad(0\le r\le N^2).
 \end{aligned}}                                                      \tag{6}
$$
The first upper bound is $C a$ alone for $t\ge C_3 N(1+\log N)$.

For that range use $m=e^{-t}$, (1) and the slice test
$S_X\le C_4 N(1+\log N)$ of source determinant §1 on both halves.
At fixed sufficiently large levels at least half the physical
mass survives. Choose $C_3$ after $C_4$. On those halves
$0\le\log(p_{XX,m}/p_{XX,0})\le1$ and
$\|\Lambda(W_{X,m}-W_{X,0})\|_1\le1$ by (2) there.
Thus the estimates (2) here hold also at zero with enlarged
constants, since the symbol is unchanged. To bound the two
partitions use the same restricted measure $\nu_\xi$ at $m$
above and below. Its squared mass integrated in $\xi$ times
$e^{C H}$ bounds $\tfrac12 e^{-6\beta V} Z_m$ from above,
and times $e^{-1-C a}$ bounds $e^{-6\beta V} Z_0$ from
below by (4). For smaller $t$ apply
[frequency mass (1)](overlap_frequency_mass_dec20.md) as
$A\le C V(1+\log t)/t$ there.

For the second line apply [volume sources §2](overlap_volume_sources_dec22.md)
with $m=e^{-C_3 N(1+\log N)}$, (1), (4) and (5).
Explicitly on the slice test the positive log sum of the
upper block of the source determinant at a cut is bounded by
$C H(L_X+L_Y)$ by the opposite Gram order above. The other
blocks together cost $C_B r N(1+\log N)$ by rank interlacing
and the slice inverse estimate. The augmented determinant
identity (3) there cancels the negative sum exactly at
power $1/2$. After geometric averaging over cuts the damped
product has integral at most $Z_m$ by Hölder and the bound
before (5). Interpolate with
$p'\le(1+B^2)^{r/2}m^{-r/2}p_m$ at powers
$2\lambda,1-2\lambda$, using the last moment after (5).
Off the slice test the coarse estimate of volume sources §2
is at most $e^{-V}Z_0$ by enlarging $C_4$, since $r/A\le1/N$.
All inequalities precede the supremum. This includes $p_0=0$
with $p'>0$.

At fixed terminal rank $r=12\cdot32^4$, $b=N/32$,
$c_b=(1-b^{-1})/2$ and the complete transported coisometry
$Q_b$, take $Y_1=Y_2=(bc_b)^{-1/2}Q_b^T$.
The [original top density](terminal_normalization_equivalence.md)
is $T_b=c_b^{r/2}p'$, and
$$
 \boxed{\displaystyle
  -\tfrac r2\log2\le
  \log\frac{\int T_b d\mu_\beta}{Z_0}
   \le \log\frac{\int T_b e^{\lambda\overline B'}d\mu_\beta}{Z_0}
   \le C_{\lambda,r}\frac{A(1+\log\beta)^3}{\beta}.}                 \tag{7}
$$
The lower bound is [terminal spectral probability](terminal_spectral_probability.md).
Here $r N(1+\log N)=o(a)$ and $T\le\ell$. The same upper
log cost up to a rank constant bounds the absolute integrated
coefficients with any unit bounded gauge spectator, including
all original contacts. For the mixed unit-row words at even
$r$ use [mixed words (5)](overlap_sewing_words_dec20.md)
and lift the $r$ lowest slots to one in (6).
The new upper cost divided by the
[earlier one](overlap_volume_sources_dec22.md) is at most
$C\beta^{-1/7}\ell^{8/7}\to0$.

For the empirical spectral test (4) of volume sources §3 the
same exception bound $e^{-c_\epsilon w}Z_0$ now holds for
$$
 \begin{aligned}
 &0\le q<4/3,\quad p=0,\qquad\text{or}\qquad q=4/3,\quad p>4,\\
 &\Phi(x)=x^{4/3}(1+\log(1+x))^q
                     (1+\log(1+\log(1+x)))^{-p},\\
 &w=A(1+\log N)^{-3q/4}(1+\log(1+\log N))^{3p/4},
                    \qquad rN(1+\log N)=o(w).
 \end{aligned}
$$
Indeed the required small ratio is at most
$C(1+\log N)^{3q/4-1}(1+\log(1+\log N))^{3-3p/4}$.
The derivative ratio $x\Phi'(x)/\Phi(x)\to4/3$ and
$\limsup\Phi(c w)/V\le C_{p,q}c^{4/3}$ for $0<c\le1$
are unchanged. The dyadic flooring and truncated bounded
variation estimates there need only (6), the stronger first
line at the last dyadic scale, and the same free anchor.
The interpolation at $\lambda<1/2$ uses the second line.
In particular $q=6/5,p=0$ is now included.

The cost in (7) still diverges. The argument does not give
the cutoff-independent upper bound or the fixed positive
probability of a terminal gap required for C14. The common
induction of C18 remains open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
