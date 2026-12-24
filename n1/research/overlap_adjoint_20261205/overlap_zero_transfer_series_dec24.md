# An absolute removal of all high ordinary pairs at zero mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C18, D01.2 and D02.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [sorted products (1)–(5)](overlap_zero_transfer_weights_dec24.md)
through **589ce6585d93f3b8f292519706a4cdb78e22da24**.
Use all periods there. Here the action and denominator have
exactly zero bare mass.

## 1. Undivided lists

Apply [the actual kernel chain (1)–(3)](overlap_joint_kernel_dec24.md),
blob **50907fe5a28c16106122195226200267b9c534e8**,
through any depth $J\le i$. Use all its equation and
ordinary tags on the two stated unit balls, including the
additional deterministic fine spectators in that note.
Take their left odd sources $\xi,\eta$ in equation-first
order. Retain the actual equation subtraction with
$D_m=D$, namely $\exp(-\xi^T F D C^{-1}F^T\xi/2)$
for equation rows $F_p=a^{-1/2}v_p^T$. The ordinary
fine rows are $a^{1/2}v_p^T$, with $v_p$ in
[descent (1)](overlap_zero_transfer_cells_dec24.md).
Keep every noise birth $u_{p,l}$ of the chain. With
$Z$ the undivided polynomial at fixed links, write
$$
 \begin{aligned}
 M_{pq}&=v_p^T C^{-1}v_q,\quad
 N_{pq}=\sum_{\substack{1\le l\le J\\\mathrm{noise\ births}}}
                   u_{p,l}^T C^{-1}u_{q,l},\\
 Z_{\rm c}&=\exp(\xi^T M\eta+\eta^T N\eta/2),\qquad
 Z=Z_{\rm c}\,Z_{\rm ord}.
 \end{aligned}                                                       \tag{1}
$$
Here $M$ has equation and ordinary indices, $N$ two
ordinary indices. This equality follows at positive mass
by the chain identity, then by continuity of the undivided
Berezin integral. In particular $N$ retains its unequal
level multiplier $a(\min(h,h')-1)/2$ between widths
$h,h'$. Passing a degree $n$ to field order costs
$(-1)^{n(n-1)/2}$.

For $Z_{\rm ord}$ use [skew minors (1)–(2)](overlap_clover_bands_dec23.md),
blob **da49f1f817f34fd9c00be9e79abc1711144bc21a**,
at zero. In a unitary congruence $CD=Q(\bigoplus_l x_l J_2)Q^T$
let $J_2$ have upper entry one and lower entry minus one,
and let $V'$ contain the selected ordinary rows $v_p^T$ in
source order. The atom for selected pairs $I$ of size $n'$
in the coefficient of those $2n'$ tags is
$$
 (-a)^{n'}\det Q\!
 \left(\prod_{\substack{l\notin I\\\mathrm{skew\ pairs}}}x_l\right)
                          \det(V'\overline Q_I).
                                                                    \tag{2}
$$
Record the unordered list of $x_l$ on $I$ and group equal
lists before measuring total variation. This is independent
of the basis in each singular subspace by the exterior
power there. All zero pairs must occur in any nonzero
atom. The empty list has density $p_0$. No inverse on
the kernel occurs. Mixed and noise pairs in (1) carry
no fine labels.

Take tag radii of total sum at most $R_0$ in each of the
two kinds. For a polynomial $Y$ of these list measures,
$\|Y\|_{r,\mathrm{var}}$ sums the coefficient variations
times the products of the selected radii. In vacuum units
write
$$
       \mathcal N(Y)= Z_0^{-1}\int\|Y\|_{r,\mathrm{var}}d\mu_\beta .
$$
Pushforward to bounded gauge tests at any retained levels
and any grouping of spectral labels can only decrease
the variation. For $a/\sqrt\ell\le w\le a$, let $Z_{q,h}$
retain in $Z$ exactly $q$ fine list entries through $w$
and $h$ above $w$. Thus $Z_{0,0}=p_0 Z_{\rm c}$.

## 2. Original vacuum units

Uniformly in all tag sets, depths and $i\ge j$,
$$
 \boxed{\begin{aligned}
 \mathcal N(Z_{0,0})&\le C_{R_0},\\
 \mathcal N\left(\sum_{\substack{h\ge1\\\mathrm{high\ counts}}}
                         Z_{0,h}\right)
                  &\le C_{R_0}\beta^{-\epsilon/32}.
 \end{aligned}}                                                     \tag{3}
$$
For general low counts $1\le q\le6V$, with $D_k(w)$ of
sorted products (1),
$$
 \boxed{\displaystyle
 \mathcal N\left(\sum_{\substack{h\ge0\\\mathrm{high\ counts}}}
                         Z_{q,h}\right)
 \le C_{R_0}\beta^{-\epsilon/32}
         \frac{C_{R_0}^{\,q}}{q!}
 \frac{\sqrt{D_{\lfloor q/2\rfloor}(w)D_{\lceil q/2\rceil}(w)}}{Z_0}.} \tag{4}
$$
For example the two-ordinary error on dropping pairs above
$w=a/\sqrt\ell$ is absolute in (3). In the presence of
one unresolved low pair the remaining price is at most a
constant times $\beta^{-\epsilon/32}\sqrt{D_1(w)/Z_0}$.
Two unresolved low pairs use $D_1(w)/Z_0$. They include
the four-slot saturation that can survive on a vacuum null.
In (3) all numbers of equation, noise and high pairs are
summed, including all resolutions in one tag. There is no
assumption on a physical upper or lower cell size beyond
the two original row bounds.

To prove this, consider a coefficient on $2l$ tags with
$q+h>0$. For each ordinary tag split the rows of the
direct sum proof in [positive series §3](overlap_joint_series_dec24.md),
blob **a0905175548316b285741d9b75c450abaca3c71d**,
into the mixed and noise copies, the low copy and the
high copy. On a fine pair of singular value $x$ use
the entries of $v_p^T\overline Q$ times $\lambda(x)$
from sorted products (4). Use the mixed unitary skew block
and the noise unitary skew blocks there with no weight.
First split each tag into one of these three uses by
multilinearity, grouping mixed and noise as one.
Keep assignments with $2q$ low and $2h$ high rows.
There are at most $3^{2l}$ assignments.

For each assignment sum the absolute paired determinants.
For fixed selected fine pairs the mixed and noise pairs
use just their own rows, and the scalar complementary
product in (2) is common to them. Inequality (4) of
sorted products bounds that scalar with all factors of
$a$ by
$$
 G_q=\sqrt{d_{\lfloor q/2\rfloor}(w)d_{\lceil q/2\rceil}(w)}
$$
times the product of the selected fine column multipliers,
already inserted in the rows. In particular $G_0=p_0$.
Normalize each row by its assigned norm, omitting zero
assignments. The sum of the squared column lengths is
$2l$. Hadamard and the arithmetic mean of each pair of
squared lengths bound the absolute determinant sum by
$l^l/l!\le e^l$. Thus the variation costs at most
$G_q e^l$ times the product of the assigned row norms.
One mixed or noise row costs at most $C(1+\|v_p\|)$
by chain (3), one low row at most $\|v_p\|$, one high
row at most $\sqrt{a/w}\|v_p\|$. These bounds keep
the full fine-space rank out of the determinant sum.

Integrate the products in $W_j$ of sorted products §1,
at $j=\lfloor q/2\rfloor,\lceil q/2\rceil$ separately.
For odd $q$ use Cauchy–Schwarz on the product times $G_q$,
putting a copy of the whole nonnegative product under
both integrals. When $q\le2N^2$, take one assigned fine
row in $L^2$ by sorted products (5), the rest in
$L^{2(2l-1)}$ by the counting moments. The selected low
row if present costs $C\ell\beta^{-\epsilon/16}$ by
$\mathbf1_{[0,w]}(|D|)\le2B_t$ at $t=e^{-b_0\beta}$.
If only high rows occur its cost is at most
$C\sqrt{a/w}\,\ell\beta^{-\epsilon/16}$. For larger
$q$ use the counting moments on every row. After restoring
the two integrals of the weights, dividing by the vacuum
and summing assignments and tag subsets, the degree price
is bounded by
$$
  \frac{\sqrt{D_{\lfloor q/2\rfloor}D_{\lceil q/2\rceil}}}{Z_0}
  \frac{C_{R_0}^{\,l} l^l}{(2l)!}(a/w)^h
  \begin{cases}
        \ell\beta^{-\epsilon/16}&q\le2N^2,\\
        1&q>2N^2 .
  \end{cases}                                                       \tag{5}
$$
The subset sum uses $(2R_0)^{2l}/(2l)!$. For $q=h=0$
the same estimate without a gain holds in $\mathbb P_0$
including the constant term. For $l=q+h+j'$ with $j'$
the number of other pairs,
$(2l)!\ge l^l l!$ and $l!\ge q!h!j'!$. Summing over $h,j'$
costs at most $\exp(C_{R_0}(1+\sqrt\ell))$. This times
$\ell\beta^{-\epsilon/16}$ is at most
$C'_{R_0}\beta^{-\epsilon/32}$. When $q>2N^2$ use
$2^{-q}\exp(C_{R_0}(1+\sqrt\ell))\le\beta^{-\epsilon/32}$
by doubling the base of the $q$ power. This proves (3)–(4).
All estimates hold before cancellation in the gauge integral.

## 3. What is localized in energy

Write $Z_{\rm low}=\sum_{q\ge0\ {\rm low\ counts}}Z_{q,0}$.
In the marked algebra products combine unordered lists.
The exact identity is
$$
 Z=\exp(\eta^T B\eta/2) Z_{\rm low},\qquad
 B_{pq}(dx)=\sum_{\substack{x'>w\\\mathrm{singular\ values}}}
  a v_p^T\Pi_{x'}D^+ C^{-1}v_q\ \delta_{x'}(dx).
                                                                    \tag{6}
$$
Here $D^+$ is the inverse on the nonzero spectral space
and zero on the kernel, and $\delta_{x'}$ is unit point
mass. This follows by expanding the high skew pairs
separately in (2). It also follows by approaching zero
mass with the projections fixed and taking the undivided
limit. The high exponential does not change the least
possible degree on any kernel stratum. At $w=a/\sqrt\ell$
its entire contribution with no accompanying low pair
has the absolute bound (3) while $w/a\to0$.

Equations (3)–(5) do not establish a uniform bound on
$D_k(w)/Z_0$ for $k>0$. In particular the price of a
single deep quartet remains. The argument estimates
the prescribed rows using invariant **scalar** measures.
It does not translate the test alone in a law weighted
by those same rows on a particular grid.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
