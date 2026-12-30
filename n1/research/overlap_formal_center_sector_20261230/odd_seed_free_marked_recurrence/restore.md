# Restoring the physical weights

All identities use the same original A trajectory. Use
(7)–(12), the terminal hypotheses of [README](README.md)
and one fixed physical side $d$. Norm estimates below are
on coefficients **after** integration in the site alphabet
of [physical](physical.md), with all indicated counters.
An absolute bound for a factor of the expansion may be
taken before integration. Signed identities are used only
where explicitly stated.

## 1. The scalar factor and the remaining pairing

Write the compensated integral of (11) prior to taking its
coefficients as
$$
                 e^{S} P,\qquad
       D_{\rm mass}=e^{-u_0^A} z_1,\qquad z_1=[m]Z_{B,m}.           \tag{13}
$$
Here $S$ is the sum of all newly extracted scalar exponents,
$S(0)=0$, and $P$ is the integrated active terminal pairing
including the unmarked compensation. Each occurrence retains
its labels, also in $S$. There is no division by an unmarked
pairing. A scalar is neutral. The plus test on the actual odd
ket requires net charge two modulo four by A/words (5) and
the rank projection used in [connected](connected.md).
Equivalently, in the assembled signed result this follows
by multiplying the physical identity by $e^{-S}$, which
is neutral. Thus one can filter the entire active product
by this charge before using its absolute estimate. In
particular $P(0)=0$, $[\theta]P$ at zero other marks is
$D_{\rm mass}$, and terms with no probe must have at least
two centered ordinary letters in the active product.

At the last weights (12) the active terms of positive degree
have total cost bounded by
$$
         B_*=e^{C V_*}\big(\exp(C V_* D_{r_*})-1\big),
 \qquad V_*=n_{s_*}^4.                                             \tag{14}
$$
This uses the absolute **factor** estimates of Odd/charts,
including the scalar telescope to $u_0^A$, with the regular
exponential and the gas of disjoint assigned sets. Ignore
exclusions in the absolute bound. Each all-unmarked product
is omitted, so the marked exponential starts with one
occurrence. Slot norms absorb the final projected evaluation
and pairing with the unit bra. Sum over anchors and integrate
the remaining probability variables. At fixed $d$, $B_*=O_d(E)$.
A bound only on the unmarked signed integral would not suffice.

Since $D_{\rm mass}$ itself needs one original trace pair,
$D_{\rm mass}\le u_* B_*$ at real data, where a star on a
cost denotes $r=r_*$. By (8), at **every** such real target
satisfying the step hypotheses,
$$
          D_{\rm mass}\le C_{d,\epsilon} L^J
                  \exp(C_\epsilon (1+J)^{1/2+\epsilon}).            \tag{15}
$$
Use the separate Odd/normalization (18) lower hypothesis
$D_{\rm mass}\ge L^{J-o(J)}$ only for the normalized rates
below. It concerns almost every common target under its own
hypotheses. Together these inequalities close the exponential
order gap in Odd/marked (22). Positivity alone from F/anchors
does not imply the lower hypothesis.

## 2. Estimates before and after a single signed identification

Write $S=S_0+\theta S_1$, $P=P_0+\theta P_1$ after summing
probe labels, and let $S_G$ denote the part of $S_0$ with
just one mixed contact and nothing else. Here $P_0$ denotes
a polynomial, separate from the kernel projection below.
At the last step (8) and (12) give
$$
       b_*=a^{2-o(1)},\qquad c_*=a^{3-o(1)},\qquad
       h_{\rm end}=a^{4-o(1)},\qquad u_*=a^{-1-o(1)} .                     \tag{16}
$$
In (16) and subsequent restoration formulas $h_{\rm end}$ as a
**cost** means $h_{r_*}$ from (12), distinct from the fixed
slot allowance. All three nonprobe costs increase with $r$
and are at most one eventually. The charge filters, with
the nonprobe cases in [Contacts.lean](Contacts.lean), give
$$
 \begin{aligned}
 \|S_0-S_G\|
 &\le \sum_r N^4 L^{-4r}U_r(b_r^2+c_r^2+h_r)
      \le C d^4 E(Q^2a+Q^2a^4+Qa),\\
 \|S_1\|
 &\le \sum_r N^4 L^{-4r} U_r u_r b_r^2
      \le C d^4 E Q^3 a .                                         \tag{17}
 \end{aligned}
$$
Indeed without the probe an extracted term contains at
least two ordinary letters, two mixed contacts or a fine
contact unless it is exactly one mixed contact. With the
probe it needs at least two centered ordinary letters to
be neutral. Use $N=d/a$ and (9). A neutral scalar of
degree two is allowed. The old fourth-degree minimum
from the single-chirality comparison would be false.

Let $A_2$
be the part of $P_0$ with exactly two centered ordinary
letters and nothing else. Then
$$
 \begin{aligned}
 \|P_0\| &\le B_* b_*^2,\\
 \|P_0-A_2\| &\le B_*(b_*^4+b_*^2(c_*+h_{\rm end})),\\
 \|P_1-D_{\rm mass}\|&\le B_* u_*(b_*^2+c_*+h_{\rm end}).
 \end{aligned}                                                     \tag{18}
$$
The first two lines use active charge two and even ordinary
count, the third uses even ordinary count in addition to
the probe. The subtraction there removes the whole pure
probe coefficient. These are bounds after de-inflation of
the entire active product, even when several charged entries
participate in the same term.

The naive bound for $S_G$ alone is $C d^4 EQ$. Instead
isolate exactly one probe and exactly one mixed contact
in (13). Since $S$ is neutral and $P$ needs charge two,
(10)–(11) imply the **signed** equality
$$
       D_{\rm mass}\,\overline G
            = S_G D_{\rm mass} + (P_1)_G ,
 \qquad \overline G=z_1^{-1}\int c_1 G\,d\mu_B .                    \tag{19}
$$
This use of the static trace is legitimate also for a
contact correlated with the kernel. It follows at each
microscopic link from the exact coefficient with no other
letter, then by integration. It never asserts a product
law for the active and unmarked terms. By (14)
$$
          \|S_G-\overline G\|\le B_* u_*c_*/D_{\rm mass}
                                 \le a^{3-o(1)} .                 \tag{20}
$$
Only the last inequality uses the quantitative lower hypothesis.
The norm is taken **after** combining the scalar coefficients
with the same external indices. At real data $\|\overline G\|$
is bounded at each fixed sufficiently large side. To see
this directly in the site norm, apply F/sources (15) to a
single nonzero bump with partner spin chosen for
$f^T C_{\rm spin}^{-1}g$ equal to its squared amplitude,
using the same plane and column type. This bounds the
expectation of the sum of $a^4 |h_{I,p}|^2$ times that
bump squared. The weighted site sum of the bump alone
has positive limit. Signed translations of the original
measure with corrected faces give a uniform expected
second moment per site. Cauchy–Schwarz bounds every
cross product. Summing over the fixed types and sites
costs $C_{R_0}d^4$. This is the only use here of the
original local moment bound beyond the exact source laws.
For (20) alone no moment bound is needed.

## 3. Full readings at fixed physical radii

Write $\mathcal I_l=z_1^{-1}[m^l]\int \mathcal Z_m d\mu_B$ for
$l=0,1$. In (13), $A_2$ itself is the full compensated
two-ordinary coefficient. No scalar can produce a contribution
there without the vanished empty pairing. In physical source
order its normalized skew block is
$$
    a z_1^{-1}\int c_1 V\,\Pi_{\ker D}\,C^{-1}V^T\,d\mu_B            \tag{21}
$$
by F/sources (18), with the usual factor $1/2$ in the
quadratic form. The sign is positive for sources and negative
for the corresponding ordered field pair.

At every fixed $R_0$ under the stated lower and moment inputs,
$$
 \begin{aligned}
 \|A_2/D_{\rm mass}\|+\|\mathcal I_0\|&\le a^{5-o(1)},\\
 \|\mathcal I_0-e^{\overline G}A_2/D_{\rm mass}\|
         &\le a^{6-o(1)},\\
 \|\mathcal I_1-e^{\overline G}\|&\le a^{1-o(1)} .                  \tag{22}
 \end{aligned}
$$
Indeed (17) and (20) give
$\|S_0-\overline G\|\le a^{1-o(1)}$. The finite coefficient
norm is submultiplicative, hence
$\|e^{S_0}-e^{\overline G}\|\le C_{d,R_0}a^{1-o(1)}$.
Apply (18) to $\mathcal I_0=e^{S_0}P_0/D_{\rm mass}$.
The first part of $\mathcal I_1$ is
$e^{S_0}(P_1+S_1P_0)/D_{\rm mass}$. By (17)–(18) it differs
from $e^{S_0}$ by $\le a^{3-o(1)}$. The Euler term in
(11) costs $\le a^{5-o(1)}$ by the first line at doubled
physical radius with the counters still present, since
$l\le2^l$. This proves (22). The notation $a^{k-o(1)}$
in upper bounds allows a constant depending on the fixed side,
radii, fit and an arbitrarily small loss in the power.
A contact subtraction imposed identically in (10) simply
omits that factor on both sides, so removing $G$ removes
$\overline G$ from (22).

The leading power for the whole *site* norm in the first
line cannot be improved. For each site choose a polar
column and a chiral spin basis vector, and take as partner
its image under $C$. These are two different ordinary
coordinate labels up to sign. Summing the positive
diagonal tests of (21) over sites, planes and all four
spin directions yields $2a^5$. Indeed the polar columns
give the real color identity almost everywhere, and the
kernel trace is two under the $c_1$ law. The row-rank
loss set is Haar-null at large side. The determinant of
$YY^T$ is real analytic on the connected product group
and is nonzero somewhere. In a chart with signs removed,
change the link in direction $j$ at $x+\hat1$ for
$j=2,3,4$ independently near identity along three Lie
axes. In each $1j$ clover one forward leaf gives a nonzero
first derivative along its axis, without changing the
other two chosen clovers. This gives rank three for small
nonzero changes. The zero set is thus null, also under
the absolutely continuous cofactor weight. Each unordered
spin pair is counted twice in the sum of diagonal tests,
so the norm at unit site radii is at least $a^5$.
This lower bound uses site tests, without a claim of
saturation on a fixed smooth profile.

## 4. A check on the integrated contact fluctuations

Take two distinct commuting square-zero variables with
coefficients $G_1,G_2$ scalar physical mixed sums, with
bounded weights in their $a^4$ sums. They can read identical
sites, and $G_2$ may be the complex conjugate of $G_1$.
Use the independent site copies of §2 of [physical](physical.md),
then identify them with these two variables. With only
such contacts present, the no-probe active pairing vanishes
and no scalar contains the probe. Let $S_{12}$ denote
the coefficient of both in $S_0$ and let $p_i,p_{12}$
be the respective coefficients of $P_1/D_{\rm mass}$.
Since the microscopic probe is exactly $c_1$ times this
gauge polynomial, expansion of (13) gives
$$
 \begin{aligned}
 \mathbb E_{c_1}(G_1G_2)-\mathbb E_{c_1}G_1\,\mathbb E_{c_1}G_2
     &=S_{12}+p_{12}-p_1 p_2,\\
 |S_{12}|&\le C d^4 E Q^2 a^4,\qquad
 |p_{12}|\le B_* u_*c_*^2/D_{\rm mass},\\
 |p_i|&\le B_*u_* c_*/D_{\rm mass}.
 \end{aligned}                                                     \tag{23}
$$
Here $\mathbb E_{c_1}$ uses $c_1d\mu_B/z_1$. Equation (9)
with $j=4$ gives the scalar bound. Thus the variance is
$\le a^{4-o(1)}$ under the same step and lower hypotheses.
No assumption of independent gauge samples or cancellation
of absolute cluster costs appears in (23). This estimates
fluctuation about the actual mean. The error replacing
that mean by a continuum contact from F/sources (15)
is separate and need not have a power rate in $a$.
