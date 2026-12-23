# Spectral tests on a second grid in the original terminal integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Input main **8da307efb04e2bec1840a3ca52bde8f529cf0b40**.
[Target and assessment pins](overlap_independent_target_dec23.md).
All local source identifiers below are Git blobs at this input.

## 1. The two probabilities and the test

The [November half overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64)
at **87963f7dd352d0ef4ef29b075298251b2d95ad86** has unitary
$2D-1$ by the two polarity identities on the Wilson gap.
Thus $\operatorname{Re}D=(D+D^\dagger)/2=D^\dagger D=DD^\dagger$.
Use [the gauge weight §1](gauge_weight.md) at
**b48862a87ad76d1e70707bb647f582671a73238f** and
[one full Majorana §§1–2](measure_and_chiral.md) at
**1fd51842e3580d4434ec28a75565c891257b1d13** with the positive
Berezin exponent and charge matrix $C$. Use $N=32b$, $b=3^i$,
$i\ge1$, $V=N^4$, $\beta/\log N$ in a compact positive interval,
periodic gauge links and spatial spin, antiperiodic time.
Write $d\mu_\beta$ for the full gauge product against probability
Haar, $p_0=\operatorname{Pf}(CD)=|\det D|^{1/2}$ and
$Z_0=\int p_0\,d\mu_\beta$.

Keep the original terminal coisometry $Q_0=Q_b$ of rank
$r=12\cdot32^4$, $c_b=(1-b^{-1})/2$ and $t=(bc_b)^{-1}=2/(b-1)$.
For a translated origin $s$ take $Q_s$ with all paths, images
and thermal signs of [the translation identity (2)](overlap_mark_origin_average_dec17.md)
at **c64301601020681a3324f166c8cda6d3168a677c**. At origin $o=0,s$
put
$$
 \begin{aligned}
 P_o&=Q_o^T Q_o,\qquad A_o=D+tP_o,\qquad
 T_{b,o}=c_b^{r/2}|\det A_o|^{1/2},\\
 M_o&=A_o^{-1},\qquad X_o=t Q_o M_o Q_o^T \quad (T_{b,o}>0).
 \end{aligned}
$$
The physical source stays at origin zero. Write $T_b=T_{b,0}$ and
$Z_T=\int T_b\,d\mu_\beta=\int T_{b,s}\,d\mu_\beta$ for every $s$.
In both $\mathbb P_{\rm top}=T_b\,d\mu_\beta/Z_T$ and
$\mathbb P_0=p_0\,d\mu_\beta/Z_0$, adjoin an **independent**
uniform $s$ on $\{0,\ldots,b-1\}^4$. Write $\mathbb E_s$
for this finite mean at fixed field. In particular the field is
never sampled from the top density at the random origin.

For a fine matrix $L$ list the singular values $\sigma_j(L)$
in increasing order. Use the following one scalar test, with
$\|\cdot\|_6$ the Schatten norm of order six and $\|\cdot\|$
the operator norm.
$$
 \begin{aligned}
 W_N(L)&=\left(1+N^{-6}\|L^{-1}\|_6^6\right)
 \prod_{\substack{1\le j\le r\\\mathrm{smallest\ singular\ values}}}
            \left(1+(N\sigma_j(L))^{-6}\right)^{1/12},
                    && L\ \mathrm{invertible},\\
 W_N(L)&=+\infty,    && L\ \mathrm{singular},\\
 \mathcal E_s(y)&=\{W_N(A_s)\le y\},\qquad
 \mathcal E_D(y)=\{W_N(D)\le y\}.
 \end{aligned}                                                       \tag{1}
$$
The first factor controls a full trace. Only $r$ slots pay for a
density comparison. No cost exponential in the number of modes
with singular value of order $1/N$ is required. Section 6 also
gives an inverse-free sufficient test.

For $1\le y\le N^{4/13}$ and any $\xi>0$ the following bounds
hold with $C_\xi$ independent of $y,N,\beta$ in the stated range.
Use $\mathcal E=\mathcal E_s(y)\cup\mathcal E_D(y)$ in the first.
$$
 \boxed{\begin{aligned}
 \frac1{Z_T}\mathbb E_s\!\int_{\mathcal E}
             (\|X_0\|^6+\|X_s\|^6)T_b\,d\mu_\beta
      &\le C_\xi y N^{-4/13+\xi},\\
 \frac1{Z_0}\mathbb E_s\!\int_{\mathcal E_D(y)}
             (\|X_0\|^6+\|X_s\|^6)T_b\,d\mu_\beta
      &\le C_\xi y N^{-4/13+\xi}.
 \end{aligned}}                                                       \tag{2}
$$
In the first integral the domain is the union even on a
vacuum-null sector. Both estimates keep the same numerator
density $T_b$. We will also bound the change in (1) under
deletion of the shift and the integrated error for all ordered
terminal words. No positive lower bound on the probability of
either event in (1) is assumed in (2).

## 2. The circle and the rank cost

Where $A_o$ is invertible,
$\operatorname{Re}M_o=M_o^\dagger(D^\dagger D+tP_o)M_o
=M_o(D^\dagger D+tP_o)M_o^\dagger$. Since
$D M_o Q_o^T=Q_o^T(1-X_o)$,
$$
 \operatorname{Re}X_o=t(1-X_o)^\dagger(1-X_o)+X_o^\dagger X_o,
 \qquad \|X_o\|\le1.
$$
Consequently the response $\mathcal A_t=(1+t)(1-X_0)$ of
[the terminal gap (1),(5)](overlap_terminal_gap_equivalence_dec23.md)
at **44ffca61d3bca6733d095424d88e4a10ded6f4df**
satisfies the same circle as $D$. At either origin the determinant
lemma applied to $A_o-tP_o$ gives, with $q=[c_b(1+t)]^{r/2}$,
$$
 \begin{aligned}
 1-\mathcal A_t^\dagger\mathcal A_t
      &=(1-\mathcal A_t)^\dagger(1-\mathcal A_t),\\
 \frac{q p_0}{T_{b,o}}&=|\det[(1+t)(1-X_o)]|^{1/2}\le1 .
 \end{aligned}                                                       \tag{3}
$$
If $D$ is invertible then $\operatorname{Re}D^{-1}=1$ and
$1+tQ_oD^{-1}Q_o^T$ is invertible. Thus $q p_0\le T_{b,o}$
holds also where $T_{b,o}=0$. In particular $q\ge2^{-r/2}$.

For $L=A_s$ or $D$ invertible, $\operatorname{Re}L^{-1}\ge0$.
Adding $tP_0$ increases the determinant modulus since all
singular values of $1+tQ_0L^{-1}Q_0^T$ are at least one.
For an upper bound use $|\det(1+B)|\le\prod_j(1+\sigma_j(B))$
over all singular slots, by taking traces on exterior powers.
The $j$-th largest singular value of the compression of $L^{-1}$
is bounded by $1/\sigma_j(L)$. As $t\le96/N$ and
$(1+96x)^{1/2}\le C(1+x^6)^{1/12}$ for $x\ge0$, we obtain
$$
 \boxed{\displaystyle
 \frac{T_b}{T_{b,s}}\le C_r\frac{W_N(A_s)}{1+N^{-6}\|M_s\|_6^6},
 \qquad
 \frac{T_b}{c_b^{r/2}p_0}\le C_r\frac{W_N(D)}{1+N^{-6}\|D^{-1}\|_6^6}.} \tag{4}
$$
Each bound is used only with its own denominator positive.
For the first, insert $D+tP_s+tP_0$ above $A_0$ by monotonicity
on adding $tP_s$ and compare it with $A_s$. If $A_0$ is
singular the inequality is automatic. The intermediate matrix
enters just this inequality.

## 3. A volume bound for two separate kinds of short edges

For $N^{-8}\le\mu\le1$ use
$\mathcal R_\mu=(D^\dagger D+\mu^2)^{-1}$ and the lengths
$1/d_e$ of [the measured metric (1)](overlap_measured_metric_dec22.md)
at **bcf7b59f8f281691902f2d72a39bce4c278d31b8**. For a positive
edge $e$, let $B_e$ multiply by $\exp[-c\,\mathrm{dist}(x,e)]$
at site $x$ with the same fixed endpoint decay $c>0$.
For face $f$ use $s_f=\operatorname{Tr}(U_f)/2-\cos(4\arcsin(1/480))$.
Separate
$$
 d_e=d'_e+d''_e,\qquad
 d'_e=1+\beta+\operatorname{Tr}(B_e^2\mathcal R_\mu),\qquad
 d''_e=\sum_{\substack{f\ni e\\\mathrm{incident\ faces}}}s_f^{-3}.
$$
Write $B_{\mu,o}(R)$ for the maximum over centers of the number
of sites in a closed ball of radius $R$ in the actual fine tree
forest at origin $o$. There is no maximum over origins. Assume
$$
 \operatorname{Tr}\mathcal R_\mu^3\le C_r N^6 y,\qquad
 \sum_{\substack{f\\\mathrm{faces}}}s_f^{-1}\le C_0 V\log N .
                                                                    \tag{5}
$$
Uniformly over these fields, for any $0<\epsilon<1/4$,
$$
 \boxed{\displaystyle b^{-4}\mathbb E_s B_{\mu,s}(N^\epsilon)
           \le C_r (1+\log N)^{4/3}
                         N^{-4/13+12\epsilon/7}.}                    \tag{6}
$$

Indeed the endpoint traces have a bounded third moment sum in
units of $\operatorname{Tr}\mathcal R_\mu^3$. For each link, Jensen
in the state $B_e^2/\operatorname{Tr}B_e^2$ gives
$(\operatorname{Tr}B_e^2\mathcal R_\mu)^3\le
(\operatorname{Tr}B_e^2)^2\operatorname{Tr}(B_e^2\mathcal R_\mu^3)$.
The traces of $B_e^2$ are uniformly bounded and summing the
multipliers over positive links gives a bounded operator.
Use bounded face incidence for the second estimate.
$$
 \sum_{\substack{e\\\mathrm{positive\ links}}}(d'_e)^3\le C_r N^6 y,
 \qquad
 \sum_{\substack{e\\\mathrm{positive\ links}}}(d''_e)^{1/3}
                \le C V\log N .
$$

Use the four widths $m_i(s)$ of [the tree geometry (4)–(7)](overlap_collective_origins_dec19.md)
at **9a09a80566dd2b43b24b36157c69b23c9223c6ba**.
In direction $i$, $m_i$ is the largest ternary scale $h\le b$
with a straight string of $h$ links of total length at most
$R=N^\epsilon$, transverse coordinates equal to $s$ modulo $h$,
or one in the absence of such a string. A suffix of a tree path
contains at most two full runs per scale and direction plus
one possible initial part of a run. That part contains a
congruent string at least a third as long. Thus two sites
joined at cost at most $R$ differ by at most $12m_i$ along
each axis in the cell lift. Comparing every site to its
center gives the product bound of (4) there.

In any witnessing string at least half the links have
$d_e\ge h/(2R)$. Thus at least a quarter have $d'_e\ge h/(4R)$
or at least a quarter have $d''_e\ge h/(4R)$. Strings for
different transverse residue triples at this scale are disjoint.
The uniform origin has $h^3$ equally likely triples. For $h>1$,
passing at any higher ternary scale also gives a witness at $h$.
Consequently
$$
 \mathbb P_s\{m_i\ge h\}
 \le\min\left(1,\frac{C_r N^6 y R^3}{h^7}
                  +\frac{C V(\log N)R^{1/3}}{h^{13/3}}\right).
$$
For $p>3$ and $K\ge1$, summing $h^3\min(1,K/h^p)$ over
ternary scales costs $C_p K^{3/p}$ by splitting at $K^{1/p}$.
It follows that
$$
 \begin{aligned}
 \mathbb E_s m_i^3
   &\le C_r[(N^6 y R^3)^{3/7}
                     +(V(\log N)R^{1/3})^{9/13}],\\
 \mathbb E_s B_{\mu,s}(R)
   &\le C\prod_{\substack{i\\\mathrm{four\ axes}}}
                     (\mathbb E_s m_i^3)^{1/3}.
 \end{aligned}
$$
In the last line integrate one origin coordinate at a time.
Only the other three widths use that coordinate, so Hölder
with three equal exponents applies at each step. Since
$(6+4/13)/7=82/91<12/13$, the second bound gives (6).

We choose $C_0$ so the failure of the face condition in (5)
costs at most $e^{-V}Z_0$ in the $T_b$ integral. In fact
$T_b\le c_b^{r/2}(1+t)^{r/2}\le1$ by rank interlacing for the
singular values above one. After division by $e^{6\beta V}$
the [collar formula (1)](overlap_collar_rotations_dec20.md)
at **ba8a4f4d97f1eb172060d15c3628e468d742a527** bounds each
gauge factor by $C\exp(-c/s_f)$. Requiring all links within
$c_0/N$ of identity costs at most $C V\log N$ in the negative
logarithm of the divided vacuum integral. Each link volume
is at least $cN^{-3}$, each divided face weight is bounded
below and $\sigma_{\min}(D)\ge1/(2N)$ for small fixed $c_0$
by [the thermal norm perturbation](massless_relative_pressure.md)
at **777dfc5251be59316e85106afe00d310b7b64253**.
This is the collar comparison of [finite marks §5](overlap_finite_marks_dec22.md)
at **0f9f16d1725d7d5c7f7580fb9303c334fbd84a67** in the
two units needed here.

## 4. Two angular estimates and the proof of (2)

At a deterministic floor $N^{-8}\le\mu\le1$, the estimate
$$
 \|Q_o\mathcal R_\mu^{3/2}\|_{\rm HS}^2
      \le N^\epsilon b^{-4}B_{\mu,o}(N^\epsilon)
                                      \operatorname{Tr}\mathcal R_\mu^3
                                                                    \tag{7}
$$
holds outside an exception of probability at most
$C_{\epsilon,B}N^{-B}$ for any $\epsilon,B>0$ in each of
the following applications at a fixed origin $o$.

* In $T_{b,o}\,d\mu_\beta/Z_T$ on $8\mu\|M_o\|\le1$ this is
  [measured terminal (2)](overlap_measured_terminal_dec22.md)
  at **fe21123b4ea167a220ef317f23ec72a7a1a2b8ca** with $j=3$.
  There (3) also gives
  $\|X_o\|^6\le125t^6\|Q_o\mathcal R_\mu^{3/2}\|_{\rm HS}^2$.
* In $p_0\,d\mu_\beta/Z_0$ on $8\mu\|D^{-1}\|\le1$ use the
  same motions with zero determinant shift. Here are the
  details of this specialization. The spectral window of
  measured metric §3 now has rank zero below $2\mu$.
  On the relaxed support take $\sigma_{\min}(D)>2\mu$
  using its smooth gap cutoff inside $[2\mu,4\mu]$ with
  rank zero below the gap. Thus the hard density is $p_0$
  and the finite determinant factor is one. The hard inverse
  is bounded in the endpoint estimates since
  $(D^\dagger D)^{-1}\le(5/4)\mathcal R_\mu$ there.
  At fixed samples of conditional density $H$ from measured
  metric (2), the slow density of
  [measured tree §§2–4](overlap_measured_tree_dec22.md)
  at **d633cab6db616c5c2b8ad72a3cd60221a7cbdff7**
  is the whole $w p_0 H$, where $d\mu_\beta=w\,dU$.
  The derivative and stability estimates of measured metric
  §§2–3 hold on that window. With $\Lambda=N^{-\epsilon/32}$
  and $0<8u_*<\epsilon/32$, the mixed log derivatives of
  order $j\ge2$ cost $C_j\Lambda^j$ along the chains as
  in measured tree §3. A single slope exceeding $N^{-3u_*}$
  in modulus admits a favorable displacement of size
  $N^{4u_*}$ inside the relaxation, increasing the log
  density by at least $N^{u_*}-C\Lambda^2 N^{8u_*}$.
  The change preserves Haar at fixed samples and the image
  integral after integrating samples is at most $Z_0$.
  Summing over the polynomial number of slopes and signs
  gives every inverse power in these units. Sample failures
  have the same bound by measured metric (4). Thus the
  sample, window and slope cutoffs alone give measured tree
  (5), with support integral at most $Z_0$ and no exceptional
  indices. The singleton integration by parts and the other
  moments of its (6) now use the row times
  $(\Gamma D+\mathrm i\mu)^{-3}$, with $\Gamma$ the chirality,
  and the relative trace derivative and group estimates
  of measured terminal §2 verbatim. This proves (7) in
  vacuum units. No comparison of $Z_T$ from above is used.

All translations here preserve product Haar, the face factors,
the spectrum of $D^\dagger D$ and the transported link costs.
The spin translations include a sign for crossing the thermal
seam, hence conjugate the operators unitarily and preserve the
norm in (7).

### First exclude an exceptional part of the shifted event

In this section use the scalar bound $L=N y^{1/6}$ and
$\mu=1/(8L)$. On $\mathcal E_s(y)$ the first factor of (1)
bounds $\|M_s\|_6$ by $L$.
Thus $\|M_s\|\le L$. The increasing singular values obey
$\sigma_{j+r}(D)\ge\sigma_j(A_s)$ by rank interlacing. Thus
$$
 \operatorname{Tr}\mathcal R_\mu^3
 \le r\mu^{-6}+\|M_s\|_6^6\le C_r N^6 y.
$$
For each fixed $s$ use the first application of (7).
Transfer **only its exceptional set within $\mathcal E_s(y)$**
from $T_{b,s}$ to $T_b$ by (4), at cost at most $C_r y$.
On the remaining fields use (7), discard failure of the
face condition at the price in §3 and bound the trace by
$C_r N^6 y$. When averaging its nonnegative right side over
$s$, keep the two scalar restrictions (5) and drop the
others. These two restrictions do not depend on $s$.
Since $t^6N^6\le96^6$, (6) gives
$$
 \begin{aligned}
 \mathbb E_{\rm top}\mathbf1_{\mathcal E_s(y)}\|X_s\|^6
 &\le C_r y (1+\log N)^{4/3}N^{-4/13+19\epsilon/7}
                 +C_{\epsilon,B} yN^{-B}+C_r e^{-V},\\
 \mathbb P_{\rm top}(\mathcal E_s(y),\ \|X_s\|>1/2)
 &\le C_\xi y N^{-4/13+\xi}.                                        \tag{8}
 \end{aligned}
$$
Here and below choose $\epsilon$ sufficiently small relative
to $\xi$ and $B$ sufficiently large. Equation (3) shows that
every field of $\mathcal E_s(y)$ with $p_0=0$ lies in this
exception, including an accidental kernel.

### Comparison on the rest of the union

On $\mathcal E_s(y)$ with $\|X_s\|\le1/2$, (3) gives
$D$ invertible and $T_{b,s}\le C_r p_0$. Moreover
$$
 D^{-1}=M_s+tM_sQ_s^T(1-X_s)^{-1}Q_s M_s,\qquad
 t\max(\|M_sQ_s^T\|^2,\|Q_s M_s\|^2)\le\|M_s\|
$$
by the two expressions for $\operatorname{Re}M_s$.
The correction has rank at most $r$ and norm at most
$2\|M_s\|$. It follows that $\|D^{-1}\|\le3L$ and
$\|D^{-1}\|_6\le(1+2r^{1/6})\|M_s\|_6$.
By (4), throughout this set **or** on $\mathcal E_D(y)$,
$$
 \boxed{\displaystyle
 \|D^{-1}\|\le3L,\quad \|D^{-1}\|_6^6\le C_r N^6 y,\quad
 T_b(1+N^{-6}\|D^{-1}\|_6^6)\le C_r y\,p_0 .}                       \tag{9}
$$
The last inequality pairs the two factors of the *same*
test. Charging each separately would lose a second power of $y$.

Use the deterministic floor $\nu=1/(24L)$ and the second
application of (7) at $o=0,s$. Both floors in this section
are in $[N^{-8},1]$. At either origin set
$u_o=N^{-1}\|D^{-1}Q_o^T\|=N^{-1}\|Q_o D^{-1}\|$
by normality. Spectral Jensen in a unit vector in the
range of $Q_o^T$, using $8\nu\|D^{-1}\|\le1$, gives
$$
 u_o^6\le C N^{-6}\|Q_o\mathcal R_\nu^{3/2}\|_{\rm HS}^2,
 \qquad \|X_o\|\le t N u_o .
$$
For the second use
$M_o Q_o^T=D^{-1}Q_o^T(1+t Q_o D^{-1}Q_o^T)^{-1}$
with the right inverse factor of norm at most one.

Let $\mathcal G$ be the union of $\mathcal E_D(y)$ with
$\mathcal E_s(y)\cap\{\|X_s\|\le1/2\}$. On $\mathcal G$
the trace at $\nu$ is bounded by $\|D^{-1}\|_6^6$.
Inserting (7) and (9) therefore gives
$$
 \boxed{\displaystyle
 \frac1{Z_0}\mathbb E_s\!\int_{\mathcal G}
       (u_0^6+u_s^6) T_b\,d\mu_\beta
      \le C_\xi y N^{-4/13+\xi}.}                                   \tag{10}
$$
Indeed each integrand after (7) is bounded by
$C_r y N^\epsilon b^{-4} B_{\nu,o}(N^\epsilon)p_0$.
Drop all restrictions except (5) at $\nu$. The remaining
measure is translation invariant, so even at $o=0$ the
integral equals that of the uniform origin mean in (6).
The two angular exceptions cost $C_{\epsilon,B} y N^{-B}$
by (9), since $u_o^6\le N^{-6}\|D^{-1}\|_6^6$. The collar
failure costs $C_r y e^{-V}$ using the norm bound on
$\mathcal G$. This proves (10). Use $q Z_0\le Z_T$ and (8)
on the omitted part, bounding both responses there by one.
This gives (2) without assuming any translation symmetry of
the physical top measure.

## 5. Shift removal, prediction and all source readings

On $\mathcal G$, removing either shift changes the log of
the test by at most
$$
 \begin{aligned}
 |\log W_N(A_o)-\log W_N(D)|
   &\le \frac{13}{2N}\|M_o-D^{-1}\|_1 \le C_r u_o^2,\\
 M_o-D^{-1}&=-t D^{-1}Q_o^T(1+t Q_o D^{-1}Q_o^T)^{-1}Q_oD^{-1}.
 \end{aligned}                                                       \tag{11}
$$
The subscript one denotes the trace norm. For the ordered
singular values $x_j$ of an inverse divided by $N$, the
first log in (1) has partial derivatives bounded by six
since $x_j^5/(1+x_j^6)\le1$. Each of the first $r$ slots
adds at most $1/2$. Integrate on the straight segment
between the ordered lists and apply the trace norm singular
value inequality. Equivalently the latter follows by
applying the Hermitian eigenvalue inequality to the
off-diagonal Hermitian dilations and cancelling the factor
two. The last bound in (11) uses the displayed rank $r$
correction, the contraction and $tN\le96$.

Thus (10) bounds the integral of the **cube** of either
log difference over $\mathcal G$ in vacuum units by
$C_\xi y N^{-4/13+\xi}$. Under $\mathbb P_{\rm top}$,
on $\mathcal E_s(y)\cup\mathcal E_D(y)$, the probability
of a difference greater than $h>0$ at either origin, counting
any undefined difference as failure, is at most
$$
            C_\xi(1+h^{-3}) y N^{-4/13+\xi}.                        \tag{12}
$$
Indeed the omitted part is covered by (8). The event
$\mathcal E_D(y)$ requires no independent origin to apply
(10)–(11) at zero. We have **not** deduced the estimates
with $\mathcal E_s(y)$ replaced by $\{W_N(A_0)\le y\}$
in the top law.

For explicit powers now take $y=N^{1/6}$ and $\xi=1/78$.
Then $4/13-1/6-1/78=5/39>1/8$. Write $\mathcal E$ for
the union of the two events at this threshold. The
squared residual of the identity predictor in
[the predictor criterion (2)](overlap_terminal_predictor_gap_dec23.md)
at **449b3908e220dbb97be96e4eb0a836f7add9bd94**
obeys
$$
 \begin{aligned}
 \mathbb P_{\rm top}\{\mathcal E,\
       \sigma_{\min}^2(\mathcal A_t)\le1/2\}&\le C N^{-1/8},\\
 R(1)=\mathbb E_{\rm top}\|1-\mathcal A_t\|_{\rm HS}^2
           &\le C N^{-1/24}+ r\,\mathbb P_{\rm top}(\mathcal E^c).
 \end{aligned}                                                       \tag{13}
$$
Use $\|1-\mathcal A_t\|\le t+(1+t)\|X_0\|$ on $\mathcal E$,
(2) and (3), which also bounds the norm by one everywhere.
The first line includes all vacuum zeros in the event.
For any measurable $\mathcal F\subset\mathcal E$,
$$
 0\le\mathbb P_{\rm top}(\mathcal F)
         -\frac{q Z_0}{Z_T}\mathbb P_0(\mathcal F)
                 \le C N^{-1/24}.                                    \tag{14}
$$
In fact the density difference divided by $T_b$ is
$1-|\det\mathcal A_t|^{1/2}$, between zero and
$1-|\det\mathcal A_t|^2\le\|1-\mathcal A_t\|_{\rm HS}^2$
by (3) and the product inequality on $[0,1]$.
The same upper bound in absolute value applies with
any common spectator of modulus at most one. If
$\mathcal F\subset\mathcal E_D(y)$, the error also holds
after multiplying (14) by $Z_T/Z_0$. The restricted mass bound below justifies this second
normalization.

Use the full original ordered readings $I_J$, including
the blocking noise, and the pure noise reading
$I_{J,\mathrm{contact}}$ with covariance $-c_b C^{-1}$.
Take the supremum over ordered lists of at most $r$
terminal rows of norm at most one and a common gauge
spectator of modulus at most one. Then
$$
 \boxed{\begin{aligned}
 \frac1{Z_T}\mathbb E_s\int_{\mathcal E}
      \sup_J|I_J-p_0 I_{J,\mathrm{contact}}|\,d\mu_\beta
                        &\le C_r N^{-1/48},\\
 \frac1{Z_0}\int_{\mathcal E_D(y)}
      \sup_J|I_J-p_0 I_{J,\mathrm{contact}}|\,d\mu_\beta
                        &\le C_r N^{-1/48}.
 \end{aligned}}                                                       \tag{15}
$$
On $T_b>0$ use [the terminal Gaussian](terminal_spectral_probability.md)
at **30c9097aafdba4f849a8025f04bd95fdcdf19177**.
Every $I_J/T_b$ is a polynomial in $D_b=c_b^{-1}(1-X_0)$
on $\|D_b\|\le2$ with uniformly bounded coefficients at
fixed $r$. At $D_b=c_b^{-1}1$ it equals
$c_b^{-r/2}I_{J,\mathrm{contact}}$, with the same
identity for the empty list. Subtract the empty-list
polynomial times $I_{J,\mathrm{contact}}$ and use
$c_b^{-1}\le3$ to bound the result by $C_r\|X_0\|$.
This is the ordered polynomial argument of
[aligned terminal §3](overlap_aligned_terminal_dec22.md)
at **7787be15ae731464d15651de97e51d0e3b836ce6**.
All readings vanish on $T_b=0$ by
[the terminal criterion](terminal_normalization_equivalence.md)
at **ef6705e3d242dbf45e254e813260a56b1f1575b1**.

For clarity about the second normalization in (14)–(15),
on $\mathcal E_D(y)$ and $\|X_0\|\le1/2$ equation (3) gives
$T_b\le C_r p_0$. On the rest of $\mathcal E_D(y)$ its
integral is at most $C N^{-1/8} Z_0$ by (2). Thus the
total mass in these units is bounded. Hölder on the
respective restricted measures proves both assertions.

## 6. Tests and the remaining integral

There is an inverse-free sufficient test for (1) at $y=N^{1/6}$.
$$
 \det[(L^\dagger L)^3+N^{-6}1]^4
                         \le N\det(L^\dagger L)^{12}.                \tag{16}
$$
It fails on every singular $L$. For $L=D,A_s$ invertible
the full product of $1+(N\sigma_j(L))^{-6}$ must then
be at most $N^{1/4}$. The singular values occur in pairs.
Indeed the antiunitary spinJ times conjugation commutes with
$D$ by the Majorana identities, and with $P_s$ by the real
spin-independent transports. It squares to minus one and
commutes with $L^\dagger L$. Each eigenvector therefore has
an orthogonal partner. Expanding the product over one member
per pair bounds $1+N^{-6}\|L^{-1}\|_6^6$ by twice the square
root of the full product. Thus (16) implies
$W_N(L)\le2N^{7/48}\le N^{1/6}$ for all sufficiently large $N$.

On the identity field both tests (16) eventually hold.
The thermal gap $1/N$ and the count at most $C V(v+1/N)^4$
below singular value $v$ from the massless pressure proof
bound $N^{-6}\|D^{-1}\|_6^6$ by a constant by summing
the dyadic shells starting at $1/N$ with costs $C2^{-2j}$
at shell $j\ge0$. The correction in (11) has norm at most
$t N^2\le96N$ and rank at most $r$. Thus the shifted sixth
trace has the same bound in these units and the log of each
full product is bounded. This check gives no uniform probability.

In particular, (12)–(14) imply the following comparison using
only *unshifted* vacuum probabilities on the right.
$$
 \begin{aligned}
 \frac{q Z_0}{Z_T}\mathbb P_0\{W_N(D)\le y/2\}-C N^{-1/8}
        &\le\mathbb P_{\rm top}\{W_N(A_s)\le y\}\\
        &\le\frac{q Z_0}{Z_T}\mathbb P_0\{W_N(D)\le2y\}
                                                     +C N^{-1/24}.
 \end{aligned}                                                       \tag{17}
$$
Use $h=\log 2$ in (12). The lower bound uses just the
pointwise inequality $T_b\ge q p_0$ in (3) and (12).
$$
 \begin{aligned}
 \mathbb P_{\rm top}(\mathcal E_s(y))
 &\ge\mathbb P_{\rm top}(\mathcal E_D(y/2))
    -\mathbb P_{\rm top}(\mathcal E_D(y/2)\setminus\mathcal E_s(y))\\
 &\ge (q Z_0/Z_T)\mathbb P_0(\mathcal E_D(y/2))-C N^{-1/8}.
 \end{aligned}
$$
Only the upper bound pays the error in (14). Intersect
the shifted event with the larger vacuum event before
applying that estimate.

If $\liminf_N\mathbb P_{\rm top}(\mathcal E)\ge p>0$,
(14) implies $\limsup_N Z_T/Z_0\le 2^{-r/2}/p$.
This suffices for the entire fixed-resolution terminal
criterion. If the probability tends to one then (3) and
(14) give $Z_T/Z_0\to 2^{-r/2}$ and (15) extends to the
full integral in vacuum units by the bounded polynomial
estimate on the complement. The positive-probability
hypothesis under the original interacting top density is
open. Neither bulk pressure convergence nor a test at the
identity field supplies it. No claim of unrestricted C14,
C18, an interacting trajectory or a continuum limit is made.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
