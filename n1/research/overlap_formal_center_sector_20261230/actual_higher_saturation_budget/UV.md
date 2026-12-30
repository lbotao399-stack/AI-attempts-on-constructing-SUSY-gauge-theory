# Adjacent vacuum coefficients contain an extensive ultraviolet term

Issue [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655),
standalone D11 adjoint overlap supplier. Human operator Renko6626,
derivation and checks by OpenAI Codex, subagent `/root/flat`.
This is a finite mathematical argument with exact Python diagnostics.
The Hilbert–Schmidt bounds here are not claimed as Lean theorems.

On every admitted field with even side $N\ge4$, $V=N^4$, the single
Majorana vacuum coefficients satisfy
$$
 c_{h+2}\ \ge\ (V/9)c_h .
 \tag{U1}
$$
Even the contribution obtained by changing just one quartet with
$1/64\le s\le63/64$, where $s$ is a **squared** singular value,
is at least $(V/16)c_h$. This identifies an obstruction to using
unrestricted mass coefficients for the next saturation estimate.
It survives integration in each original law separately.

## Input and precedent

All main-tree references below use
`2132234d97c878a75827fbc268fe8642d228f42d`.
The untwisted thermal
[conditional increments §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/overlap_conditional_increments_dec13.md#L14-L77)
already use the eight distinct hops and give the recurrence with
$3V/98-j$ on the right. The thermal
[massive vacuum bulk](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/massive_vacuum_bulk.md#L10-L39)
bounds the mean of $s(1-s)$ below by $81/9800$ and obtains a bulk
band, also used in
[fine susceptibility](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/overlap_fine_susceptibility_dec14.md#L148-L158).
For the D11 law, the independent local lane
`n1/research/overlap_formal_center_sector_20261230/low_rank_pressure`
at `757712ea760e6d794c32193f434b6d025916c9f9`,
`ranks.md` lines 100–116, already obtains a binomial lower bound
from the $12V/98$ Wilson deficit estimate. The unrestricted divergence
follows already from that argument. Here we retain the four AP seams,
fixed flux and mandatory power $h$, improve the mean bound to $1/27$
by a mixed trace identity and orthogonal displacement count, and
locate the divergence in a narrower band separated from both endpoints.

Fix any closed binary face field $B$. Use
[D11 anchors](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/anchors.md#L3-L54),
the [four AP signs and gap](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/overlap_spin_regulator_dec25.md#L39-L65),
and the [collar](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/gauge_weight.md#L64-L91).
Thus $d\mu_B$ is periodic product probability Haar on $SU(2)$ links
times the original product of $W_\beta((-1)^{B_p}U_p)$ at $\theta=0$.
The adjoint links act in dimension three. The corrected fundamental
chord is at most $1/120$ on the closed support, hence the adjoint
chord is at most $1/60$. This uses the trivial adjoint action of the
center on each face. It gives no equality between different flux laws.
Write $b_{\mu\nu}$ for the six periods and
$h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod2\in\{0,1\}$.
The parity input from A09 as imported in the anchors is
$\dim_{\mathbb C}\ker D=2h+4j_0$ with $j_0\ge0$.

Take $D_m=D+m(I-D)$ and $p_m=\operatorname{Pf}(CD_m)$ in increasing
site, spin, color order, $C=\mathrm{spinJ}^{-1}\Gamma$, positive
Berezin exponent and $\operatorname{Pf}C=1$. Put
$c_l=[m^l]p_m$ and $z_l=\int c_l\,d\mu_B$. No gauge normalization
is implicit. By the signed spectral formula of the anchors,
$$
 p_m=m^h\prod_{i=1}^{M}\big(s_i+(1-s_i)m^2\big).
 \tag{U2}
$$
Include $j_0$ zero factors with $s_i=0$. Each upper-half-plane
eigenvalue $z$ contributes $s_i=|z|^2$ repeated $\mathrm{mult}(z)/2$
times, accounting for its conjugate as well. Omit the unit endpoints.
Each listed factor accounts for four complex dimensions, so
$M\le3V$. No grouping of the residual unit multiplicity into quartets
is required. In particular $c_h=\prod_i s_i$ can vanish. All
coefficient inequalities below include that case.

## Wilson trace calculations

Put $n=12V$. Let $T_\mu$ be the four unitary covariant forward
shifts including the AP signs. They act trivially on spin. For the
[November Wilson stencil](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L37-L48)
write, with Hermitian Euclidean Clifford matrices $\gamma_\mu$,
$$
 \begin{aligned}
 X_\mu&=(T_\mu+T_\mu^\dagger)/2,\qquad
 Y_\mu=(T_\mu-T_\mu^\dagger)/2,\\
 L&=3I-\sum_\mu X_\mu,\qquad K=\sum_\mu\gamma_\mu Y_\mu,\qquad
 A=H_0=L+K=US,\qquad S=|A|,\quad U=2D-I .
 \end{aligned}
$$
Here $Y_\mu$ denotes the skew part of a shift only.
$U$ is unitary, $S\ge I/\sqrt2$. The two hopping matrices
$(I\mp\gamma_\mu)/2$ are complementary orthogonal projections, so
$X_\mu-\gamma_\mu Y_\mu$ is unitary. Thus $\|S\|\le7$, improving
the sufficient bound $13$. Put $J=A-A^\dagger=2K$.
Each row of site blocks in $J$ has eight distinct unitary blocks, so
$\|J\|_{\rm HS}^2=8n$. The two neighbors on one axis can coincide
at $N=2$, which is excluded. The identity
$J=(U-I)S-S(U^\dagger-I)$ gives immediately
$$
 \operatorname{Tr}(I-D^\dagger D)
 =\tfrac14\|U-I\|_{\rm HS}^2\ge n/(2\cdot7^2).
 \tag{U3}
$$

For a stronger bound that excludes both spectral edges, introduce
$$
 P=-\sum_\mu Y_\mu^2=4I-\sum_\mu X_\mu^2,\qquad
 R=-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu[Y_\mu,Y_\nu],
 \qquad F=[L,K].
$$
These matrices are Hermitian, $K^\dagger K=P+R$,
$S^2=L^2+P+R+F$, $AA^\dagger=S^2-2F$, and
$\operatorname{Tr}P=2n$ by the absence of two-step windings.
For $\mu\ne\nu$ each oriented commutator of the two shifts has
norm at most $1/60$ by multiplication by unitary shifts to close
the plaquette. The AP factors cancel around that loop. Each
$[X_\mu,Y_\nu]$ or $[Y_\mu,Y_\nu]$ uses four such commutators with
coefficients $\pm1/4$. Their displacements $\pm e_\mu\pm e_\nu$
are distinct modulo $N$, so the **squared** Hilbert–Schmidt norms
sum with factor $1/16$. Different unordered pairs also have disjoint
displacements. For $F=-\sum_{\mu\ne\nu}\gamma_\nu[X_\mu,Y_\nu]$
the two orders on one pair are spin-orthogonal by
$\operatorname{tr}_{\rm spin}\gamma_\mu\gamma_\nu=0$.
Same-axis commutators vanish. Consequently
$$
 \|F\|_{\rm HS}^2\le\frac{12\cdot4\,n}{16\cdot60^2}=\frac n{1200},
 \qquad
 \|R\|_{\rm HS}^2\le\frac{6\cdot4\,n}{16\cdot60^2}=\frac n{2400}.
 \tag{U4}
$$

The useful mixed identity is
$$
 \boxed{\displaystyle
 \|JS\|_{\rm HS}^2=104n+4\|R\|_{\rm HS}^2.}
 \tag{U5}
$$
Indeed $\operatorname{Tr}((P+R)F)=0$ since $P+R=-K^2$ commutes
with $K$. The spin trace kills $RL^2$ and $RP$. Each step in
$X_\mu$ flips one coordinate parity and $P$ preserves them all,
including at the seams since $N$ is even. Thus $PX_\mu$ and
$PX_\mu X_\nu$ for $\mu\ne\nu$ have zero trace. It follows that
$$
 \operatorname{Tr}(PL^2)=
 \operatorname{Tr}\left(P\left(9I+\sum_\mu X_\mu^2\right)\right)
 =13\operatorname{Tr}P-\operatorname{Tr}P^2 .
$$
Expand $4\operatorname{Tr}((P+R)S^2)$ to get (U5). In particular,
possible four-step windings at $N=4$ have not been discarded.

Set $S'=USU^\dagger$, $E=U^\dagger S-SU^\dagger$ and
$\Delta=S'-S$. Then $UE=-\Delta$ and
$S'\Delta+\Delta S=-2F$. Left and right eigenbases for $S'$ and
$S$ make each multiplier in this last equation at least $\sqrt2$.
Hence $\|E\|_{\rm HS}^2\le 2\|F\|_{\rm HS}^2\le n/600$.
Take the real Hilbert–Schmidt pairing of
$J=(U-U^\dagger)S+E$ with $J$, moving the right multiplier $S$
onto the test matrix. By (U4)–(U5),
$$
 8n\le\sqrt{(104+1/600)n}\,\|U-U^\dagger\|_{\rm HS}+n/\sqrt{75}.
$$
Writing $G=D^\dagger D$, the unitary eigenphase formula
$s=(1+\cos\varphi)/2$ gives
$$
 \frac{\operatorname{Tr}(G(I-G))}n
 =\frac{\|U-U^\dagger\|_{\rm HS}^2}{16n}
 \ge\frac{(8-1/\sqrt{75})^2}{16(104+1/600)}
 >\frac1{27}.
 \tag{U6}
$$
The last inequality holds even replacing $1/\sqrt{75}$ by $3/25$.

## Which coefficients pay this cost

The endpoints contribute zero to (U6). Let
$\mathcal B=\{i:1/64\le s_i\le63/64\}$. Outside this band
$s(1-s)\le1/64$. Counting four slots per interior factor gives
$$
 \sum_i s_i(1-s_i)>V/9,\qquad
 \sum_{i\in\mathcal B}s_i(1-s_i)>
 3V(1/27-1/64)=37V/576>V/16 .
 \tag{U7}
$$
Thus $|\mathcal B|>V/4$ since each summand is at most $1/4$.
The corresponding singular values lie in
$[1/8,\sqrt{63}/8]\subset[1/128,127/128]$.

Expand (U2) in $x=m^2$ after removing the mandatory monomial.
Each term for a subset $I$ of $j$ marked indices has factors
$1-s_i$ on $I$ and $s_i$ elsewhere. Replacing an unmarked
$s_i$ by $1-s_i$ makes the new term at least the old term times
$1-s_i$, and hence at least the old term times $s_i(1-s_i)$.
This works even at zero. Each enlarged subset occurs $j+1$ times.
Using $\operatorname{Tr}(I-G)=2h+4\sum_i(1-s_i)$ yields
$$
 (j+1)c_{h+2j+2}\ge
 \max\left\{\frac{\operatorname{Tr}(I-G)-2h}{4}-j,\quad
               \frac V9-\frac j4\right\}c_{h+2j}.
 \tag{U8}
$$
Here a marked index costs at most $1$ in the first sum and $1/4$
in the second. This gives (U1). Keeping only the first replacement
in $\mathcal B$ gives the more specific bound
$$
 \frac V{16}c_h
 \ \le\ \sum_{i\in\mathcal B}(1-s_i)\prod_{l\ne i}s_l
 =c_h\sum_{i\in\mathcal B}\frac{1-s_i}{s_i}
 \ \le\ 189V c_h .
 \tag{U9}
$$
In particular this extensive contribution has both bounds without
any hypothesis on the smallest singular value.

The same localization works for higher powers. Let $b_j$ be the
sum for exactly $j$ marks, all in $\mathcal B$, with every other
factor left at its constant term. Then $b_0=c_h$ and $b_j\le c_{h+2j}$.
Repeating the replacement argument inside the band gives
$(j+1)b_{j+1}\ge(V/16-j/4)b_j$ using (U7). Also
$b_j\le c_h\binom{3V}j63^j$ by bounding each marked ratio.
Thus for fixed $j$ and sufficiently large $V$, the band alone
contributes between two positive multiples of $V^j c_h$, with
constants depending only on $j$.

Integration gives $z_{h+2}\ge (V/9)z_h$ without a positivity
assumption on the minimal coefficient. Along any sequence with
$z_h>0$, $a\to0$, and physical side $d=aN$ bounded below by a
positive constant,
$$
 \frac{a^2 z_{h+2}}{z_h}\ge\frac{d^4}{9a^2}\longrightarrow\infty,
 \qquad
 \frac{a\sqrt{z_hz_{h+2}}}{z_h}\ge\frac{d^2}{3a}.
 \tag{U10}
$$
For each fixed $k\ge1$ the same iteration for large $N$ gives
$a^{2k}z_{h+2k}\ge (z_h/k!)\prod_{j=0}^{k-1}a^2(V/9-j/4)$.
The fixed-side and growing geometries of
[D11 sources](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/sources.md#L1-L44)
satisfy the side condition. For $B=0$, $z_0>0$ already follows
from the identity links. On each of the four AP axes the free
momenta $(2k+1)\pi/N$ avoid $0,\pi$ modulo $2\pi$ for even $N$,
so the free overlap has no zero. The positive collar weight and
$c_0$ stay positive on an open set. This provides an actual law on
which the unrestricted budget fails. No odd-sector positivity
is used or proved. Where $z_h=0$, only the undivided estimates apply.

## Removing the extensive term before integration

In this section $H_r$ denotes a scalar product of singular values,
distinct from the Wilson matrix $H_0$ used above. Delete the
first $r$ singular values in increasing order **once per skew pair**.
Take $H_r$ to be the product of all remaining values.
Then $H_h=c_h$ and $H_{h+2}=\prod_{i>1}s_i$ after sorting the
quartet list. These are single ordered deletions. For
$0<b<1/64$ define
$$
 W_b=\sum_{s_i>b}\frac{1-s_i}{s_i},\qquad
 R_b=\sum_{s_i\le b}(1-s_i)\prod_{l\ne i}s_l,\qquad
 L_b=\#\{i:s_i\le b\}.
$$
Ties at $b$ remain low. The exact split and comparison are
$$
 \begin{aligned}
 c_{h+2}&=c_h W_b+R_b,\qquad V/16\le W_b\le3V/b,\\
 (1-b)\mathbf1_{\{s_1\le b\}}H_{h+2}
 &\le R_b\le L_b H_{h+2},\qquad
 b H_{h+2}\le c_h+bR_b .
 \end{aligned}
 \tag{U11}
$$
Indeed $W_b$ contains the whole band in (U9), with the lower bound
from (U7) even when $c_h=0$. The largest remaining product occurs
when deleting the smallest $s_i$. If it is low, its summand is
$H_{h+2}-c_h$. Otherwise $bH_{h+2}\le c_h$. One extra zero quartet
gives $R_b=H_{h+2}$, and two or more give zero for both.
All functions are measurable by ordering the singular values on each
multiplicity stratum.

With $b=a^2$ at sufficiently small spacing, the term $\int R_b\,d\mu_B$
retains the first low quartet and all exact vacuum saturations at this
degree. The subtraction uses the **same links** in $\int c_h W_b\,d\mu_B$.
Replacing $W_b$ by a constant or a separately integrated average has
no justification from these estimates. Control of the low product
or its multiplicity-weighted integral still needs a separate estimate.
Nothing here implies divergence of a fixed family of physical source
rows, or of a sorted deletion budget. Their order signs, projections,
profiles and support weights are absent from the unrestricted vacuum
coefficient.

## Replay

Run `python3 -I -B uv_checks.py` in this directory. The script
uses rational arithmetic, Clifford products and cyclic traces of
oriented shift words, retaining winding words for $N=4$. It checks
the mixed and commutator identities at sides $4,6,8$ and the
two-step obstruction at $2$. At the free four-AP $N=4$ field the
exact mean of $s(1-s)$ is $10409/155782$, with $720$ of $768$
quartets in $\mathcal B$. A separate algebraic enumeration checks
$924$ lists counting both parities, including zero factors and
threshold ties. These synthetic lists test the product calculations
only. The general support estimates above use the analytic argument.
