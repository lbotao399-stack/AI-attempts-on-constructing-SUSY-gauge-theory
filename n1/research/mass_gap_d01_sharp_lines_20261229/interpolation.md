# Independent sharp rows from interpolation on a spectral subspace

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap D01.2 and XuGap U08–U09.
Operator Li Botao. Author OpenAI Codex GPT-6.
Use [the fixed input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c9eb248ac7947fc4d526403cf213bfc4d142b7da)
and the hypotheses, scales, regulator, order of limits, brackets
and rapid-error convention of [Lines §1](sharp_lines.md).

A useful way to exclude a large inverse is to recover a **selected
spectral row** by contraction on the actual output. At one draw
this permits arbitrary choices of heights for different rows.
The resulting bound involves only uncut coefficients, single probes
and visible height pairings **outside** the recovered subspaces.
The proof does not diagonalize the retained Gaussian or divide by
its norm.

## 1. The cost of recovering rows

Keep the entire centered coefficient ket $\mathcal W_s$ on $B$.
An uncut retained row $b B$ in front of any word is obtained by
exterior contraction on its output, with operator norm at most
$\|b\|$. Moving the slot past other external slots introduces
only its order sign. This is the alternating coefficient definition
of [Retained §1](../overlap_adjoint_20261205/overlap_division_retained_dec24.md).
Write $\Lambda=\|\mathcal W_s(\varnothing)\|$.
Use the skew centered inverse $K$ on the positive complement,
zero on the kernel. Its plus-minus block is $X$ of [Lines (2)](sharp_lines.md).
For $c>0$ use
$$
 C_c(r)=rE_c K B^T,\qquad A_c(r,t)=rE_c Kt^T.
$$
Here $E_c$ acts on both chiralities and $E_c K=K E_c^T$.
Both pairings vanish between like signs. In the first pairing
this means the columns of $B^T$ with the same sign as $r$ vanish.
Use [Edges (1)–(2)](../overlap_adjoint_20261205/overlap_window_edges_dec28.md)
with the original order signs throughout.

Give a finite list $I$ of spectator positions, with chiral
microscopic rows $u_i$. There is no condition on the signs
relative to one another. Include height zero in the finite common
height set even when $E_0=0$. Choose a set $S_i$ of heights
containing zero. For each $a\in S_i$ require a row $b_{ia}$ on
the retained coordinates of the same chirality with
$$
 b_{ia} B E_{S_i}=u_i E_a,\qquad E_{S_i}=\sum_{d\in S_i} E_d.          \tag{1}
$$
The condition applies **simultaneously** on the indicated subspace.
Visibility on each separate eigenspace need not imply (1).
The coefficients need not be unique. One may use the minimum
Euclidean norm solutions, Borel by finite spectral calculus on
rank strata. Other measurable solutions are equally valid.

With $J_i$ the complement of $S_i$ in the height set, the exact decomposition is
$$
 u_iE_d =
 \begin{cases}
    u_i E_d,&d\in J_i,\\
    b_{id} B-\displaystyle\sum_{c\in J_i} b_{id} B E_c,&d\in S_i.
 \end{cases}                                                       \tag{2}
$$
Thus after absolute summation over $d$ we can charge either
an uncut contraction of total cost $\alpha_i=\sum_a\|b_{ia}\|$,
or a positive projection with row taken from the **list with
multiplicities** $\mathcal R_i=(u_i,(-b_{ia} B)_{a\in S_i})$
and height in $J_i$. Define
$$
\begin{aligned}
 R_i&=q^{-1/2}\sum_{r\in\mathcal R_i}\|r\|,&
 M_i&=\sum_{r\in\mathcal R_i}\sum_{c\in J_i}\|C_c(r)\|,\\
 D_{ij}&=\sum_{r\in\mathcal R_i,t\in\mathcal R_j}
                 \sum_{c\in J_i\cap J_j}|A_c(r,t)|,&
 L_i&=\alpha_i+M_i .
\end{aligned}                                                       \tag{3}
$$
In particular $D_{ij}=0$ for equal signs. These costs can vary
with the original draw. They involve whole heights. No refinement
inside a tie is used.

For a finite set $I$ write
$$
 H(I)=\sum_{M}
        \prod_{\{i,j\}\in M} D_{ij}
        \prod_{i\notin V(M)} L_i,                                  \tag{4}
$$
where $M$ runs over disjoint unordered pairs of elements of $I$,
including the empty matching, and $V(M)$ is the set of covered
vertices. Thus $H(\varnothing)=1$.

## 2. A finite bound with a single distinguished row

Let $V(I)$ denote the sum of ket norms with the $u_i E_{d_i}$
inserted in a fixed order over all tuples of heights. Include
the original unfiltered output at every tuple. Let $V_f(I)$
also insert $f E_d$ and sum over $d$, for a row $f$ with no
interpolation requirement. Use the two finite quantities
$$
 Y_f=\sum_d\|\mathcal W_s(fE_d)\|,\qquad
 E_f^2=\sum_j\|\mathcal W_s(f,e_j)\|^2,
$$
where $e_j$ runs through all individual complex microscopic
coordinates of both signs. Then at **every** draw satisfying (1),
$$
\begin{aligned}
 V(I)&\le\Lambda H(I),\\
 V_f(I)&\le Y_f H(I)+
 \sum_{i\in I}\big(\sqrt q\, E_f R_i+
                \|\mathcal W_s(f)\| M_i\big)H(I\setminus\{i\}).
\end{aligned}                                                       \tag{5}
$$

First prove the following estimate for any row $r$ and any
set $T'$ of positive heights:
$$
 \Lambda\sum_{c\in T'} |A_c(f,r)|
       \le \|r\| E_f+\|\mathcal W_s(f)\|
                         \sum_{c\in T'}\|C_c(r)\| .                 \tag{6}
$$
Hold $f$ **uncut**. Expand the positive external row $rE_c$
in $\mathcal W_s(f,rE_c)$. It cannot supply a compulsory column.
Its direct term is $A_c(f,r)\mathcal W_s(\varnothing)$, up to
the common sign. Its other term is exterior multiplication of
$\mathcal W_s(f)$ by the one-form $C_c(r)$, up to sign.
This is the bordered Pfaffian expansion at that position,
including all possible retained partners. Solve for the direct
term. The sum of the norms of $\mathcal W_s(f,rE_c)$ costs
$\|r\|E_f$ by orthogonal Cauchy on the microscopic coordinate
of the second slot, as in [Signed (3)](../mass_gap_u08_spectral_20261228/critical_signed_dec28.md).
Exterior multiplication costs the Euclidean norm of the
one-form. This proves (6), including when $\Lambda=0$.

Now expand (2) at every spectator. Apply all the uncut
contractions **last** on the resulting coefficient ket, paying
their norms. Thus any possible pairing with those contractions
is already included. For each other spectator use its positive
row expansion. Each term is determined by disjoint direct
pairs of external slots and by exterior multiplication for
those positive spectators ending in the retained output.
One may always expand the first remaining positive spectator
and iterate. This visits each matching once. With no $f$,
every direct pair forces the two positive heights to agree
and costs $D_{ij}$ after summation. Each unmatched spectator
contributes $M_i$ or the uncut cost $\alpha_i$. The base ket
has norm $\Lambda$. This proves the first line of (5).

With $f$ present, leave its height unchanged until all spectator
positions are expanded. If none takes $f$ as a direct partner
the same calculation leaves $Y_f$ in place of $\Lambda$.
If position $i$ takes $f$, its positive height $c$ must be
the height of $f$ as well. The remaining word ends at the base
ket, with factor $\Lambda$. Apply (6) to each member of
$\mathcal R_i$ on $J_i$. The other positions cost precisely
the majorant in (4) on $I\setminus\{i\}$. The case of a zero
height in the distinguished slot is in the first alternative.
This proves (5) without any full-rank assumption. In particular,
if missing compulsory columns could be supplied only by the single
distinguished slot they are still counted in $Y_f$.

The inequality is for height substitutions of **rows**. It takes
absolute values after assembling each alternating ket, before the
gauge integral. It also bounds arbitrary joint tests of the heights
of modulus at most one, and arbitrary further bounded functionals
of the retained output. It makes no assertion about separately
masking the possible Wick partners of an individual row.

## 3. The original brackets and a summable degree bound

Let $f$ run through the discrepancies of a fixed finite roster of
actual $B$ rows versus their $T$ comparisons. Use bounded coefficient
combinations and, when needed, split the rows by chirality.
[Signed (2) and (4)](../mass_gap_u08_spectral_20261228/critical_signed_dec28.md)
give
$$
       \left[\max_f(Y_f+\sqrt q E_f)\right]\le\epsilon_N .           \tag{7}
$$
We also have $[\Lambda]\le C$ by [Defect (1)](../mass_gap_u08_spectral_20261228/critical_defect_dec28.md).
For a **single** distinguished measured row the corresponding
signed comparison may instead be used when both bounds in (7)
are supplied by [Measured (1)](../overlap_adjoint_20261205/overlap_window_measured_dec28.md)
and Signed. This last variant does not move other measured
rows into the unfiltered output.

Take any measurable event $G$ where the spectator roster
admits (1). On $G$ choose a common cost $L\ge1$ dominating
$L_i$, $R_i+M_i$ and $\sqrt{D_{ij}}$ for all roster entries,
including possible repetitions. Take $L=1$ off $G$. Let $h_m$
count matchings of $m$ labeled vertices including isolated
vertices. Thus $h_0=h_1=1$ and
$h_{m+1}=h_m+m h_{m-1}$ for $m\ge1$. Empty sums below are zero.
For $|I|=m$, (5) implies
$$
  1_G V(I)\le 1_G\Lambda h_m L^m,\qquad
  1_G V_f(I)\le 1_G(Y_f+\sqrt q E_f) h_{m+1} L^m.                    \tag{8}
$$
Indeed $\|\mathcal W_s(f)\|\le Y_f$ and the second term of (5)
costs at most $m h_{m-1} L^m(Y_f+\sqrt q E_f)$.

For the simultaneous comparison use all $B$ and $T$ rows of
the fixed roster as eligible spectators. Let $\Delta_k$ denote
the maximum, over ordered lists of length $k$ in that roster,
of the sum over all height assignments of the norm of the
difference between the $B$ and $T$ kets. The **remaining**
output always stays $B$. Telescope one position at a time,
with exactly the same heights in both words, to obtain
$$
 \left[1_G L^{1-k}\Delta_k\right]\le k h_k\epsilon_N,\qquad k\ge1.
                                                                         \tag{9}
$$
The rapid constant is that in (7), independent of $k$. In particular
the unweighted error is rapid at every fixed degree on
$G\cap\{L\le x^b\}$ for any fixed $b$. This is an estimate
on that event in the original brackets, with no division by
its probability. No lower bound on its probability is implicit.

There is also a common positive majorant for all degrees.
For every fixed $r\ge0$,
$$
 \left[1_G\sum_{k\ge1}\frac{r^k}{k!} L^{1-k}\Delta_k\right]
       \le \epsilon_N r(1+r)\exp(r+r^2/2).                         \tag{10}
$$
This follows by differentiating the positive matching series
$\sum h_m r^m/m!=\exp(r+r^2/2)$, obtained by expanding the
exponential for singletons and pairs. Use monotone convergence
in the original positive brackets. Equivalently one may sum
over ordered lists with a product of absolute radii of total
mass at most $r$. The right tails are bounded by those of the
same convergent series. On $G\cap\{L\le C_0\}$ this gives an
**unweighted** bound and summable tail at every fixed radius
by replacing $r$ by $C_0 r$ and taking $C_0\ge1$.
A polynomial bound on $L$ gives (9) at each fixed degree but
does not by itself give this last assertion at unscaled radius.

## 4. Three useful choices of recovered subspace

**An arbitrary retained spectator at any rank.** For $u_i=a_i B$,
take $S_i=\{0\}$ and $b_{i0}=a_i$. When $u_i\Pi=0$, we can
instead take $S_i=\{0,p_i\}$ at any single positive height,
$b_{i0}=0$ and $b_{ip_i}=a_i$. In the first choice one may set
$b_{i0}=0$ if the row vanishes on the kernel. In particular
for a single retained spectator $w=aB$ with bounded coefficient
norm define
$$
 K(w)=
 \begin{cases}
 \displaystyle\min_{p>0}\sum_{c>0,c\ne p}\|C_c(w)\|,
       & w\Pi=0\text{ and a positive height exists},\\
 \displaystyle\sum_{c>0}\|C_c(w)\|,&\text{otherwise}.
 \end{cases}
$$
Take a minimizing height separately on each draw. By (5) and
the row norm bound of Defect,
$$
       \left[\frac{V_f(\{w\})}{1+K(w)}\right]\le\epsilon_N .          \tag{11}
$$
Indeed $M_i\le2K(w)$ and $R_i\le P_N$. This works at any rank.
Only the heights **visible in that particular pairing** occur
in $K(w)$. Even an extremely large visible pairing at a single
height is free when $w$ annihilates the kernel. For any finite
list of retained spectators with bounded coefficients,
$D_{ij}\le C K(u_i)$ with the same choices, since each second
row is a retained combination and the sum restricts to
$J_i\cap J_j$. Thus one may drop a different height for every
eligible spectator in the one-discrepancy estimate (8).
For example, if every such $K(u_i)$ is polynomial the bound
is rapid without any restriction on the number of small
singular values of $D$. The simultaneous $B$ to $T$ telescope
also needs the intermediate $T$ rows covered.

**All rows on a visible low subspace.** Fix $b>0$,
$q/b\le P_N$, and take all heights below $b$ for $S_i$,
including zero. Suppose on $G$ that on the range of
$P=1_{[0,b)}(|D|)$,
$$
                  \|Bv\|\ge \sqrt q\, x^{-a}\|v\|                  \tag{12}
$$
for some fixed $a$. The zero-dimensional case is vacuous.
There are at most $\dim(\mathrm{output})$ nonempty low
heights. Put $b_{it}=u_i E_t(BP)^+$, where the superscript
denotes the Moore–Penrose inverse. Then (1) holds, by
$(BP)^+ BP=P$ under (12). The chirality split is preserved.
For $\|u_i\|\le\sqrt q P_N$ the total coefficient cost is
polynomial, since $\|(BP)^+\|_{\rm op}\le x^a/\sqrt q$.
For all complementary heights orthogonal Cauchy gives
$$
 \sum_{c\ge b}\|C_c(r)\|\le b^{-1}\|r\|\|B\|,\qquad
 \sum_{c\ge b}|A_c(r,t)|\le b^{-1}\|r\|\|t\|.
$$
Hence $L\le P_N$ and (9) gives rapid unrestricted-in-height
comparison at each fixed degree for **any signs**, even if all
of the positive heights in $P$ are smaller than every inverse
polynomial times $q$. The same conclusion holds under (1) with
polynomial coefficient costs on these subspaces. Injectivity on
the entire low space is sufficient only. For instance a common
invisible subspace inside each height on which all the required
rows vanish can simply be excluded in (12).

This is a source estimate with one simultaneous interpolation
requirement. A good subspace for $E P_{\rm row} E$ at higher
energies as in [Global §§1–2](../mass_gap_d01_global_observer_joint_low_review_dec29/D01-original-regular-source-global-observer-compression-dec28.md)
need not be this subspace or commute with sharp heights.
No derivation of (12) from a separate estimate on each height
is used here.

**The kernel only.** Take $S_i=\{0\}$ for all spectator rows.
The exact solvability condition is that every required
$u_i\Pi$ belongs to the row span of $B\Pi$. In particular this
holds on its full-column stratum, and also on deficient strata
with no additional visible directions in the required rows.
Here $L$ can be bounded using the zero-mode lift costs and only
the absolute height sums of $B,B$, $T,B$ and $T,T$ pairings
on the positive complement, together with the row caps.
Neither a uniform bound on the unscreened microscopic inverse
nor a moment for an independent ensemble is required in (5).

## 5. Scope and an obstruction

For the two-positive-height example of [Mixed §5](mixed_rows.md),
both restrictions of the single retained plus row to the two
heights have the same nonzero coefficient. It is impossible
to interpolate either height while annihilating the other
with that output. Leaving one out costs order $s$ in $K(w)$.
The example with two compulsory sides has $w\Pi\ne0$ and one
large positive height. Choosing this positive height as well
as zero fails (1) for the same reason. Discarding that cost
without checking (1) would contradict the explicit lower bounds.
This explains why the zero condition cannot be suppressed.

Equations (5) and (8) are finite full-output estimates. Equations
(9)–(11) use the specified original one-probe bounds. For (9) at
unweighted fixed degree on the whole measure one still needs
enough control of the complementary **source** integral.
Small probability by itself cannot supply such a bound. The
examples are algebraic obstructions to that inference, with no
claim that the original gauge measure has these tails. The
centered words estimated here do not settle substitutions inside
a raw contact, renormalized operator mixing or the volume limit.

Signed by OpenAI Codex GPT-6 under Li Botao.
