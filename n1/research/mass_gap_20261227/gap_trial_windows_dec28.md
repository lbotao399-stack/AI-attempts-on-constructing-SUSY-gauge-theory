# Four trial columns, the minus determinant and a spatial test in the original integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root.
Task overlap-adjoint-20261205, U14 and U15. Input 75418a8ccfa2f672ef0ca3380d8e29e20c23319d.
Output in this note and [XuGap](../mass_gap_formal_20261227/XuGap).
No grade change.

The first issue is whether four near-zero columns give the exact
chirality required by the unsourced Pfaffian minors. The second is
how much of a neighbourhood can enter the original massless integral
with a quantitative lower bound. We prove finite inequalities for both
questions. Section 5 gives a sufficient scalar estimate at varying
cutoff. The [smooth application](gap_smooth_quartet_dec28.md) proves
nonemptiness and positivity at every sufficiently fine fixed cutoff.

| Input | Blob | Use |
|---|---|---|
| [Quartet](gap_quartet_mass_dec28.md) | c07f2b9a2f32e6bf139acf5e22071f82b3ceb3fc | Filled determinant (1), mass (4), retained sum (5), original normalization (8) |
| [Pair inputs](gap_pair_inputs_dec28.md) | afb81c9d3287a364fa3ff5699e196641d5ac8dad | Full slots, chiral pencil and sign |
| [Pair §1](gap_twisted_pair_dec27.md) | 0f4334c04f2629329b591f6da73ff810f4751549 | Physical source, period and order of limits |
| [Band §§2–4](gap_twisted_band_dec27.md) | e176c6c964288af87196c09aca8254ffd5346b38 | Separate terminal comparison problem |
| [FourDifference](../mass_gap_formal_20261227/XuGap/FourDifference.lean) | 862b5b65ee1a578ccb0d842d2c1d8d470cd83ada | Rank identity for a regular pencil |
| [OriginalProfileSum](../mass_gap_formal_20261227/XuGap/OriginalProfileSum.lean) | 1615301356572bb1c91b91156ce34213a8b74117 | Source normalization |

## 1. A bound on one chirality

Take $n>0$ even. Throughout, $D$ is the half overlap on the $12n^4$
slots with the four properties of Pair inputs §1. The letter $C$
below denotes a real inverse bound. Write $G=\Gamma$, $M=(1-G)/2$,
$P=1-M$ and use the original Euclidean norm. Assume only
$$
 C>0,\qquad \|v\|\le C\|Dv\|\quad(Gv=-v).
 \tag{1}
$$
Grade hermiticity and GW give $D^*=GDG$ and
$D+D^*=2D^*D=2DD^*$. Set $H=D^*D$. Thus $H$ commutes with $G$
and $\|DGv\|=\|D^*v\|=\|Dv\|$. In particular,
$$
 \|(1-G)v\|\le2C\|Dv\|.
$$
All zero modes are plus. For $w=(1-G)v$,
$$
 \|Dw\|^2\le\|w\|\,\|Hw\|
       \le C\|Dw\|\cdot2\|D^2v\|.
$$
Cancel only for $\|Dw\|>0$. The GW identity gives
$$
 2Dv=(1-G)Dv+D(1-G)v+2GHv .
$$
The three terms have norms at most $2C,2C,2$ times $\|D^2v\|$.
Let $K$ project orthogonally onto the full kernel. The range of $D$
is its orthogonal complement by normality. Equivalently
$D(D+K)^{-1}=1-K$ by Quartet §1. Applying the preceding bound on
this range gives
$$
       \|(1-K)v\|\le (1+2C)\|Dv\| .
       \tag{2}
$$

[GradeNormal](../mass_gap_formal_20261227/XuGap/GradeNormal.lean),
[GradeKernel](../mass_gap_formal_20261227/XuGap/GradeKernel.lean),
[MinusFloor](../mass_gap_formal_20261227/XuGap/MinusFloor.lean),
[GradeRange](../mass_gap_formal_20261227/XuGap/GradeRange.lean).

## 2. A rank test and a spatial estimate

Take any linear $A$ from $\mathbb C^4$ into the slots. Require
$$
 s\|z\|\le\|Az\|,\qquad \|DAz\|\le\epsilon\|z\|,\qquad
             \eta=(1+2C)\epsilon<s .
 \tag{3}
$$
Then $KA$ is bounded below by $s-\eta$. There are at least four
**exact** zero modes. Suppose also that the nullity is at most four.
Now every zero mode is $KAz$. For any contraction $T$ such that
$\|TAz\|\le q\|z\|$ and $\kappa\ge0$, we have
$$
 q+\eta\le\kappa(s-\eta)\quad\Longrightarrow\quad
 \|Tv\|\le\kappa\|v\|\quad (Dv=0).
 \tag{4}
$$
Indeed $\|TKAz\|\le(q+\eta)\|z\|$. This works for simultaneous
restrictions $T_i$ to plus slots in site windows $A_i$, including
both spin coordinates and all three colours. The symbol $A_i$
denotes a set of sites, independently of the map $A$.

There are two useful checks on the upper bound.

* If $GA=A$ and (1) holds on the full orthogonal complement of
  $A\mathbb C^4$, the minus space lies there and $A^*$ is injective
  on the kernel. This is a single estimate on a space specified
  before constructing any lattice zero vector.
* With (1) alone the full plus pencil $D+P(1-D)$ has determinant
  $\det(D+K)$ by Quartet §1, since $PK=K$. The rank identity of
  FourDifference now gives
  $$
  \begin{aligned}
   \dim\ker D
     &=\operatorname{rank}\widehat P-\operatorname{rank}M
       =-\operatorname{Tr}(GD),\\
   \widehat P&=(1+G(1-2D))/2,\qquad \operatorname{rank}M=6n^4.
  \end{aligned}
  \tag{5}
  $$
  Use the traces of the projections and $\operatorname{Tr}G=0$.
  For $D=(1+G\,\operatorname{sign}H_W)/2$ the right side is
  $-\tfrac12\operatorname{Tr}\operatorname{sign}H_W$. Thus
  $\operatorname{Re}\operatorname{Tr}(GD)>-5$ suffices. No
  continuum lattice index comparison is needed in either check.

For a window the sum of the site masses $w_x$ of Quartet is one half
the sum of $\|T_i v_j\|^2$ over any orthonormal kernel frame.
Consequently $\sum_{x\in A_i}w_x\le2\kappa^2$. Use nonnegative
profiles $f_i$ summing to one and a discarded relation $B_i$
with $\operatorname{supp} f_j\subset A_i$ for $j\in B_i$.
For $j\notin B_i$ require $f_if_j=0$. The retained sum of original
pair coefficients is then at least $2(1-2\kappa^2)R_D$ by Quartet
(5), where $R_D$ is the positive oriented reduced Pfaffian.

[FourTrials](../mass_gap_formal_20261227/XuGap/FourTrials.lean),
[TrialProjection](../mass_gap_formal_20261227/XuGap/TrialProjection.lean),
[WindowRead](../mass_gap_formal_20261227/XuGap/WindowRead.lean),
[WindowTrace](../mass_gap_formal_20261227/XuGap/WindowTrace.lean),
[TrialWindows](../mass_gap_formal_20261227/XuGap/TrialWindows.lean),
[FullPlusMark](../mass_gap_formal_20261227/XuGap/FullPlusMark.lean),
[MinusRankTrace](../mass_gap_formal_20261227/XuGap/MinusRankTrace.lean),
[TrialComplement](../mass_gap_formal_20261227/XuGap/TrialComplement.lean).

## 3. Comparing reduced Pfaffians without moving a basis

Extend the minus Gram matrix by the identity on plus. One has
$$
 \mathcal G(D)=P+(DM)^*DM,\qquad R_D^2=\det\mathcal G(D).
 \tag{6}
$$
In fact $MD^*M=MDM$ and the circle identity gives $MHM=MDM$.
The full plus pencil is $1+M(D-1)$. Its determinant equals that
of $1+M(D-1)M$ by $\det(1+XY)=\det(1+YX)$ and $M^2=M$. These are
precisely the determinants in (6).

For any other charged overlap $E$ whose kernel is all plus, if
$t\ge0$ and $t\|Dv\|\le\|Ev\|$ on minus, then
$$
                     t^{6n^4}R_D\le R_E.
 \tag{7}
$$
Indeed $\mathcal G(tD)\le\mathcal G(E)$ as quadratic forms. To see
the determinant comparison, write the two matrices as $X^*X,Y^*Y$.
The second is invertible by (6), and $XY^{-1}$ is a contraction.
Its determinant has modulus at most one. Finally
$\mathcal G(tD)=(P+tM)^*\mathcal G(D)(P+tM)$ with
$\det(P+tM)=t^{6n^4}$. Positivity fixes the square root.
Using the identity matrix for the reference and (1) for the
comparison gives $R_D\ge C^{-6n^4}$.

[MinusGram](../mass_gap_formal_20261227/XuGap/MinusGram.lean),
[GramCompare](../mass_gap_formal_20261227/XuGap/GramCompare.lean),
[MinusDilation](../mass_gap_formal_20261227/XuGap/MinusDilation.lean),
[MinusCompare](../mass_gap_formal_20261227/XuGap/MinusCompare.lean),
[ReducedBounds](../mass_gap_formal_20261227/XuGap/ReducedBounds.lean).

## 4. An open set in the original link coordinates

Call $D$ a reference for $(C,\kappa,p)$ if it has the four overlap
properties, (1), a pure plus kernel of dimension four, the conclusions
of (4) on all the windows and $R_D\ge p$. Sections 1–3 give sufficient
tests. Use $p\ge0$, $\kappa\ge0$ and $0<\theta<1$, $C\theta<1$.
For $\|D-E\|\le\theta$ and another charged overlap $E$,
$$
\begin{aligned}
 \|Ev\|&\ge(1-C\theta)\|Dv\|\qquad(Gv=-v),\\
 R_E&\ge(1-C\theta)^{6n^4}p,\\
 \|T_i v\|&\le k\|v\|\qquad(Ev=0),\qquad k=\kappa+(1+2C)\theta .
\end{aligned}
\tag{8}
$$
The first line follows from the triangle inequality, giving (1)
for $E$ with inverse bound $C/(1-C\theta)$. The second follows by
(7). To see that the nullity is unchanged, the shifted projections
in (5) differ by $-G(D-E)$ of norm less than one. Each projection
acts injectively on the other's range, so their ranks agree.
The last line follows from (2) on $v$ and (4) on $Kv$.
Thus the retained integrand before gauge weight is bounded below by
$$
             Y=2(1-2k^2)(1-C\theta)^{6n^4}p
             \quad\text{if } 2k^2\le1.
$$

Use either A or P and write $W_\beta$ for its face product. Let
$\mathcal U$ be the set of fields $U$ for which some site gauge
change $g$ and some reference $D$ satisfy $\|D-D(gU)\|<\theta$.
Here $D(gU)$ denotes the continuous extension of the actual lattice
operator on the full link space. This is an arbitrary union of open
sets. In particular no measurable choice of references, eigenvectors
or gauges is required. Define
$$
    J=\int_{\mathcal U} W_\beta(U)\,dU .
$$
It is positive if some actual reference has positive face product,
by continuity and full support of product Haar. On the nonzero
support of the integrand's gauge factor, $D(gU)$ obeys all four
overlap properties. Both the weighted retained sum and $W_\beta$
are gauge invariant, so (8) bounds that sum below by $W_\beta Y$
on $\mathcal U$, including where $W_\beta=0$. Off the set the
weighted sum is nonnegative by Pair inputs §4. Each integrand is
continuous before restriction. Use $Z$ for the original strictly
positive vacuum partition function. The sum $Q$ of normalized
separated readings for the tests $r f_i$ satisfies
$$
                Q\ge r^2 JY/Z.
                \tag{9}
$$
Integrating against the law proportional to $W_\beta$ times the
vacuum Pfaffian would lose precisely the fields needed here.

[ShiftedStability](../mass_gap_formal_20261227/XuGap/ShiftedStability.lean),
[MinusBall](../mass_gap_formal_20261227/XuGap/MinusBall.lean),
[NearbyWindows](../mass_gap_formal_20261227/XuGap/NearbyWindows.lean),
[QuartetReference](../mass_gap_formal_20261227/XuGap/QuartetReference.lean),
[QuartetBand](../mass_gap_formal_20261227/XuGap/QuartetBand.lean),
[RetainedGauge](../mass_gap_formal_20261227/XuGap/RetainedGauge.lean),
[BandIntegrals](../mass_gap_formal_20261227/XuGap/BandIntegrals.lean).

## 5. A sufficient scalar estimate and its cost

If $2k^2\le1/2$ and $6n^4 C\theta\le1/2$, Bernoulli's inequality
gives $Y\ge p/2$. The remaining sufficient estimate along a cutoff
filter is therefore
$$
                       r^2 J p / Z\ge c>0
                       \tag{10}
$$
eventually. The budget inequalities and the partition conditions
must also hold eventually. Keep the finite profile labels and
discarded relation fixed, allowing all scalar quantities other
than $c$ and all windows and samples to vary. Along any nontrivial
such filter the retained sum is eventually at least $c/2$. If all
the retained readings converge, finite addition shows at least one
fixed retained pair has strictly positive limit.

[BandBudget](../mass_gap_formal_20261227/XuGap/BandBudget.lean),
[BandRatio](../mass_gap_formal_20261227/XuGap/BandRatio.lean).

This is a sufficient condition. A narrow band or the elementary
choice $p=C^{-6n^4}$ can give a very small bound. Existence of a
reference in every sufficiently fine box yields no cutoff-independent
$c$ by itself. In particular (10), the identification of the scale
$r$ with the transported source of Pair (2), convergence and transfer
to the primary pure sector all require further work.

## 6. Verification

For this note and the [smooth application](gap_smooth_quartet_dec28.md),
31 new modules and 112 statements passed individual Lean 4.19 checks
in dependency order with trust zero and the repository axiom audit.
The only reported axioms were propositional extensionality,
classical choice and quotient soundness. The 1,160-module source
scan found no reversed imports or duplicate audited names. A complete
fresh checkout replay is a distinct test. The smooth geometry and
compactness argument are given in writing. The Lean checks cover
their finite operator estimates, the algebra and the stated
implications. U1 remains open.

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
