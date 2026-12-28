# Independent translations of odd microscopic lists on separated physical supports

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **c39759e0eb7bb72e81b526037492e26dd45146b7**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturations and one original signed vacuum division. Use the
almost-every-coupling and zero-energy selections of the increasing
schedule. Take the cutoff limit at fixed selected period before the
period limit. Assume the hypotheses of the cited adjoint results,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Odd (1)–(8)](overlap_equation_odd_dec27.md)
  **eb2617f87a52fc28c5c80def4ffeed5c94dbc218**.
* [Probes (1)–(3), §4](overlap_coincident_marks_probes_dec26.md)
  **2d4b951246160c7775e13452f5ff34a7405d85ea**.
* [Weights (3)–(8)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Force (5)](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Columns (1)–(5)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Amplitudes (2), (4)](overlap_coincident_marks_amplitudes_dec26.md)
  **b5259b2528e7d2dc58d7c881d8e7f6a835636a36**.
* [Steps (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Block (2)](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Flags (1)–(6)](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Gauge (3)–(4)](overlap_reconstruction_gauge_dec27.md)
  **fb0e5f8981cf2e1048ae598790fa05f0cf3d3c9a**.
* [Mixed §§1–3](overlap_reconstruction_windows_dec27.md)
  **fa426851e80e9e05ddf72b0c772392007ab00435**.
* [Charge §3](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Products (7)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.

## 1. Two versions of the averaged bound

Take $a=a_N$, $M=m_N$, $m_i=a_0/a_i$, $H_i=M/m_i$,
$M_{i,l}=m_l/m_i$, $L_i=m_i/m_{i-1}$ and
$y=x_N=x+(11/(3\pi^2))\log M$. Let $t,d$ be the fixed
observing level and selected period. Use $V_N=(d/a)^4$
and the original integration $d\mu$ with denominator $\mathcal Z$.
The full exterior vector at $t$ in Block (2) is denoted by
$T_{J;I,t}$, where $I$ is the ordered list of original centered
coordinates and $J$ consists of the other prescribed coordinates
inserted at their own levels. The norm is taken **inside** the
integral.

Use $u$ for a tuple of $p$ independent fine translations, with
$p$ fixed. One translation moves one list with all its events
and relative offsets. Its positions range in a prescribed compact
region. The regions have fixed positive physical distances from
one another. Each list fits in a vanishing physical neighborhood
of its translation point. It suffices throughout that the same
positive margins hold on slightly enlarged translation regions.
Write $I(u)$ for the resulting ordered list, $o$ for the number
of translated lists of **odd** coordinate count. Use any subset
of the translation tuples, with divisor $V_N^p$ even on this
subset. For first-step event choices use one allowed residue
per list modulo $L_N$, as in Odd §1. A sum over all these residues
costs at most $L_N^{4p}$. This fits all the exponential allowances
below.

**Fixed lists beside actions.** Use bounded numbers of microscopic
coordinates in these regions. Retain the intermediate and fine
blocks in Cuts §1 and the demands $\chi$ for failures on its
inspection balls. All blocks and inspection balls are at a fixed
positive physical distance from the translated regions, including
the enlargements. These additional data do not vary with $u$.
Write $r_0$ for the first level with $m_{r_0}\ge\exp(y^{1/100})$.
As in Cuts, use levels at least $r_0$, omit demands at new block
levels and write $\mathcal S$ for the sum of $S_i^{3/2}$ on the
demanded levels. For each block use $s,k,n$ for its level, degree
and cover size, $h_s$ for its slot weight, $D_0,C_0$ as in Cuts.
With selections as in Cuts we have

$$
 \begin{aligned}
 &\frac{1}{V_N^p\mathcal Z}
 \sum_{\substack{u\\\mathrm{translation\ tuples}}}
    \int\chi\,\|T_{J;I(u),t}\|\,d\mu\\
 &\quad\le C M^{-3o/2}e^{C y^{1/100}-2\mathcal S}
    \prod_{\mathrm{blocks}} e^{C_0 n}(h_s/D_0)^k
    \prod_{\mathrm{selected\ blocks}}(m_{r_0}/m_s)^{7/5}.
 \end{aligned}                                                     \tag{1}
$$

For the projected actions of Cuts §3 replace $(h_s/D_0)^k$
by $h_s^k 2^{-k}$ as in Cuts (4).

**Growing lists beside coarse coordinates.** Instead use no
inspections, and just $k\le 2y^{1/20}$ arbitrary coordinates
of $J$ at one level $s$ with $m_s\le\exp(y^{1/20})$, or no $J$.
No separation of $J$ is needed. On the fine lists use the
groups, lengths $l_i$ and events $\mathcal B(u)$ of Probes
(1), $n$ coordinates and $q$ events in total, with
$n+q\le C_*(1+y^{1/5})$. Here $n$ is the count on all lists,
unrelated to the cover size in (1). The fixed bounded extra
lists of Probes may be included. Take
$\varepsilon=10^{-9}$, $\theta=3-2\varepsilon$,
$R=\lceil y^{1/32}\rceil$ and $S_N=\exp((\log\log y)^2)$.
Then

$$
 \begin{aligned}
 &\frac{1}{V_N^p\mathcal Z}
 \sum_{\substack{u\\\mathrm{translation\ tuples}}}
  \int {\bf1}_{\mathcal B(u)}\|T_{J;I(u),t}\|\,d\mu\\
 &\quad\le C M^{-3o/2}
  \exp(C y^{1/10}+C(1+k)\log y-qS_N^{3/2})
  \prod_{\substack{i\in I\\\mathrm{fine\ coordinates}}}
                 C y^{\varepsilon/2} M_{N-l_i,N}^{-\theta/2}.
 \end{aligned}                                                     \tag{2}
$$

Without events and with arbitrary relative positions inside
each neighborhood the bound with lengths zero can be enlarged to

$$
 C M^{-3o/2}\exp\{C y^{1/10}+C(1+k+n)\log(2+y+k+n)\}.              \tag{3}
$$

The constants may depend on the fixed regions, $p,t,d,C_*$ and
the fixed-order data. In (2) the constant per coordinate is
independent of the growing count. No assertion of this sharp
power at a single placement is needed.

## 2. Separating the labels down to a common level

Apply Block (2) with the actual rows of the intermediate
substitutions. Take Cauchy–Schwarz in the histories and the
translations together. In each of the two positive readings
enlarge the prescribed pair colors as in Odd §1. Before making
any connected expansion majorize the indicator of allowed
tuples by a product of nonnegative smooth periodic profiles of
the individual translation points. Take profiles equal to one
on the original regions and zero outside the enlargements.
The relative offsets are held fixed, as are the residues
allowing the events. There is no change of the event tests
on this enlargement. It is the resulting **signed integral of
a positive reading** that is estimated below.

In (1) cut just above the insertions and inspection at $r_0$.
In (2)–(3) cut at the first $r_0$ with
$m_{r_0}\ge\exp(y^{1/12})$, hence strictly finer than $s$.
Write $T=\exp(y^{1/100})$ or $\exp(y^{1/12})$ respectively.
At and above this cut remove every connected increment and
new number meeting a translated list and a different list,
a block, or an inspection. This includes a newly marked
packing entry at an inspection. Each contributing flag
there has a site in the specified ball. No entry involving
only a translated list is modified. In (1) also make the
deletions between selected blocks and other blocks of
Cuts §2. Numerical factors already extracted are multiplied
as usual.

Here is a useful way to bound the deletion error without
imposing a growing-list assumption on Flags. Do this comparison
alone at radius $\exp(-y^P)$ for each translated pair and
event, for a fixed $P>3$. The first-push estimates of Weights
§2 and Probes §4 then give total added cost below $y^{-8}$
including all new labels. Use the block radii of Cuts in
(1), and the usual radii $y^{-8}$ on the later coordinates
of Gauge §2 in (2)–(3). One can evaluate the inspection
variables by Flags (3) first at radius one. The distance
between the records of a deleted term is at least $c m_i$
at every relevant level $i\ge r_0$, including after taking
the ancestors and the ball radii into account. Use one spare
cover unit in the output, also at numerical extraction.
At an inspection acting directly on a carried entry use the
extra reserve of the step just producing it. Cuts (3), the
linear difference bound of Flags (2) and the bounded number
of further block or coarse insertion steps give an error
bounded by $C y^C\exp(-c T/b_N)$ at these small radii, where
$b_N=\lceil(\log y)^2\rceil$. This argument uses the total
norm for all translated labels together. The polynomial
number of labels is absorbed at their first insertion.
The other trajectory data do not have to be rescaled.

Undoing all these small radii costs at most $\exp(C y^{P'})$
for a fixed $P'$. This suffices also for the block powers,
the possible inspection weights, length and event prices
and all coordinate choices in (1)–(3). In fact all block
degrees and covers have fixed polynomial bounds in $y$,
$S_N^{3/2}=o(y)$ and the level count is at most $C(1+y)$.
The difference therefore fits any required negative power
of $M$ with the indicated prices. The comparison is between
the coefficients of the labelled series. On the surviving
pure series we can now use their own larger radii.

Down to the cut the series using a translated list are exactly
those for that list alone on the unmarked background. To check
this identity set the other variables to zero. A connected
array bearing any additional label was precisely one of the
deleted terms. On the other side, all block and inspection
increments are those computed with every translated label
zero, with the selected-block deletion still imposed. They
have the size and charged-radius bounds of Cuts §2. Below
the cut all interactions use the original common integration.
In particular no two probabilities or vacuum denominators
have been multiplied.

## 3. An odd list in a paired reading

Use the final paired radii of Probes (7) for a translated
list and the event radii of Odd §2. For (3) use the decrease
by $1/(1+n)$ and lengths zero. In (1) take lengths zero
and no events. The following argument is on a single such
list at a time. If $n',q'$ are its pair and event counts
in the given reading, scalar restoration costs at most
$\exp(C(n'+q'))$. At a level $l$ from the first $l_*$
reached downwards with $H_{l_*}\ge y^2$ through $r_0$,
the sum of costs of nonscalar increments is at most

$$
       B_l=C(1+n'+q')R^\theta H_l^{-3+\varepsilon} .               \tag{4}
$$

These are Odd (4) and Probes §4, using the actual length radii
of Weights (5)–(6), with no other label in the series. In
particular the bound holds for the pure input prior to taking
any translation average. In (1) the scalar restorations are
bounded by a constant.

Suppose this list has odd pair count in this reading. Its
total charge is two modulo four and it cannot give only
numbers. For exactly one remaining nonscalar entry at
$r_0$ use the homogeneous linear decomposition in Odd §2.
At $l_*$ the total cost of the linear part, including earlier
numerical factors, is at most $C\exp(C(n'+q'))$. The input
creating a new linear part at $r_0\le l<l_*$ costs at most

$$
        C\exp(C(n'+q'))\,p'_l B_{l+1}^2                            \tag{5}
$$

over all anchors. This includes the case of one scalar
extraction and one independently continuing increment.
For connected outputs apply Products (7) to one distinguished
total and one further hit bounded by the total (4). Higher
powers sum geometrically. A product involving a newly
extracted scalar is bounded by the same two powers, and
the earlier scalar series by its exponential norm.
The fixed product $p'_l$ of step polynomials is used only
at this creation step. The remaining one-input propagation
cannot extract a number. Thus (5) is followed by a linear
interval with no other marks until $r_0$.

We give the averaging argument for this interval, where using
a complete unweighted orbit in every region could lose the
separation of §2. Denote the smooth translation weight of this
one list by $f$. Split the translations at the creation level
$l$ into residues $u_0$ modulo $H_l$, retaining the specified
first-step residue. For $u_0$ fixed, a shift by $H_l z$ fine
sites translates the created array by $z$ sites at $l$.
This is the covariance in Odd §2, including the event seeds,
positions, parent rule, first time with one remaining entry
and all prior pure scalar factors. Complete pairs have trivial
spin transition. The **pure** array for this identity is
defined on the entire orbit by the individual transfer.
An extension of a coupled integral off its support is not
being made.

Fix one anchor $x$ of that numerical array in site units at
$l$. Transport its coefficient and all its relative arguments
to the new anchor $x'=x+z$. The weight of this translate is

$$
       f(a u_0+a_l z)=
                  f(a_l x'+a u_0-a_l x).
$$

Thus the sum on $z$ is a translated numerical column tested
on a single profile at the new anchor. The derivatives of
that profile in the norms of Columns §1 are uniformly bounded
under the shift. One physical derivative suffices at the lowest
weight. There is no displacement price for $a u_0-a_l x$,
since it is a translation of the **test**, not an argument
appended to the support. Concretely at its start attach the
value of this profile at the anchor to each translate of the
array. Its norm before evaluation is at most the numerical
norm times the profile bound, and its only Taylor reading
through weight three is the constant one. This construction
also works for an exceptional coefficient in the value norm.

Apply Force (5) with $w=3$ from $l$ to $r_0$. Its proof uses
the numerical column with matrices of Amplitudes (2),(4)
and the zero-reading complement of Columns (3). The latter
only uses the one profile derivative just specified. It
needs neither a factorization of the original input into
two rows nor regularity in its relative offsets. The cost
per output anchor is $C_\delta e^{C_\delta y^\delta}M_{r_0,l}$
times the input at one anchor. Sum these estimates over the
original anchors $x$ and the at most $H_l^4$ residues, and
divide by $V_N$. The multiplier on the preceding **total**
input bound is at most

$$
 C_\delta e^{C_\delta y^\delta}
       \frac{H_l^4}{V_N}(d/a_{r_0})^4 M_{r_0,l}
       = C_\delta e^{C_\delta y^\delta}M_{r_0,l}^{-3}.              \tag{6}
$$

The output can retain the cover reserve on the last step
by Columns §2, paying at most one endpoint scale polynomial.
The same estimate with a bounded multiplier applies if
$l=r_0$.

Since $H_{l_*}\le y^2 L_N$ and
$H_l^3 B_{l+1}^2\le C L_N^3(1+n'+q')^2
 R^{2\theta}H_{l+1}^{-3+2\varepsilon}$, the sum of (5)–(6)
and the initial linear part has averaged total cost at most

$$
       C_\delta H_{r_0}^{-3}
                \exp\{C_\delta y^\delta+C(n'+q')\}.               \tag{7}
$$

This is a bound on the **averaged signed array** of the
one-entry part. A norm before that average is not asserted.

## 4. Restoring several lists

Here is a coefficient argument justifying simultaneous use
of (7). On the input to the remaining integration at $r_0$
give the increments of each translated list an additional
commuting variable counting their occurrences. Do not include
the pure scalar exponential in this count. This operation
takes place before forming the remaining products, including
the allowed exceptional packings. Split an odd list according
as its count is one or at least two. Zero cannot supply the
full coefficient. For an even list no split is needed.

For count at least two use radius $y^{-C_1}/B_{r_0}$ on
the counting variable, where $C_1$ is a sufficiently large
fixed constant. It exceeds one eventually and leaves input
cost at most $y^{-C_1}$. Selecting the indicated counts costs
at most $y^{2C_1}B_{r_0}^2$, bounded by
$C H_{r_0}^{-3}$ by (4). The estimate applies with scalar
restoration at its original cost. The even lists use radius
one and (4). These bounds are uniform before averaging
and the normalized translation counts cost only fixed
constants.

For exactly one occurrence, take the coefficient of degree
one in its counting variable, including the full prescribed
pair and event labels of that list. The resulting operation
below the cut is linear in its single input multiplied by
the prior scalar coefficient. With several one-entry lists
it is multilinear. All other arguments are independent of
their translations by §2. Consequently the sums with the
product profiles can be made separately **inside this map**.
They give exactly the inputs estimated in (7). This argument
does not require the product of two entries with intersecting
supports to be allowed in a packing. The multiplication law
with its exclusions is part of the fixed multilinear map.
One may use one square-zero marker for each averaged input
and scale its total norm to $y^{-C_1}$, paying (7) times
$y^{C_1}$ on extraction. All statements follow first on
finite truncations and then from the absolute bounds at the
specified radii.

Continue the ordinary small total sums through $t$ with Flags
(2) as in Cuts. In (1) keep its block radii, failure prices
and selected gains. On a step inserting further blocks the
same small incoming estimate of Cuts §2 applies. In (2)–(3)
insert the $k$ pairs at $s$ by Gauge §2, at cost at most
$\exp(C(1+k)\log y)$ upon extraction. The smallness above
$s$ can be made $y^{-6}$ by the choice of $C_1$.
All unmarked restoration and the output evaluation cost
a fixed constant at $t,d$.

Each original odd list has odd pair count in exactly one
of the complementary factors. Extra such counts may be
discarded. Undoing the coordinate and event radii and taking
square roots gives the prices of Probes (2), including the
factor $2^n$ for assignments inside the per-coordinate
constants. The factor per event fits the second seed reserve.
Use $\delta=1/100$ in (1) and $\delta=1/10$ in (2)–(3).
The factors $m_{r_0}^{3o/2}$ and fixed powers of $y$ fit
the displayed exponentials by Steps (3). This proves all
three estimates. The projected version of (1) follows by
Cuts §3. On short displacements these reorderings do not
contract with any translated list. The long tail there
permits all the crude missing powers.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
