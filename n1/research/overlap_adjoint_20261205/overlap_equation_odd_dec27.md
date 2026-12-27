# An odd number of microscopic coordinates in a translated list

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **3d8c32204ee840a776acbda52310da3ed6335503**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Retained (1)–(8)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Probes (1)–(10)](overlap_coincident_marks_probes_dec26.md)
  **2d4b951246160c7775e13452f5ff34a7405d85ea**.
* [Pairs (1)–(2)](overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Force (4)–(6)](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Amplitudes (1)–(4)](overlap_coincident_marks_amplitudes_dec26.md)
  **b5259b2528e7d2dc58d7c881d8e7f6a835636a36**.
* [Columns (2)–(5)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Charge §3](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Products (7)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Passage (2)–(6)](overlap_coincident_marks_passage_dec26.md)
  **07ba6c3577f121e5e19d18a2696a878d1976f1ef**.
* [Suffix (5), §4](overlap_equation_suffix_dec27.md)
  **5fa8743df1527e46395b40f01ea808a230f12692**.
* [Bonds §§2–5](overlap_division_bonds_dec24.md)
  **0157b76ac8630424d3350289350ca878c2e59a84**.
* [Moving §§2–3](overlap_division_moving_dec24.md)
  **b5982635eb9b6684ffd25ef458cc7a617da4b343**.
* [Groups §§2–3](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Paths §§1–2](overlap_microscopic_marks_paths_dec26.md)
  **81a2c532adc7f1fc7f9876c390b4c3911c732cd9**.
* [Source §4](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.


## 1. A charge which cannot be extracted as a number

Use the period $d$, observing level $t$, spacing
$a=a_N$, factors $M_{i,l}=a_i/a_l$, $M=M_{0,N}$
and $H_l=M_{l,N}$ of Force. Keep
$y=x_N=x+(11/(3\pi^2))\log M$,
$S_N=\exp((\log\log y)^2)$.
In Probes §1 take the physical list empty.
Keep $n$ original centered coordinates $I$ in
their given order and $q$ events $\mathcal B$,
with the groups, separations and lengths $l_i$
of Probes (1). In particular
$n+q\le C(1+y^{1/5})$, $M_{N-l_i,N}\le R$
with $R=\lceil y^{1/32}\rceil$. Write
$\varepsilon=10^{-9}$ and $\theta=3-2\varepsilon$.
Use the full output $T_{I,t}$ of Retained (1)
on the auxiliary column, the gauge and history
measure $d\mu$ and the vacuum $\mathcal Z$.
No Pfaffian is divided out.

For **odd** $n$, translate the whole configuration
by $u$ in the fine lattice, including the events.
Write $I+u,\mathcal B+u$ for those translates.
Use a residue class permitting the corresponding
first-step bonds, i.e. translations by multiples
of $L_N=a_{N-1}/a_N$ in each direction relative
to an allowed placement. The following estimate
uses any subset of those translates. Put $V_N=(d/a)^4$,
the number of fine sites. For each $\delta>0$,
$$
 \boxed{\displaystyle
 \frac1{V_N\mathcal Z}
    \sum_{\substack{u\\\mathrm{translations}}}
       \int\mathbf1_{\mathcal B+u}\|T_{I+u,t}\|\,d\mu
 \le C_\delta M^{-3/2}
      e^{C_\delta y^\delta-qS_N^{3/2}}
      \prod_{\substack{i\in I\\\mathrm{coordinates}}}
                 C y^{\varepsilon/2}M_{N-l_i,N}^{-\theta/2}.}      \tag{1}
$$
The normalization uses the full $V_N$ also
on a subset. One can sum the $L_N^4$ residues
when the list is allowed on every translate,
using Step (3). With no events and arbitrary
relative positions and the same bound on $n$,
the right side can be taken to be
$$
         C_\delta M^{-3/2}
           \exp\{C_\delta y^\delta+C(1+n)\log(2+n+y)\}.             \tag{2}
$$
We shall also use the pointwise-in-position
version for bounded odd $n$, with no events,
$$
       \mathcal Z^{-1}\int\|T_{I,t}\|\,d\mu
                         \le C_{t,d,n}M^{-3/2+10^{-6}}.                           \tag{3}
$$
No separation is needed in (2) or (3).

Use Pairs (1) and Cauchy–Schwarz in the
positive gauge law **and** the translations.
In either paired factor $P_t(A)$, $A\subset I$,
replace the fixed color of a complete microscopic
line by the sum over its three colors, using
nonnegativity at each history. Keep event
probes in both factors. The output line
evaluation is the fixed linear functional of
Retained §4. The source for a coordinate
in this factor supplies a complete pair of
one chirality, of charge two modulo four.
Exactly one factor has $|A|$ odd. In this
factor, by Charge §3 at every step, the
complete prescribed label set has charge
two. The event variables are neutral.
Consequently every nonzero term before the
final output evaluation still has at least
one nonscalar marked entry. This reasoning
concerns the marked **increments**, with
an extracted constant recorded at its own
step. It would be false for the numerical
value after evaluation of the exterior
output.

For (3) take all lengths zero in Retained
§§2–4. For odd $|A|$ the preceding argument
keeps at least one nonscalar at $t$. Its
sum costs $C H_t^{-3+\varepsilon}$ at the
initial radii by Retained (5), with the
remaining extracted scalars and final
entries bounded by a constant. The divisions by
the coordinate radii for fixed $n$ cost a
fixed power of $y$. The other factor uses
the ordinary bounded estimate. Since
$H_t=M/M_{0,t}$ this proves (3).

## 2. Sum over the translates before the last linear interval

We prove the stronger gain $C_\delta M^{-3}
\exp(C_\delta y^\delta)$ on the **odd paired
factor averaged over the orbit**, in addition
to the usual prices of Probes. Extend the
sum of the positive readings to the full
translation class first. Use the radii
$y^{-\varepsilon}\exp(2S_N^{3/2})$ for
events and
$y^{-\varepsilon}M_{N-l_i,N}^{\theta}$
as final coordinate radii, increasing them
as in Retained (5). For (2) keep zero lengths
and divide coordinate radii by $1+n$. Work
throughout with the actual numerical array
norms of Retained §2, including the cover
reserves. A coefficient bound at these radii
includes multiplication by the radii.

Fix a translate for the moment. Put $l_*$ at
the first level reached from $N$ with
$H_{l_*}\ge y^2$. For large cutoff $l_*>t$
and $H_{l_*}\le y^2 L_N$. All radii have then
reached their final values. By Probes §4
and Retained (5), for $t\le l\le l_*$ the
total nonscalar cost, summed over all nonempty
marked subsets and anchors, is bounded by
$$
           B_l=C(1+n+q)R^\theta H_l^{-3+\varepsilon}.             \tag{4}
$$
Indeed sum over a distinguished label as in
Probes. The absolute scalar restorations
over the entire history of extractions
cost at most $\exp(C(1+n+q))$. The same
bound includes the norm of the label
series at $l_*$. On this late interval
the first hit of another marked entry
can be bounded by its total cost, spending
one cover unit. The costs in (4) tend to
zero uniformly there, also after the
scale polynomials of one step allowed in
Retained (3).

Consider the expansion by marked entries,
with the unmarked background held fixed.
Each propagated entry carries its own
nonempty subset of the original labels.
On a step these subsets are combined by
disjoint union. A scalar can be extracted
and restored outside later transfers.
A subset cannot subsequently be divided.
For the requested full coefficient choose
the first level $l$ at or after the stop
$l_*$ on the way down with exactly one
remaining nonscalar entry, ignoring the
already extracted scalars. If more than one
remains at $t$, keep that term separately.
One can make this decomposition on the
labelled partition trees before taking
any absolute values. The singleton part
above $l$ may include arbitrarily many
earlier scalar restorations. After $l$
only the ordinary linearized transfer
on that entry occurs, with no possible
scalar by its charge. Equivalently separate
terms linear in the increments multiplying
the marked scalar exponential at each level.
The homogeneous contribution is the previous
linear part sent by the one-input map, and
the other terms use at least two incoming
nonscalar increments. This description includes
a scalar extracted from one of them and a
distinct one that continues alone.

At $l=l_*$ the norm of the initial linear
part is bounded by $C e^{C(1+n+q)}$. At
$t\le l<l_*$ the sum generating a new
linear part has bound
$$
       C e^{C(1+n+q)} p_l' B_{l+1}^2                               \tag{5}
$$
over all anchors. Here $p_l'$ is a fixed
product of Step scale polynomials, at most
$C_\eta y^\eta$ for each $\eta>0$.
For a connected forcing use Retained (3)
with one distinguished total sum and at
least one further hit, bounding both by
(4) and summing the geometric series in
the remaining hits. An extracted scalar
and a separately continuing part have a
product of the two one-input bounds, or
the corresponding larger connected sums.
Expanding newly extracted scalar factors
with their exponential divisors gives
the same bound. Earlier numerical factors
use their exponential bound only once,
since the labels are disjoint. The same
restoration at $t$ bounds its several-entry
exception by $C_{t,d} e^{C(1+n+q)}B_t^2$,
using the unmarked normalization and the
output estimate of Retained §4.

Now average each input to the remaining
linear interval over the full translation
class **as a signed array**. The sum is
translation covariant on the lattice of
level $l$. Indeed shifting by one site at
$l$ shifts all original coordinates by
$H_l$ sites and preserves this class.
The event windows and their assigned
seeds, parent placements, indicator
corrections and numerical extractions
shift together by Columns §3 and Marks.
The spin lifts of complete pairs cancel.
This works also for the new linear part
in (5), since its defining number of
remaining entries is invariant under the
shift. The averaged norm at any one
anchor is therefore at most the preceding
total bound divided by $(d/a_l)^4$.
To see this, sum the norms of the averaged
entries over the anchors, use the triangle
inequality, then use equality of the
per-anchor costs. The divisor $V_N$ in
(1) only reduces this estimate.

Apply Force (5) for numerical arrays at
weight three over $l$ through $t$. In
detail split the averaged input into the
physical numerical column of Columns (4)
and an array with zero constant reading.
The latter costs $C_j/L\le1/4$ per step
after taking out the scaling factor $L$,
including its regenerated reading and
column subtraction. Propagate each such
reading along the remaining interval with
Amplitudes (2), as in Force §3. The proof
on numerical data uses no profile derivatives.
Charge two prevents scalar losses throughout.
Summing over the fixed final roots, this
linear operation on the preceding total
bound costs at most
$$
     C_\delta e^{C_\delta y^\delta}
          \frac{(d/a_t)^4}{(d/a_l)^4}\,M_{t,l}
       = C_\delta e^{C_\delta y^\delta} M_{t,l}^{-3}.              \tag{6}
$$
This is where using a translated list is
important. The estimate asserts no exact
translation covariance of the final value
with fixed observing grid for a single
initial placement.

Since $M_{t,l}=H_t/H_l$, the first input
in (6) loses at most $(y^2 L_N)^3$ relative
to $H_t^{-3}$. The other inputs have
$$
      H_l^3 B_{l+1}^2
       \le C L_N^3 (1+n+q)^2 R^{2\theta}
                                   H_{l+1}^{-3+2\varepsilon}.
$$
This costs at most a fixed power of $1+y$
even summed over $1+N\le C(1+y)$ levels.
The several-entry term at $t$ is smaller
by (4). The integrated linear reading on
the unmarked background costs a constant
depending on $t,d$ by Retained §4. Thus
the odd paired integral at the specified
radii, averaged with divisor $V_N$, is
bounded by
$$
             C_\delta M^{-3}
                   e^{C_\delta y^\delta+C(1+n+q)} .
$$
Use Probes §4 without the extra gain on
the other paired factor. Undo the radii
and take the square root. A coordinate
occurs once, each event occurs twice,
and there are at most $2^n$ assignments.
Absorbing the fixed costs per event into
its exponential proves (1)–(2).


## 3. One residual coordinate beside an adjoint path

We record the passage consequence on the same
translated lists. Take one original coordinate
at a fixed displacement and one entry of an
adjoint transport $P$ with a monotone stretch
of length at least $h_c=\lceil y^{4/3}\rceil$
used once, not read by its remaining factors.
Use the lifts and length bounds of Passage §4.
Allow a fixed number of other windows, each of
radius at most $C\lceil\sqrt y\rceil$, translated
with the slot and the path. A multiplier of norm
at most one can depend in an arbitrary Borel way
on these windows and on the retained arguments.
A norm-one evaluation on the output can be chosen
separately for every translate. For the shift by
$u$ denote the resulting functional by $\Lambda_u$,
the path entry by $P_u$ and the coordinate by $i+u$.
Then
$$
 \boxed{\displaystyle
 \frac1{V_N\mathcal Z}\sum_{\substack{u\\\mathrm{translations}}}
       \left|\int P_u\,\Lambda_u(T_{i+u,t})\,d\mu\right|
         \le C M^{-3/2} \exp(-c\,y^{1/5}\log y).}                  \tag{7}
$$
In particular use one long suffix and the other
unchanged in the matrix of Source (4).
The argument permits a fixed positive multiple
of $h_c$ as the available length.

Here are the differentiated estimates. Use
$k$ separated bonds and $q$ events in the geometry
of Passage (2), with $k+q\le C_* y^{1/5}$.
Translate this whole geometry, preserving the
first-step residue. Write $\partial_{\rm list+u}$
for the ordered unit left derivatives at these
bonds, keeping the first output and draws fixed.
Summing over the translates with divisor $V_N$,
$$
 \begin{split}
  \frac1{V_N\mathcal Z}
     \sum_{\substack{u\\\mathrm{translations}}}
        \int\mathbf1_{\mathcal B+u}
              \|\partial_{\rm list+u}T_{i+u,t}\|\,d\mu
    \le C_\delta M^{-3/2}\exp(C_\delta y^\delta)
                     y^{-k/16}e^{-qS_N^{3/2}/2}.                  \tag{8}
 \end{split}
$$
On differentiating the state, a part of the
derivative partition supplies two new slots,
with the matrix of the differentiated overlap
as in Passage §2. Each internal fine contact
deletes two slots. The local replacement by
the truncated equation in Passage §3 either
leaves a row or deletes a pair. Thus, except
for operations involving an output column,
every resulting list is still odd, even on
a contact with the original slot.

If an operation hits an output slot, including
the differentiation of a column, factor out
$C_{t,d}a^{9/5}$ by Retained (7)–(8).
Estimate the remaining fixed-position terms
by Probes (3) for empty physical list, dropping
the event tests. The counts in Passage §2,
the summed derivatives in Bonds and the
truncated equation costs give at most
$$
       C a^{9/5}\exp(C(1+k+q)\log(2+k+q+y)).
$$
This is smaller than any fixed positive
multiple of the right side of (8) eventually,
since $9/5>3/2$ and
$qS_N^{3/2}+(1+k+q)\log(2+k+q+y)=o(y)$.
For nonlocal derivative parts or endpoints
outside the windows of Passage §3 use (2).
Indeed the absolute bounds for the summed
kernels in Bonds are translation-independent
functions of the relative offsets, with the
tail price $C^k e^{-c\lceil\sqrt y\rceil}$
of Passage (4). Sum in a common lift or use
the sums of these bounds over periodic copies.
At fixed relative offsets apply (2) before
summing the bounds. Their total cost is
$$
 C_\delta M^{-3/2}
     \exp\!\left(-c\sqrt y+C_\delta y^\delta+
                        C(1+k+q)\log(2+k+q+y)\right).
$$
Use $0<\delta<1/5$ for this term. In particular
the tail retained the power of $M$.

For the local terms use (1) at each fixed
selection of the relative offsets before their
sums. All the boxes, flag witnesses, free
inverse bounds and local contact operations
are common under the translation, with spin
signs of modulus one. If a test or direction
depends on the actual links take its pointwise
bound as in Passage. The gain for two separated
endpoints uses the maximal common length with
$K b_N M_{N-l,N}\le R/16$ of Passage, where
$b_N=\lceil(\log y)^2\rceil$ and $K$ is the
separation constant there. For a successful
bond the internal free color trace is zero.
The residual, failure and separated prices
are therefore the ones of Passage (5).
In particular with $\tau(y)$ the startup
bound there, the cost per derivative after
the common factor in (1) is at most
$$
 C_{t,d} y^{2\varepsilon}
    \big((16 K b_N L_N/R)^\theta+R^3\tau(y)
             + e^{-cR}+R^4 e^{-S_N^{3/2}}\big)
                            \le \tfrac12 y^{-1/16}.
$$
Use $\tau(y)\le C y^{-1/2}S_N$ and
$\theta/32-2\varepsilon>1/16$.
The one fixed slot costs $C y^{\varepsilon/2}$
outside these prices. This proves (8), with
(1) itself for no derivative.

Use the $\lceil y^{1/5}\rceil$ segments of
Passage §4. A fixed number of excluded balls
of radius $C\lceil\sqrt y\rceil$ removes at
most that order in path parameter by monotonicity.
The segments and their separations require
$o(y^{4/3})$ bonds. Choose them by relative
positions translated as a whole. For every
term in the successive replacements first
restore the chart probabilities as there,
then sum the positive bounds over the
translations using (8) once on the corresponding
list. The first-step residues allow the
same relative noise and flag witnesses.
The successful means, the geometric sum
of derivative coefficients and the failures
give the combined price
$$
    y^{-1/8}+C'_j y^{-1/16}
       + C'_j n_* e^{-S_N^{3/2}/2}\le y^{-1/32},
$$
with the selected bond count $n_*$ and
step constants $C'_j$ of Passage. All other
coefficients are held fixed on the selected
bonds. With $\delta=1/10$, multiplying these
prices proves (7).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
