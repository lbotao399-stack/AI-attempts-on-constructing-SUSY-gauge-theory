# Growing lists of centered coordinates beside the fully subtracted pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the order of Proposition 118.6 and Lemma 118.7 on
pp. 954–955, with the real adjoint sampling, retained
columns and startup of the following proofs. We keep
their hypotheses and allow the same finite lists of
requirements before the common choices of ratios and
plateaus.

* [Amplitudes (1)–(3)](overlap_coincident_marks_amplitudes_dec26.md)
  **b5259b2528e7d2dc58d7c881d8e7f6a835636a36**.
* [Squares (1)–(10)](overlap_coincident_marks_squares_dec26.md)
  **31f226116b807d4c9c47e16294f860d50a0b0911**.
* [Dimension bound §4](overlap_coincident_marks_squares_review_dec26.md)
  **940e4524f7df0987cdc188d65fbf3195891d4478**.
* [Variation (1)–(6)](overlap_coincident_marks_variation_dec26.md)
  **160edd862a88a456cf51389ea0c8aa5386b84e91**.
* [Paired §§1–4](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Retained (1)–(8)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Growing groups (1)–(3)](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Local §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Sites §§1, 2, 5](overlap_division_sites_dec24.md)
  **7f037e7b00c8360ffa27dfb527c7d95d375278cd**.
* [Words (1)–(5)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Common §§1–2](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Marks §§2–3](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Products §§2–4](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits (1)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Graph (1)–(4)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.

## 1. Statement with event probes

Use the original massless SU(2) adjoint Majorana overlap
on the common fit, periodic links, spin antiperiodic on
all axes and trivial center background. At fixed period
$d$ and retained level $t$ use $a=a_N$, $M=a_0/a$,
$y=x_N=x+(11/(3\pi^2))\log M$ and $b_N,S_N$ of Step.
Keep the entire history in $d\mu$, all original components
and the one vacuum denominator $\mathcal Z$ of Retained.
Use the actual complete output of $B_t$ with its Hilbert
coefficient norm. Write $T_{U;I,t}$ for this vector with
the following insertions ahead of the output, in order.

* $U$ is empty, one normalized microscopic current or
  the **full** two-current coefficient of Variation (2).
  Write $j_U=0,1,2$ respectively. Use the numerical
  bounds of Amplitudes (3) and the bounded empty-output
  reading of the prescribed pair in Variation §4.
  There is no separation test on the current profiles.
* $I$ consists of $n$ specified original centered
  coordinates of Words, without scaling, at sites $v_i$.
  Use the source order and seam signs of Retained.

Include $q$ event probes as in Retained §2, merging
any duplicate demands on a single seed. Their joint
event is $\mathcal B$. Require at most $C_* y^{1/5}$
groups, each of at most $C_*$ probes, counting both
coordinates and events, for a fixed $C_*$. Different
groups have minimum periodic distance at least
$H=\lceil\sqrt y\rceil$ in fine units. A bounded
original list at arbitrary positions can instead be
kept separately, at distance at least $H$ from all
these groups. Include it in $n$. Give its members and
events length zero. For each other coordinate use
$0\le l_i\le N-t$ subject to
$$
 \begin{split}
       M_{N-l_i,N}&\le R=\lceil y^{1/32}\rceil ,
        \qquad M_{s,N}=a_s/a,\\
       d(v_i,v_k)&\ge K b_N M_{N-l_i,N}
           \quad(l_i>0,\ k\ne i\ \text{among all probes}),
 \end{split}                                                       \tag{1}
$$
with $K=C(1+\log L_N)$ of Retained (4), where $L_N$
is the last ratio. No restriction in (1) involves the
summed sites of $U$.

With $\varepsilon=10^{-9}$, $\lambda=3-\varepsilon$,
$\theta=3-2\varepsilon$ as in Sites, for every $\delta>0$
the following holds at sufficiently large depth:
$$
 \boxed{\displaystyle
 \frac1{\mathcal Z}\int\mathbf1_{\mathcal B}
                       \|T_{U;I,t}\|\,d\mu
  \le C_\delta M^{j_U/2}\exp(C_\delta y^\delta-q S_N^{3/2})
      \prod_{\substack{i\in I\\\mathrm{coordinates}}}
              C y^{\varepsilon/2} M_{N-l_i,N}^{-\theta/2}.}         \tag{2}
$$
Constants may depend on $d,t,C_*$ and the fixed profile
bounds. The constant per coordinate is independent of
the probe count. With no events and arbitrary positions,
$n\le C_* (1+y^{1/5})$, we also have
$$
 \frac1{\mathcal Z}\int \|T_{U;I,t}\|\,d\mu
 \le C_\delta M^{j_U/2}
    \exp\{C_\delta y^\delta+C(1+n)\log(2+n+y)\}.                    \tag{3}
$$
In particular the factors in (2) are available after
taking absolute values on the full retained history.
For $U$ empty, the factor $\exp(C_\delta y^\delta)$
can be omitted.

## 2. Extending the positive readings

Append to $B_t$ one complete line per member $i$ of
$I$. Use its prescribed coordinate for the first row,
its partner for the second, both multiplied by
$\sqrt{r_i}$ with $r_i>0$. In particular, two individual
requests in a single spin pair still have separate lines.
They can be proportional or even identical. The vector
on the original output with $I$ inserted is obtained
by selecting the first slot on every new line and no
second slots, dividing by
$\prod_{i\in I\ {\rm coordinates}}\sqrt{r_i}$ and
permuting with the prescribed sign. This selection is
a contraction before division in the Hilbert norm.

Apply Squares to this enlarged output. Its vector
inequalities hold with constants independent of $n$.
Indeed (2) of Squares has no dimension factor. For
(4) there use Dimension bound §4, which gives $2\sqrt6$
by conjugating exterior multiplication by the complete
pair contractions. Equations (5)–(10) of Squares use
only this constant and numerical inequalities. In
particular the estimates of $T_U$ for this output need
only the following **linear** readings or their
nonnegative sums at the fixed links:
$$
         p,\qquad P(f),\qquad A,\qquad A_B                          \tag{4}
$$
of Squares (1), (6), (8). The rows $f$ include both
summed rows and individual rows in the bounds on the
bilinear. The centerings in $A,A_B$ will be fixed
numbers independent of all appended lines.

Each expression in (4) is multi-affine in the $r_i$.
A complete-line evaluation either uses both slots or
neither, and the signed combinations in (4) are linear
in such evaluations, with real parts allowed.
All coefficients are nonnegative **before integration**.
In fact, to read the coefficient of a subset $J$
put $r_i=u$ on $J$ and zero on its complement, divide
by $u^{|J|}$ and let $u$ increase to infinity. The
expression was nonnegative at every $u\ge0$ by
Squares, including on the ranks with $p=0$. The limit
is precisely that coefficient. This also proves the
assertion with each selected color changed independently.
The coefficient does not depend on the colors of the
other lines.

Consequently in a positive upper bound we may sum
the coefficient over all three adjoint colors for each
$i\in J$. This inserts exactly one $F_i$ of Sites §1
for each such $i$. Using the second spin row first
gives the same $F_i$ since taking the partner twice
gives the negative of the original row. These even
insertions commute through all other complete pairs.
The resulting upper bound uses the **one** polynomial
in square-zero labels for the $F_i$, summed over subsets
with radii $r_i$. In particular a label is never replaced
by three simultaneous pairs of radius $r_i$. That
replacement would interfere with the isolation in (1).
Only the complete-line functional on $B_t$ itself now
acts at the end of the signed estimate. Its norm is
$2^{3V_t}$ for the fixed site count $V_t$.

## 3. Pure physical insertions in the signed estimates

To estimate (4), scale a summed current row by
$M^{-1/2}$ and a summed site bilinear by $M^{-1}$.
These factors are used only in the bounds and will
be undone in §6. Use the list in Variation §2, with
count $q'$ equal to the number of summed current rows
plus twice the number of summed bilinears. We need
$q'\le4$. The signed sums include, in particular,
summed complete pairs with the absolute site weights
of the bilinear. We do not scale individual coordinates
in those sums a second time. Use distinct nilpotent
labels for the physical factors with the actual parity
and permutation convention of Variation. Keep the
probes of §2 separate from this list.

Put $H_s=M_{s,N}$ and $m_s=M_{0,s}$, so $H_s m_s=M$.
For any sublist containing physical labels alone
and of positive count $q'$, bound the connected
entries in the exponent, including the scalar at its
step of extraction, in the supremum per anchor.
For a fixed $\nu=1/10$ we have the bound
$$
      C_\delta\exp(C_\delta y^\delta)
                         M^{-q'}H_s^{q'/2+\nu}.                     \tag{5}
$$
Indeed by Amplitudes (3) after scaling, the starting
numerical costs of each label carry $M^{-q'}$ with
the indicated exponential, for every $\delta>0$.
The finite stencils, slot weights, derivatives, and
the first-step good and failed costs of Marks §2
require at most a polynomial in $y$ times fixed
products of scale polynomials of Step (4). In
particular they fit the exponential with a smaller
input exponent. This holds for the actual bounded
site weights in the evaluated array norm, including
when taking their absolute values.

Use the units $M^{-q'}H_s^{q'/2}$ first. At each
ordinary linear step, including the child count, the
powers of $L=L_{s+1}$ after changing these units are
$$
 \begin{array}{c|rrrr}
              q'&1&2&3&4\\ \hline
      4-7/2-q'/2\quad(\text{odd})&0&&-1&\\
      4-3-q'/2\quad(\text{even})&&0&&-1 .
 \end{array}
$$
This is Local §2 with the scalar extraction there.
Require its pre-ratio constant $C_j\le L^{\nu/8}$
at $j=J_{s+1}$, permitted by Retained §2. Thus
one linear interval costs at most $H_s^{\nu/8}$
for a term ending at $s$. At a nonlinear vertex
the product of the incoming units is at most the
outgoing unit, and Products (7) uses only fixed
powers of the local scale polynomial. As in
Variation §2, at most four leaves give at most
three nonlinear vertices and seven linear intervals.
The choices of their levels cost at most a fixed
power of $1+N\le C(1+y)$. This proves (5), using
the arbitrary smaller exponents on the input and
the fixed products of Step (4). In particular no
factor $\exp(C_\delta y^\delta)$ has been applied
once per step.

At $t$, all positive counts in (5) cost at most
$C_\delta\exp(C_\delta y^\delta)$ after summing
the fixed number of roots. Also, at **all** levels,
the sum of these nonscalar entries hitting a given
site, in the cost with cover exponent one instead
of two, is at most $M^{-1/3}$ eventually. Indeed
$$
       M^{-q'}H_s^{q'/2+\nu}\le M^{-q'/2+\nu}
                  \le M^{-2/5}
$$
and the change from anchors to a hit costs
$C(1+b_N)^4$ after cover summation by Marks §3.
Use (5) with some $\delta<1$ here.

Odd counts have no scalar. For $q'=4$, summing
the scalar costs over every step and the
$(d/a_0)^4m_s^4$ roots costs at most
$$
 C_\delta\exp(C_\delta y^\delta)
 \sum_{\substack{t\le s<N\\\mathrm{levels}}} H_s^{-2+\nu}
                       \le C'_\delta\exp(C'_\delta y^\delta).
                                                                    \tag{6}
$$
For $q'=2$ the same argument would leave an
extra $M^2$. Instead subtract on every pure
count-two sublist its own empty-output reading
$m$ of Variation §1 with the same scaling. This
is a scalar in the exponent. In the pure word
the difference between that number and the
accumulated scalar above $t$, in absolute value,
is bounded by $C_\delta\exp(C_\delta y^\delta)$.
As in Variation §2, integrate the sublist alone
with empty output. Its accumulated scalar multiplies
the unmarked integral $\mathcal Z$, no proper
sublist has a scalar, and all other terms have
the bound by (5) at $t$ and Limits (1). A charge
two sublist has both scalars zero by Words (5)
and Variation §2. The coefficient without any
probe is unchanged on introducing probes, since
it is recovered by setting their labels to zero.
The subtracted scalars commute through every
integration. All nonscalar and higher connected
entries, including those containing probes, are
therefore the same as without the subtraction.
This proves the required pure scalar estimate in
the presence of the other variables.

## 4. Pure probes and entries with both kinds of labels

Use radii $y^{-\varepsilon}$ for the new coordinate
pairs and $y^{-\varepsilon}\exp(2 S_N^{3/2})$ for
the events, called the initial radii. The final
radii increase the former to
$$
                  r_i=y^{-\varepsilon} M_{N-l_i,N}^{\theta}.        \tag{7}
$$
For (3) decrease all the coordinate radii by
$1/(1+n)$ throughout and set all lengths to zero.
A probe entry can carry any nonempty subset of these
labels. We use absolute sums with the products of
their radii and the original nilpotent multiplication.
On the physical labels use unit radii on the scaled
inputs of §3.

**Probes alone.** Use Retained (5) with the growing
lengths at each successive step, and with the final
radii on the extracted scalar at that step. The
only change from Growing groups §1 is the parent
bound for this choice of $H$ and count. When
$H_s<cH$ with $c$ sufficiently small, at most
one separated group has a descendant at a given
parent. The bounded original list costs at most a
constant more. For $H_s\ge cH$ the per-parent
sum for the additional groups, apart from the
factor $y^{-4\varepsilon/5}$ of Retained (5), is
bounded by
$$
            C y^{1/5} R^\theta(cH)^{-\lambda}.
$$
This tends to zero since
$1/5+\theta/32-\lambda/2<0$. Summation from
parents to a hit at exponent one still costs at
most $C(1+b_N)^4$. Thus all the steps of Retained
(3)–(6) apply with hit at most
$y^{-\varepsilon/2}$ for large $N$. At each
step only one event per assigned probe is used,
with the flag or smooth noise majorant and
unchanged tests of Retained §2. For (3) the
decreased radii suffice by summing directly
over all $n$ labels. If a coordinate repeats,
the requested centered word vanishes. Otherwise
the number at a site is bounded by the local
exterior dimension. Only products with nonzero
raw lists need be included in the estimates.

In particular at the initial radii held fixed
for **all** steps, the pure probe costs summed
over anchors and all nonempty subsets at each
step are at most $C(n+q)$. This follows by
summing over one distinguished label, with no
loss for repeated counts of a subset. At the
radii of (7) the sum of the scalar costs over
all steps plus the remaining increments at $t$
is at most $C(n+q)$, since the factors are
bounded by $H_s^{\theta-\lambda}$ in Retained
(5) at extraction or at $t$. The geometric sum
uses $\theta-\lambda=-\varepsilon$. These
arguments also apply with physical labels set
to zero in the full calculation.

**Both kinds.** Use first just the initial radii
at every step. Let $W_s$ be the total cost with
cover exponent two of all connected entries having
a physical and a probe label, summing all their
anchors **once** and including scalars newly
extracted on the step to $s$. Only the nonscalar
part is propagated. We claim
$$
                            W_s\le M^{-1/4}.                        \tag{8}
$$
Use the following estimates in the tree sums.
Write $p_s$ for scale polynomials as in Step (4),
allowing their fixed products. The supremum of
these specified costs over $t\le s<N$ is at most
$C_\eta y^\eta$ for **every** $\eta>0$. For
one additive entry on a step, distinguish an
incident input and use its total sum over anchors.
By Marks §3 the shares over output anchors sum to
one. Other marked inputs use the hit bound, with
one cover unit spent as there. Counting all possible
distinguished inputs cancels one factor from the
exponential divisor. The bound with $k$ further
marked inputs is the distinguished cost times
$p_s^{k+1}$ and their hit bounds, as in Retained
(3). This applies also with odd physical labels,
since the combined tags and fields are even,
the argument is the absolute tree sum of Marks (1),
and all profile tests have already been evaluated.
For the one-input linear term use Local (4),
at either parity and without child count.

Assume (8) at $s+1$. The combined hit of all
marked inputs is at most
$$
       B=y^{-\varepsilon/2}+M^{-1/3}+M^{-1/4}.
$$
For a term with a mixed input, distinguish one
of those inputs. With only that input the cost
is at most $W_{s+1}/4$. For at least one more
it is at most
$$
            W_{s+1}\,p_s\sum_{k\ge1}(p_s B)^k
                    \le W_{s+1}/4
$$
for sufficiently large depth, by Step (4).
If there is no mixed input we need both a pure
probe input and a pure physical input. Distinguish
one of the former and use one of the latter at its
hit $M^{-1/3}$. There are at most $k$ choices
among $k$ remaining vertices. Hence the forcing
is bounded by
$$
       C(n+q)M^{-1/3}p_s^2
                  \sum_{k\ge1} k(p_sB)^{k-1}\le M^{-3/10}.         \tag{9}
$$
These estimates apply to the two expansions and
the restoration of exclusions, by rooting at the
specified input also when it occurs on the excluded
side. In particular there is no factor $n+q$
multiplying an old mixed cost.

For the raw step the probe estimate is exactly the
one above from Retained §2. The physical entries
have their $M^{-q'}$ and the bound of §3 at $N$.
The raw letters are on the same third list, with
repeated coordinates zero in a nonzero ordered
expansion, by Sites §2 and Marks §2. On a failed
stencil keep the assignments until the gains are
taken. At an assigned bad site there are at most
four physical row occurrences per admissible root,
and the number of possible roots within the fixed
stencil is bounded. Their changes of value cost
at most $C(1+y)^C$ per such site, paid by a
fraction of the gain $\exp(-c'_j S_N^2)$ there.
In the same estimate reserve a fraction for the
event price $\exp(2S_N^{3/2})$ on an assigned
flag or noise chord, by Step (3). If a tested
seed supplies a physical failure too, distinguish
the tested seed in the total sum, then attach
the physical stencil with its numerical weight.
The sum over the bounded possible roots has the
same $M^{-1/3}$ upper bound, including the
polynomial costs. More explicitly, with several
seeds in an assigned set one may choose the
attachment site in that set, losing at most
the size of the set per physical occurrence,
absorbed by the remaining per-seed gain. The
same reasoning applies when a physical attachment
and a pair meet a common packing entry. Thus
the combined attachments at the start satisfy
the forcing bound (9) as well. All other
attachments use the rooted estimate, with
hard protectors held fixed. This gives
$W_{N-1}\le C M^{-3/10}$. Equation (8) now
follows from the recursion.

Finally on any mixed entry, including any extracted
scalar, the change of initial to final radii costs at
most
$$
      R^{\theta n}\le \exp(C(1+y^{1/5})\log(2+y)).
$$
Since $\log M=(3\pi^2/11)(y-x)$, the sum of all
these mixed costs at the final radii over at most
$C(1+y)$ steps is at most $M^{-1/5}$ eventually.
This change is made only on the already estimated
coefficients. In particular (1) was never used to
separate a probe from a physical occurrence.

## 5. Signed coefficients after restoration

Apply the complete-line functional of §2 at the
fixed output $t$. For a positive reading (4) first
replace the joint event indicator by the product
of the nonnegative tests of Retained §2 dominating
it. Use this product also in both factors of each
Cauchy–Schwarz bound. Take the color sums of §2
with the actual radii (7). The full color-summed
expression, integrated in vacuum units, is now a
signed calculation. Take the coefficient of every
event label and sum over all subsets of coordinate
labels. The estimates in §4 bound this operation by
the absolute sums there divided by
$$
              (y^{-\varepsilon}\exp(2S_N^{3/2}))^q .
$$
Do not divide by the coordinate radii yet.

In fact at $t$ the unmarked scalar and absolute
sums with the original normalization have the fixed
bound of Retained §4. The pure probe increments and
scalars increase it by at most $\exp(C(n+q))$ by
§4. Entries carrying physical labels can occur at
most four times in a product, even in the restored
exponential, since every such occurrence uses a
nonempty physical subset. The same bound on the
number applies when some of the occurrences are
packing entries. Use (5)–(6), the count-two
subtraction and the final mixed estimate on
these at most four factors. For the resulting
word, summed on the coordinate labels and
extracted on the event labels as above, the
bound in absolute value is
$$
             C_\delta
             \exp(C_\delta y^\delta+Cn-q S_N^{3/2}).               \tag{10}
$$
Here $C+\varepsilon\log y\le S_N^{3/2}$ eventually,
and we used the estimates at smaller exponents on
the fixed number of physical factors. With no
physical labels omit the term $C_\delta y^\delta$.
The decreased radii for (3) give the same result
without events.

To check exactly which signed words occur in
(10), use the scaled physical inputs of §3.
For $p$ there are no such inputs. For $P(f)$
on a summed current the two physical rows have
the same chirality and no count-two subtraction.
For $A$ on opposite currents use the unconditional
means of the two scaled pairs $fg,fg'$ as in
Variation §3. The partner means are their conjugates
with the signs of Squares §3. All four count-two
subtractions in its four-letter calculation are
therefore exactly those of §3 above. In particular
there is no product of two unsubtracted means.

For a summed neutral bilinear $B$ use its scaled
site weights and $c=m(B)$ in Squares (8). The first
term there uses the two scaled bilinears with their
separate means subtracted. The other terms use
the two same-chirality bilinears with absolute
scaled weights and their complete signs. Each of
these has a vanishing mean. Summing their two
colors independently gives the double sum there.
The two single sums
$$
    \sum_{\substack{i\\\mathrm{sites,\ colors}}}
                |b_i|P(f_i),\qquad
    \sum_{\substack{i\\\mathrm{sites,\ colors}}}
                |b_i|P(g_i)
$$
in the notation of Squares (8) use one such
bilinear each. This applies also when both
chiralities agree. Positivity for the probe
color enlargement is used on $A_B$ as a whole
before estimating its terms. In particular we
do not replace the first term in Squares (8)
by its absolute value under the history integral.

## 6. Extracting individual coordinates

For the enlarged output of §2 take the norm on
the full coefficient vector first. For a single
scaled current use the first line of Squares (2)
and integrate by Cauchy–Schwarz with (10) on
$p,P(f)$. For two scaled currents of the same
chirality use Squares (2), (5) with (10) on
the two single $P$ readings. For opposite
chiralities use Squares (7) on the centered
pair with (10) on $p,A$. For the centered
scaled bilinear use Squares (9) with (10)
on $p,A_B$ and the two single sums in §5,
using $2\sqrt{uv}\le u+v$ on their individual
nonnegative terms. For equal chiralities only
the latter bounds are needed. These operations
give (10) for the integrated norm in each case.
The means here are the empty-output means,
independent of the appended rows and of all
event probes.

Undoing the physical scaling costs $M^{1/2}$
for one current and $M$ for two currents or
the bilinear. By Variation §4, adding the
centered terms with their original coefficients
leaves just the bounded mean of the prescribed
two-current coefficient times $T$. This term
is covered by the unmarked bound. The identity
holds also on the enlarged output because all
original scalar corrections act by multiplication
and the centered words are ordered before the
output. No part of the gauge-dependent clover
correction of Graph (4) has been estimated as
an independent scalar.

Finally the selection of §2 costs
$$
       \prod_{\substack{i\in I\\\mathrm{coordinates}}}
             r_i^{-1/2}
       =\prod_{\substack{i\in I\\\mathrm{coordinates}}}
               y^{\varepsilon/2} M_{N-l_i,N}^{-\theta/2}.
$$
This proves (2). The decreased radii cost also
$(1+n)^{n/2}$ in (3), which gives the stated
exponent. The argument requires no lower bound
on a single gauge-field vacuum coefficient and
does not remove any compulsory letters. It
estimates the full pair with centered coordinates.
A derivative of an individual bare clover, or
a new contact from an uncentered letter, must
still be treated at its actual incident site.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
