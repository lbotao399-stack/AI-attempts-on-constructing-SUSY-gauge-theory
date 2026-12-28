# Reducing the positive bordered integral by one pair of measured lines

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **f5b865430936cec83de7e8aa935722ca0ab92374**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.
All quantifiers on the cutoff $N$ below, including uniform
bounds and limit superiors, use the selected common depth
sequence $N=N_j$ after the onset for that period in the
vacuum estimate. Use that same sequence for every
auxiliary resolution and every rank budget.

* [Four-axis vacuum §2 (9)](overlap_order_vacuum_dec26.md)
  **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
* [Division (2)–(4)](overlap_division_target_dec24.md)
  **6936a3f4221a396b3ca9ba879d862c113940fb99**.
* [Pin (1)–(9)](overlap_window_pin_dec28.md)
  **2086c159a64fd006823f4f9ff6baa161dc4a0755**.
* [Thread §§1–5](overlap_window_thread_dec28.md)
  **9dd6cd74c44df61fbc8a841018c1d9833b64a798**.
* [Borders (1)–(6)](overlap_window_borders_dec28.md)
  **abb3dd6279f794bf8fe8bf97120597322d28b53f**.
* [Four (1)–(4)](overlap_window_four_dec28.md)
  **839ce6f9d79c714bc84074e225c212b7f32f2648**.
* [Layers (1)–(3)](overlap_window_propagation_dec28.md)
  **cd02af70072da817d614abeb02d904c243aee2be**.
* [Plateau (1)](overlap_window_plateau_dec28.md)
  **4f9e816b1e0864bc6b1a4955998ab84e919fd760**.
* [Births (1)–(2)](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.
* [Endpoint (1)–(2)](overlap_window_endpoint_dec25.md)
  **9c8fe481bdc96be0648e7b814fb8fcbeb39fa02f**.
* [Birth §§1–2](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Linear (1)](overlap_division_linear_dec24.md)
  **46cb5a1bb46922831f48fca12c52cc5c390f9c41**.
* [Connected (1)–(3)](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [Tests §1](overlap_division_tests_dec24.md)
  **91e6fc7d795a6984db065e1c4855a78dffcd575b**.
* [Density §§1–2](overlap_mixed_density_dec25.md)
  **d9614d156fe8705e2ec60d5159c7d216ebeb1789**.
* [Short §§2,4–5](overlap_short_distance_dec25.md)
  **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**.
* [Measures §§1–2](overlap_charged_measures_dec25.md)
  **c95dc4d0c3ae2887d4650edd39ced0b3a5014bcc**.

## 1. One new factor beside an older observation

Use the four-axis choices and centered cells of Pin, with
$Z_\sigma,L_\sigma$ of Four. Choose two unions of whole
level-$h_0$ cells at positive distance. Use the indicators
$f,g$ of the two unions on finer lattices by descent.
These are nested half-open cubes on the odd centered lattices.
They can majorize smaller separated sets. Write
$$
          L^x=q_N Z_\sigma(x;N),\qquad L^g=L_{-\sigma}(g).
$$
Fix $h_*\ge h_0$. At $x$ in the first union allow an old
test $O_x=\exp W_x$ of Borders, also averages of these
tests, constant in its rule on each level-$h_*$ cell.
Its measured rows come from levels at most $h_*$ with
coefficients and additional history reads on those levels
and below. Assume boundedly many rows and bounded coefficients
in those levels' raw slots, uniformly in $N$. The bound
can depend on the old test. The empty test is one.
Write
$$
                A_0=\sum_x f(x)\langle L^x L^g O_x\rangle .
$$
The brackets include the same original denominator on
all terms, as in Borders §3. In particular $A_0\ge0$.

Use integers $s>2h_*$, $t=6s$, $N>t$. Write
$R=a_s$, $r=a_t$, $n=t-s$. At the ancestor $u$ of
$x$ at level $t$, choose $v=u+d$ of Pin (5).
Use the same offset for all $u$ on this history of
fitted parameters. Take the ancestor $w$ of $x$
at level $s$. The two new lines in Borders are as follows.

* At $v$ take the two raw coordinates of chirality
  $-\sigma$ in one of the three real color basis
  directions $c$, with the Birth mask and factor
  $r^{-3/2}$. Denote these rows by $V_b(c)$, $b=1,2$.
* At $w$ take the two coordinates of chirality
  $\sigma$ with the Birth mask and factor $R^{-3/2}$.
  Use color $c$ transported by the actual adjoint path
  from $v$ through $u$ to $w$ of Pin §3, with its
  masks and lifted sign. Apply the paired spin rotation
  specified below. Write $U_b(c)$ for the resulting
  rows. A vanishing mask gives a zero row. In the
  linear term the color sum thus gives the path for
  transport of the $V$ index to $w$.

Each raw coordinate means its centered $B_i X$ on
the full draw. Set
$$
       W^{\rm new}_x(c)=\tau r^3
                  \sum_{b=1}^2(U_b(c)X)(V_b(c)X).
$$
Use the uniform average over the three $c$'s, denoted
by an overline. The coefficient $z$ of Borders is thus
$\tau r^3$. The spin rotation, the offset and the row
rule are fixed on whole level-$t$ cells, independent
of the fine coordinate line. Here $\tau$ is a positive
number unrelated to the derivative unit of the gauge
norms.

**Proposition.** There are fixed $\tau>0$ and $\delta>0$,
independent of $h_*$ and of the old test, for which
$$
    0\le A_1:=\sum_x f(x)
         \left\langle L^x L^g O_x
                             \overline{\exp W^{\rm new}_x(c)}
         \right\rangle
        \le (1-\delta) A_0+o(1)                                   \tag{1}
$$
as $s\to\infty$, uniformly for $N>6s$. The error can
depend on the fixed resolutions and bounds of the old test.
The estimates use the adjoint step inputs listed above,
including Thread and Pin.

## 2. The three coefficients

Expand the new exponential. Each of its two terms squares
to zero. Its degree two in $\tau$ has the sign and order
of $Z_\sigma(U) Z_{-\sigma}(V)$ by Borders §1. On the full
draw with all the other factors its reading is nonnegative.
A paired spin rotation of determinant one preserves the
signed exterior pair. For fixed $V$ the reading as a
function of the real color vector of $U$ is a nonnegative
quadratic form by Borders (1), including on the singular
sectors. On a vector of length at most one it is bounded
by its trace. Sum also the three choices at $V$ and drop
the extra path masks using positivity. In this way obtain
$$
 \begin{aligned}
     A_1&\le A_0+\tau A_{\rm lin}+\tau^2 A_{\rm pair},\\
     A_{\rm pair}
       &=\sum_x f(x)(r/R)^3
             \left\langle L^x L^g O_x
                  Z_\sigma(w;s)Z_{-\sigma}(v;t)\right\rangle .
 \end{aligned}                                                      \tag{2}
$$
Here $A_{\rm lin}$ is the exact term linear in $\tau$
with $\tau$ removed, keeping the factor $1/3$ in the
average. In $A_{\rm pair}$ we use the upper bound
with no division by three. Keep the good masks on both
individual sites. The sign refers to the whole exterior
coefficient.

We show that for numbers $c_s,k_s$ allowed to depend
on the fit, with $0<c_*\le c_s\le C$ and $|k_s|\le C$,
$$
             A_{\rm lin}=-c_s A_0+o(1),\qquad
             A_{\rm pair}= k_s A_0+o(1).                            \tag{3}
$$
It suffices to choose $\tau$ so that $C\tau\le c_*/2$
and $\delta=\tau c_*/2<1$. The first inequality of (1)
is Borders (1).

## 3. The calculation on the first set of cells

Initially keep only the distinguished mark from the first
union of cells. Use the charged quantities $B_{i,j}$,
$\lambda_{i,j}$, $H_j$ and $b_j^*$ of Pin (1)–(3).
At a root at level $t$ we have precisely (3) there.
For an old cell compare all three marks in (2) on
its descendants. We compute at an individual root at
level $j$ with $h_*\le j\le s/2$. In the following
expressions use the common factor
$$
           d_j=b_t^* L^{t-j},\qquad
           d_j\lambda_{t,j}= b_j^*\asymp a_j/(1+j).                \tag{4}
$$
The second identity uses the exact scalar eigenvalue
product of Pin. For the old mark the resulting coefficient
after removing $d_j$ is $H_j B_{s,j}B_{t,s}(e_\sigma+\epsilon_t)$.

For the linear mark the factor on the raw slots, before
the color average, is $(r/R)^{3/2}=L^{-3n/2}$. Through
the $n$ steps of Thread the actual sum over descendants
is $L^{(4-3/2)n}Y_s$, with the normalization of Pin (6)
and the common input weight $b_t^*$ suppressed.
Multiplying gives $L^n$. This is exactly the same factor
as for the charged mark with its reading matrix removed.
At level $s$ put the new raw slot on the left, sum its
matched color and include the $1/3$ of (2). For the
rotation take the columns
$$
                U^{\rm spin}=-\sigma J \overline{A_s}/|A_s|_{\mathbb H},
        \qquad J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},            \tag{5}
$$
where $A_s$ is the unweighted spin matrix of Pin (6)
and the bar on a matrix means complex conjugation.
Use (5) before drawing any history. These are the
coefficient columns on the two raw $X_\sigma$ components,
transposed for use as rows. They form a paired unitary
with determinant one. For a column $a$ the exterior
coefficient on the ordered unit pair from $J\bar a,a$
is $|a_1|^2+|a_2|^2$. Hence the sum over both columns
gives $2|A_s|_{\mathbb H}^2$ before the factor in (5).
In signed coordinates with the color average the
constant pair reading is $-(2/3)|A_s|_{\mathbb H}e_\sigma$.
By Pin (9), the linear coefficient divided by $d_j$
is therefore
$$
     -\tfrac23 |A_s|_{\mathbb H} H_j B_{s,j}e_\sigma
                            +o(1)\lambda_{s,j}.                   \tag{6}
$$
This uses only the color trace in the linear term, where
one copy of the path occurs. The spin order in (5)
uses the actual left insertion $U_b V_b$ of Borders.

For the quadratic majorant in (2) put the two new raw
slots at $v$ on the left of the original coefficient at
level $t$, summed over color with their sign. Use the
single-occurrence construction of Thread §2, now with
two raw slots and a singlet output of charge zero.
Take ordinary child averages through all $n$ steps down
to $s$, with no power of $L$ in the average. Save each
extracted scalar, including its sign. The result, still
without the input weight, is
$$
                \kappa_s\ \text{times the unmarked input at }s
                  \quad+\quad E_s^{\rm pair},\qquad
        |\kappa_s|\le C,\qquad
        \|E_s^{\rm pair}\|\le C L^{-29(n-1)/10}.                   \tag{7}
$$
Indeed the first step and its scalar have bounded norm.
On Pin (4) use the rough attachment bound on the error
and the same one-step comparison as in Pin §3 on the
leading tensor. Here there are at most four slots and
two contractions, all in the one occurrence. Each
contracted pair costs the uniform flat contraction bound
of Rectangular as used in Short §4, including a pair
between the new raw list and the projected list.
Open terms have the same exponential row sums, the
raw bases have bounded displacement and the scalar is
extracted with its mask correction. The error is
$p_t x_t^{-1/2}=o(1)$. From then on the linear costs on
the remaining increment and on its new scalar are at
most $C_A L^{-3}\le L^{-29/10}$ per average by Linear (1).
Previously extracted scalar contributions are simply
carried through. The geometric series proves (7). All
terms in its scalar sum are real by paired reality.

The factor from the two measured pairs is $(r/R)^3$.
With the sum over children instead of its average this
gives $L^{-3n}L^{4n}=L^n$ again. At $s$ place the
signed raw pair $Z_\sigma(w;s)$ on the left. On the first
term of (7) this is a single raw birth. For the residual
use the rough bound of Thread §2 through the next step,
costing at most $C p_s L^{-29(n-1)/10}$ including the
fixed normalization. The result has charge two modulo
four, so it can have no scalar. Use Pin (8) below that
step and Pin (9) on the raw contribution. The coefficient
after removing $d_j$ is
$$
              \kappa_s H_j B_{s,j}e_\sigma
                                   +o(1)\lambda_{s,j}.             \tag{8}
$$

Now $\lambda_{t,s}$ and its inverse are bounded uniformly
since $t=6s$. By Pin (1) and (3),
$B_{t,s}(e_\sigma+\epsilon_t)=
\lambda_{t,s}(e_\sigma+o(1))$. Equations (4),(6),(8)
prove the comparisons of (3) on **single-mark** arrays
with
$$
         c_s=\frac{2|A_s|_{\mathbb H}}{3\lambda_{t,s}},
          \qquad k_s=\frac{\kappa_s}{\lambda_{t,s}}.              \tag{9}
$$
Their bounds are uniform by Pin (6) and (7) above.
The per-root error is $o(1)a_j/(1+j)$ simultaneously
for $h_*\le j\le s/2$. The use of averages at every
step of this calculation is exact. At any old cell the
whole descendants of each root in the calculation occur,
with the same relative offsets and the same matrix (5).
Both the open index and its coordinate path advance
along the ancestry of the first mark. On lifts the
relative spin signs are transported with that index
until the second odd slot closes it. All sums are linear
in this one distinguished coefficient.

## 4. Keeping the other insertion

Here we justify using the comparison under the full brackets.
Work on one of the finitely many first cells at level $h_*$
at a time. Stop just before reading $O_x$ at $h_*$.
Use a second independent nilpotent label for $L^g$. This
label alone has, at each root at level $j\ge h_*$, the
bound $C a_j/(1+j)$ by Pin (3) on its whole descendant
cells. There is no scalar. At each stage of the computation
keep the first label on its actual assigned root and the
second on its own, including those roots in all output
supports. An entry carrying both can be anchored at the
first. The steps above $h_*$ in §3 bearing just the first
label are unchanged, since one takes the coefficient with
the other label absent. For an independent product of
two increments on the same step use Connected (3) and
Thread §2, including any raw or path data on the first
occurrence before forming the connected term. The order
of the other label is even throughout.

For clarity about extracted scalars, carry a field-independent
scalar with the first label off the density until that label
has another attachment. This is an exact multiplication of
the whole remaining input, including its second-label
coefficient. When attached again it supplies a fresh
single mark with its scalar coefficient, including that
same product rule with the second label. For (7) one
keeps these scalars with their ancestor cells until the
new raw pair at $s$. A scalar extracted with both labels
is already a joined term and is kept with its recorded
first ancestor for any later attachment. Thus the
separated factors in the expansion are exactly the
single-label factors, also for the products with a
packing coefficient. No regular exponent or packing
coefficient is divided by its own value.

Consider the first creation of an entry with both
labels, during $i+1\to i$, including the case of
a new scalar with both labels. Its union support of
cover $m$ satisfies, for all sufficiently large $i$,
$$
        1+m\ \ge\ c_\Delta/(b_i a_i)
                         \ \ge\ c'_\Delta L^{9i/10}.                \tag{10}
$$
Here $\Delta$ is the fixed separation. This follows
from Tests §1 with both ancestral sites present. The
additional short paths do not remove those sites.
At creation of the joined entry use a fixed extra unit
of output cover exponent as in Connected §2. This
gives $\exp(-c_\Delta L^{9i/10})$ in its bound at the
ordinary exponent. The same applies to the scalar on
its support before dropping the test arguments. Single
marks already attached to a saved scalar retain the
assigned root at the attachment step. This is sufficient
for (10) since at the two additional births the new
sites are at most a bounded number of spacings from
the ancestry of $x$.

We give a summable majorant without assuming that an
asymptotic $o(1)$ absorbs a growing power of $b_i$.
It is enough to bound the cost at the first creation,
propagated all the way to $h_*$, by
$$
          C\exp\{C(1+i)^2-c_\Delta L^{9i/10}\}.                   \tag{11}
$$
Use the sum over anchors, also on saved scalars.

* At levels above $t$ the per-root single marks are
  bounded by Pin (3). The cost of counting all their
  roots on one level $i+1$ is at most $C_d L^{4(i+1)}$
  for each. For the first creation at $i\ge\lfloor s/2\rfloor$
  the whole extra part below $t$ before that step has
  length at most $t\le 12(i+1)$. One can use rough
  bounds on this part, including the count at $t$ if
  $i<t$. If $i\ge t$ count only at $i+1$.
  At each additional step use the sum over input roots
  and the one prescribed occurrence estimate, of cost
  at most $p_j$ by Thread §2 and Linear, allowing a fixed
  numerical factor. A scalar without a new attachment
  is carried at cost one. The spin matrices are unitary,
  the scalar powers on the raw lists in (2) are at most
  one and no separate $R^{-3}$ or $r^{-3}$ is needed.
  Thus the input costs and the creation apart from
  (10) cost at most $\exp(C(1+i)^2)$, since
  $\log(C+p_j)\le C(1+j)$. This bound includes summing
  the scalar choices at the various steps.
* For $h_*\le i<\lfloor s/2\rfloor$ the first label
  has completed both attachments. Its single cost per
  root is bounded by $C a_{i+1}/(2+i)$ by (4)–(9).
  The same count of roots and a single connected
  product suffice before taking (10).
* After first creation there is just the combined
  coefficient carrying both labels. Its subsequent
  contributions are propagated by linear maps including
  the remaining attachments and recorded scalar rule.
  Any new forcing from separate labels belongs to a
  different first creation. The same rough bounds for
  at most $i$ steps down to $h_*$ give at most another
  factor $\exp(C(1+i)^2)$. Constants in these estimates
  may depend on $\Delta,d,h_*$, but are uniform in
  $s,N$ after increasing the minimum $s$.

This proves (11), enlarging its constant for bounded
$i$. At each fixed $i$ the creation is eventually in
the second case. The input differences in the two
comparisons (9) tend to zero in norm after the indicated
scalar multiples of the old input are subtracted.
The first creation is bilinear in those inputs. Its
propagation on finitely many remaining levels is bounded
uniformly by the same estimates. Consequently the total
difference of the combined arrays and of their saved
scalars at $h_*$ tends to zero by summing (11). This
argument allows the scalar multiples and the common
maps to vary with the cutoff. All statements hold for
each fixed old first cell.

At the stop level expand the coefficient of the two
labels in the exponential, the packing and the saved
scalar factor. The terms formed from the two separate
marks use the single-mark differences of §3. The other
terms use the combined differences just proved. At
this fixed resolution the bound on the rest of the ket
divided by the original denominator is uniform by the
absolute sums of Density §1. Each of the finitely
many differentiated factors costs at most its norm
times the fixed volume. One can bound the disjoint
packing sum by the exponential of the absolute
unmarked costs. The norm of every remaining slot
string is bounded by its weight. This gives convergence
of both differences before applying any final
functional. At and below $h_*$ the old test is bounded
on the ket by a fixed constant. Indeed expand its
finite polynomial, order the centered words by level,
use Birth §1 and the bounded complete substitutions
and normalized link kernels of Density §2. The rule
can depend on all the indicated lower level choices.
The empty bra then gives (3), after summing the
finitely many old cells. This completes the proof of (1).

The constants in the error of (1) need not be small
uniformly as the old levels grow. The next choice of
levels must respect this order of quantifiers.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
