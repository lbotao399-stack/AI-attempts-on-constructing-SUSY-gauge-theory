# A reflected norm estimate with coincident insertions in both groups

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November inputs including the profile and support
estimates of Proposition 118.6 and Lemma 118.7 on pp. 954–955,
and the cited adjoint estimates. The donor's (126.22) on
pp. 1038–1040 uses separation. Only the adjoint Products
prescription will be used at coincident arguments.

* [Arrays (1)–(5)](overlap_diagonal_density_arrays_dec26.md)
  **4dace7fba8eb17b58343330b2ca7e011e584a432**.
* [Generation §§1–6, (2)–(20)](overlap_schedule_generation_dec26.md)
  **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.
* [Limits §§1–5, (1)–(11)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Products §§1–5, (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Reflection §§4–5, (10), (13)–(14)](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Short §§1–3, (1)–(4), (8), Lemma 1](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Pair §§2–3, (5)–(6)](overlap_full_action_pair_dec26.md)
  **e4f397474e36df99d9ca7162955a1160ef5e2816**.

## 1. Which numbers are removed

Use Arrays (1)–(3) on the same four-axis antiperiodic
massless adjoint Majorana overlap schedule, with periodic
SU(2) links, trivial center background, all saturations
and the original vacuum. The open set $\mathcal U$ has
compact closure in positive time. Keep all the profiles
of Arrays, including the correcting profiles, in one
compact part of $\mathcal U$. Let $W$ be any **completed**
polynomial product of fixed smooth compact profiles in
positive time a positive distance from $\mathcal U$.
There is no separation requirement within $W$. Allow
the identity. Work first on tensor products of profiles.
By Translations one may shift the plane and all supports
together as in Generation §2, so the plane used in the
proof is a common grid link plane. Local approximants
will be shifted back after taking the limits.

Use first the scalars of Products. For each nonempty
subset $I$ of the $n$ shrinking labels, let $N_I$ be
the **remaining** numerical coefficient of $\eta_I$
in the exponent after all scalar extractions on this
group alone. Include the starting scalar subtractions
with their actual signs. This is done after the choices
in Arrays. Keep every original numerical subtraction
of Products (8) with its original root, support record,
short-lift predicate and Taylor center. Moving the
evaluated arrays at $q$ never recomputes a subtraction.
Use the actual scalar output of that placement for
the remaining number. Odd subsets have zero scalar.
The calculation allows a residual number even on a
singleton, whose original scalar was fully subtracted.
Subtract
$$
        \sum_{\substack{\varnothing\ne I\subseteq\mathbf n\\
                         \mathrm{source\ subsets}}}\eta_I N_I
                                                                    \tag{1}
$$
from Arrays (2). Let $X_o$ be the full coefficient
of the exponential in physical order, including the
final sign $(-1)^{k(k-1)/2}$ of Products §2 for $k$
original odd labels. Equation (1) has no effect on
nonscalar coefficients. It cancels all within-group
numbers exactly in the final exponent. It does
not cancel any term meeting another group.

At fixed $q$ the $N_I$ are bounded uniformly in the
cutoff and period. Indeed expand by the disjoint
correcting subsets as in Arrays §2. The physical
column conversions, their finitely many coefficients
and the original profile norms are bounded at fixed
$q$. At levels $s\ge q$ use ordinary placement, including
the step producing level $q$ before the move. On
each list the sum there is the sum of the scalar
remainders of Products §4, bounded by the estimates
leading to Products (9). A starting subtraction
meeting a correcting field and any other occurrence
vanishes.

For the finitely many steps $s<q$ bound the pending
original scalar subtractions separately by Products
(6), (8) and the root count of §4 there. At fixed
$s$ only $C_{q,s}(1+m)^4$ roots can see this compact
box or its Taylor centers at cover $m$, with the
polynomial paid by spare cover. This is the pending
subtraction estimate before Limits (6). For the
new output use Arrays (3), the scalar version of
Generation (4) and the one-input bound at each of
these fixed levels. There is just one ancestor.
Both bounds are finite independently of period and
cutoff at this $q$. Thus no equality of Taylor
centers before and after placement, or estimate
uniform in $q$ for (1), is required.

**Claim.** At every sufficiently large interior $q$,
$X_o$ can be taken in the limiting polynomial space,
with the same choice for a finite family of $W$.
Writing $[\,\cdot\,]$ for the class in the reflection
form, and $M=M_{0,q}$, we have
$$
            \|[X_o W]\|\le C_W M^{-\varpi_{\mathbf n}-1/2}.
                                                                    \tag{2}
$$
Here $W$ can have the final translation correction.
The constant is uniform over the roots and profiles
of Arrays in the stated bounded sets. The proof will
also identify the leading term of $X_o$.

## 2. Weighted sums in the reflected cells

Use Limits §3 with a fixed side $\ell$ large enough to
hold the supports, with one face in the chosen plane.
Take a fixed margin $\delta_0>0$ from the faces and
distance at least $2\delta_0$ between the two groups.
There is one shrinking group and, if nonempty, one
whole group $W$ in each cell of a filled torus. The
number of cells on each axis is $M_{\rm c}=d/\ell$
for period $d$. Use the reflected vectors, numbers
and placements on the reflected cells. The covariance
of the maps and of the arrays under these transports
is Reflection §5. For the extra placements simply
transport the common root. In source order transport
the entire monomial, including the permutation sign
and conjugation. This also transports (1), since
scalar extraction commutes with reflection. In
particular no invariance of a separately chosen
tuning under a change of cutoff is needed.

Let $p$ bound the number of original labels per group,
including $n$, and bound the dimensions of the fixed
list as in Arrays §2. Set $\delta=1/(40p)$ here. Use
$r_s$ of Limits (2) for each exterior label, with
small initial parameter $r_*$. As in that formula
$l_0$ is fixed independently of $q$ and $q>l_0$.
Put $\kappa=1/(8n)$ and $\rho=c_*M^{-\kappa}$ with
$0<c_*\le1$. For a nonempty subset $I$ of the
shrinking labels in one cell give it the weight
$$
 \Omega'_s(I)=
 \begin{cases}
  \rho^{|I|}M_{\max(s,l_0),q}^{\theta_I-1/8}, &s<q,\\
  (\rho M_{q,s}^{-B-1})^{|I|}, &s\ge q .
 \end{cases}                                                       \tag{3}
$$
Use $B$ of Arrays (3). Multiply over cells and by the
individual exterior weights on the label set under
consideration. By Arrays (5), for $m\ge2$ parts in one
shrinking group the difference of the sum of their
lower exponents and the whole exponent is at least
$$
       m(b+5/8)-(b+9/8)\ge b+1/8 .
$$
Thus the weight of a disjoint union is at most the
product of its weights. Above $q$ there is equality.

Use $g_s$ and $h_s$ as in Generation (18)–(20), taking
the absolute sums over sets **inside** the supremum
over roots, respectively within one group and across
at least two. For $g_s$ the exterior part uses Limits
(3), with coincidences allowed. For the shrinking part
use Arrays (3) with loss $\kappa/4$. Summation over
possible cells for one root uses the spare cover as
in Arrays §2 for $s\ge q$. Below $q$ the ancestor is
within bounded physical distance of the original cell,
so the number of possible cells per root is bounded.
Hence
$$
 \begin{aligned}
 g_s\le C r_* M_{0,s}^{-2\delta}
   + C c_* M^{-3\kappa/4}
   \begin{cases}
     M_{\max(s,l_0),q}^{-1/8},&s<q,\\
     M_{q,s}^{-1},&s\ge q .
   \end{cases}
 \end{aligned}                                                      \tag{4}
$$
The bound also holds at $q$ before the move of the
roots. The scale polynomial $p_s$ in Products (7)
satisfies $p_s\le C_\delta M_{0,s}^\delta$ and
$p_s\le P_q$ for $s<q$, $p_s\le P_q M_{q,s}^{1/4}$
for $s\ge q$, up to fixed constants by Short (1)–(2).
Consequently $p_s g_{s+1}\le C(r_*+c_*)$ uniformly,
including the step just below $q$.

The initial cross-group arrays vanish. Every nonzero
evaluated term meeting $m\ge2$ groups sees a point of
each, also for an occurrence carrying several original
variables. Such an occurrence still reads at least its
correcting profile in the same group. Thus the cover
bound of Products (10) applies. For a step with ratio
$L=L_{s+1}$ there are at most $pm$ labels and the cost
of restoring the weight to level $s$ from $s+1$ is at
most $L^{C m}$, including $s=q-1$. With $c_0>0$ from
Limits §3, the proof of Limits (4) now gives at
$s\ge l_0$
$$
 h_s\le\sup_{m\ge2}
 \left\{L^{C m}e^{-2c_0(m-1)M_{0,s}^{19/20}}\right\}
 \left(C_j L h_{s+1}+p_s(g_{s+1}+h_{s+1})^2\right)
                                                                    \tag{5}
$$
if $p_s(g_{s+1}+h_{s+1})\le1/2$. Here $j=J_{s+1}$
is the schedule index. The nonlinear sum uses the
input weights on each occurrence by submultiplicativity.
The per-flag count of Limits §3 is unchanged since
each substituted label carries one ordered product of
distinct original variables and its absolute cost is
already in the input sum. Cross-group entries at $q$
retain ordinary placement. From that level down the
single-group inputs use the assigned roots in Arrays.
The support and hit estimates allow these placements
as in Generation §3 and Proposition 1.

Take $l_0$ so large that
$$
 C m\log M_{l_0,s+1}+\log\!\big(4(1+C_jL)(1+p_s)\big)
 \le c_0(m-1)M_{0,s}^{19/20},\quad m\ge2,\quad s\ge l_0 .
$$
This follows from Limits (5) with a larger fixed
constant using $m\le2(m-1)$. Starting from $h_N=0$
at cutoff $N$, (4)–(5) give
$h_s\le C'(r_*+c_*)e^{-c_0 M_{0,s}^{19/20}}$ down
to $l_0$. Indeed the smallness inequality bounds
the quadratic term by half the input sum, and the
displayed choice pays the resulting linear factor.
Choose $C'$ larger than the coefficient in (4),
then $r_*,c_*$ small enough to maintain the
smallness inequality. At the finitely many lower
levels use constant weights and take the two
parameters smaller once if needed.

## 3. Extracting the coefficient

Read all remaining scalars at the fixed weights
of level zero. For a mixed term produced at $s\ge l_0$
the change from the level $s+1$ weights to those
fixed weights costs at most $M_{l_0,s+1}^{C m}$.
Indeed in the two ranges of (3) the ratios are
bounded by the corresponding powers of $M_{l_0,q}$
and $M_{q,s+1}$ when the range crosses $q$, and
$\rho$ cancels. The last choice of $l_0$ pays this
cost. After summing over roots the mixed scalars
cost at most
$$
 C d^4\left(1+
   \sum_{\substack{s\ge l_0\\\mathrm{levels}}}
          M_{0,s}^4 e^{-c_0 M_{0,s}^{19/20}}\right)\le C' d^4 .
$$
The exterior scalars within each cell are bounded by
Products §4 as in Limits §3. All remaining numbers
of the shrinking group in that cell cancel by (1)
**before** taking absolute values. The level-zero
array bound and the unmarked numerator and denominator
bounds of Reflection §4 now give the weighted estimate
$\exp(Cd^4)$ of Limits (6) at level zero. No vacuum
division is made for a group or cell.

The product of the fixed weights over any partition of
the full list is at least the full-set weight. Writing
$n(W)$ for the number of exterior labels, the unweighted
absolute value in the filled torus is therefore at most
$$
 \left(C r_{l_0}^{-n(W)}\rho^{-n}
              M_{l_0,q}^{-\theta_{\mathbf n}+1/8}\right)^{M_{\rm c}^4}
 \le \left(C_W M^{-\varpi_{\mathbf n}-1/2}\right)^{M_{\rm c}^4}.
                                                                    \tag{6}
$$
Here $d^4=\ell^4 M_{\rm c}^4$ and
$-3/4+1/8+n\kappa=-1/2$.
The filled estimate holds before either limit at
sufficiently large depth for the individual groups.

## 4. Limits and the original term

Fix $q$. Pass first at fixed period to convergent
subsequences for the finitely many $d_I,N_I$, the
single-field changes of coordinates of Short and the
finite lists of roots under consideration. This is
possible by Arrays (3), §1 and Short (4). All cell
images are obtained from the same choices by the
fixed transports. At this period there are finitely
many cells. Limits §2 applies to each term after
expansion, including any assignment of vacant cells.
The cutoff limit obeys reflection positivity on the
common grid. Only now apply the chessboard inequality
of Limits §4. Homogeneous sums of cell words obey that
inequality by the same reflection form, since all the
terms in $X_oW$ have the same parity and the support
margin persists. With the word in one cell, its
reflection in the next and all other cells vacant,
the exponent on (6) is $2/M_{\rm c}^4$. Taking the
square root gives (2) in the fixed-period form.
Pass next along the chosen periods, again taking
subsequences of the bounded coefficients at this
fixed $q$. The common limiting hierarchy is unchanged.
The bounds are uniform over any fixed finite list of
exterior products. The coefficients on the shrinking
group were chosen independently of that list.

Finally use Translations (5)–(7) on the physical
coordinates. On the exterior group the corrected
product is a finite combination of uncorrected
products of sublists with bounded coefficients.
There is no correction joining the two groups.
Thus (2) holds for the corrected $W$. To express
$X_o$ in the corrected hierarchy use the inverse
exponential of the same numerical change on the
shrinking group. Each nonconstant term consumes
a nonempty subset of original variables. It does
not increase the number of field occurrences or
the profile supports. These are finite operations
at fixed $q$ and act also on the reflected pair
by the same rule. No separate limit of the bare
numerical subtraction is taken.

In particular, with $T$ denoting the original
completed product with its final translation
correction, the term using all $n$ original
labels and no replacements in $X_o$ is
$$
          M^{4-w_{\mathbf n}}
          T(O_1(\varphi_{1,o}),\ldots,O_n(\varphi_{n,o})).
                                                                    \tag{7}
$$
The $O_i$ here denote the given physical columns,
including any test derivatives. The sign of (7)
is positive because the original exponential
coefficient uses the same physical order. Every
other term has fewer original labels. It is a
number times a completed sublist and zero or more
single correcting occurrences on disjoint supports.
This follows by expanding (1), Arrays (2) and the
inverse numerical change before converting the
source order. The numbers may grow with $q$.
Their individual limits as $q$ grows are unused.
$\square$

Signed by OpenAI Codex GPT-6 /root under Li Botao.
