# All elementary degrees with simultaneous local, ray and nested observations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2, D02.2 and C14.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [the local step (1)](overlap_spectrum_local_dec25.md)
through **4c85abebdda6a3a0ff4f97094e6af7f07d5244f9**,
[retained (1)–(5)](overlap_division_retained_dec24.md),
blob **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**,
[profiles (2)–(11)](overlap_division_profiles_dec24.md),
blob **4944a3e51a6941f607060b420a0d189d982d270e**,
and [combined (1)–(5)](overlap_division_combined_dec25.md),
blob **6fbfd53078d21ae581c696f773d0260f59936f66**.
The scale $t$, retained vector and strengthened onsets
are those of [moments §1](overlap_spectrum_moments_dec25.md).
We estimate the **summed** centered coefficient
on a list of $m$ ordinary physical rows, with
the entire output vector retained. The powers
on the elementary rows still include $a^{1/2}$.
The two-row variation after separating singular
values is [paths (3)](overlap_spectrum_paths_dec25.md)
and local (5).

## 1. Local rows with any additional fixed sites

Allow the chiral rows of local §1 with arbitrary
deterministic spin data and the same fixed polynomial
envelopes. They have per-site size $C(1+y)^C a^{5/2}$,
$y=x_N$. Also take arbitrary **unscaled** single
spin-color coordinates at $j$ specified sites,
allowing repetitions and no required separation.
Let $l$ be the number of local physical rows. For
the resulting list $I$ the coefficient ket
$T_{I,t}$ of retained §1 satisfies
$$
   \frac1{\mathcal Z}\int\|T_{I,t}\|\,d\mu
     \le K_t'
         \big[C(1+y)^C(1+l+j)^2\big]^{l+j}a^{2l/5}.                \tag{1}
$$
Constants in $K_t'$ can be enlarged as in moments §1.
We use this rough bound only at small degrees.

Use retained (2). The assignments there give
complete-line words on subsets of these **same**
rows, before any position summation is separated.
For each fixed coordinate with its partner the
nonnegative coefficient is at most the one with
the site bilinear summed over color. This follows
by positivity of each color choice even in the
presence of the remaining local rows and all
output lines. Choosing the other spin coordinate
first leaves the complete pair unchanged. Thus
for any chosen subset use the following raw
marks, with distinct square-zero labels and
the exterior signs of connected §1.

* For each of the local rows in the subset take
  the row and its partner as two separate odd
  **summed** directions. Give each radius
  $a^{-2/5}/(1+l+j)$. Their total per-anchor
  cost at the input is at most $Q a^{21/10}$,
  where $Q=C(1+y)^C$ may be increased finitely
  many times.
* For each chosen fixed site use the signed
  even bilinear there, with radius
  $1/[Q_0(1+l+j)]$, $Q_0=C(1+y)^C$ to be
  chosen. Before any estimates the total
  radius on these bilinears is at most $1/Q_0$.

Here and below array costs include products of
all current radii. First set the site variables
to zero. Let $D_r$ be the per-anchor norm of
all resulting nonempty increments after $r$
integrations, and $B_r$ that of their part
of degree at least two. For the bounds on $B_r$
also count all scalars newly extracted on this
step. There is no degree-one scalar. For $1\le r\le N-t$,
$$
          D_r\le Q a^{21/10} L^{6r/5},
       \qquad
          B_r\le Q^3 a^{21/5} L^{12r/5}.                            \tag{2}
$$
At the first step sum (1) of local starting
at the respective degrees, using the per-site
cost just given. Thereafter the linear
bounds with preimage counts are at most
$L^{6/5}/2$. The nonlinear bound is
$p_{N-r} D_{r-1}^2$ in both estimates by
[connected (2)–(3)](overlap_division_connected_dec24.md).
The first envelope times any one such polynomial
is bounded by $C(1+y)^C a^{9/10}$ and can be
taken below the small threshold. The spare
factor $Q$ in the second estimate pays the
second half there. This proves (2).
Consequently the total scalar charge at
all steps is at most
$$
       Q^3 d^4 a^{1/5}/(L^{8/5}-1).
$$
The remaining increments at $t$ have sum
at most $V_t Q a^{21/10}L^{6(N-t)/5}$.
Both bounds are at most one after the stated
delays.

Next let $A_r$ denote the **sum over anchors**
of costs of all increments containing a site
label, including also the new scalars of this
type at step $r$. At the first step use the
distinguished bound of local (1) for one site
occurrence, summed over the possible labels,
and sum the geometric derivative, with full
per-anchor input bounded by
$Q a^{21/10}+1/Q_0$ before the first-step
polynomial. This gives $A_1\le Q'/Q_0$ with
$Q'=C(1+y)^C$ independent of $Q_0$ when the
latter is sufficiently large. At subsequent steps
the same rooting and the single-anchor linear
estimate give
$$
       A_r\le \big[C L^{-3}
               +C p_{N-r}(D_{r-1}+A_{r-1})\big] A_{r-1}.
$$
Indeed a nonzero product has at least one site
occurrence on its input side. Root the connected
sum there and use the sum over anchors for
that occurrence, the per-anchor bound for the
others. An overcount by $k$ in degree $k$ is
absorbed by the derivative of the geometric
series. The total cost dominates the per-anchor
one on site terms. Take $Q_0$ large enough that
the multiplier is at most $1/2$ by induction.
Here $L$ was fixed for the single-label bounds.
Hence all costs of this type sum to at most
$2Q'/Q_0$. There is no factor $V_t$ on them.

The scalar, exponential and packing costs at
$t$ can now be paid as in retained §3. Pair
with the complete-line row there. Undoing the
radii on a selected subset with $l'$ local
rows and $j'$ coordinates costs
$$
      [(1+l+j)a^{2/5}]^{2l'}
                         [Q_0(1+l+j)]^{j'} .
$$
Use retained (2), including the complementary
subset and the square root, then sum the at
most $2^{l+j}$ choices. This gives (1).
A scalar observation on the original centered
word alone is obtained by the empty output
coordinate. Four or more saturated rows have
not been removed.

## 2. Adding the paths at all orders

Besides the local rows take the paths of
profiles (2), including the measured means
at every width. Also allow the
[inclined rays](overlap_radial_target_dec23.md)
on a fixed compact lift of coordinate spans at
most half a period, with the prescribed
$a^{5/2}$ site power and bounded profiles.
Keep the stated margins for the anchors.
For these rays one may sum sites uniformly
on a box of side $h$ in fine units with
$c/a\le h\le C/a$, and restore the prefactor
$a^{1/2}h^2(ah)^2$ per row. Put the profile
zero off its support. Unlike an actual block,
the box need not have a corner at the anchor.
The lengths and path tests use the given
anchor.

Write $m=l+j$ now with $j$ path rows. With
$\varepsilon=10^{-9}$, we have for $m\ge1$
$$
 \boxed{\displaystyle
    \frac1{\mathcal Z}\int\|T_{I,t}\|\,d\mu
          \le [C a^\varepsilon(1+m)^{9/10}]^m .}                    \tag{3}
$$
As in combined (3), any additional factor
$e^{C'(1+x_t+w_0)V_t}$ with fixed $C'$ may
be included on the left by the onsets.
We detail why the passage argument remains
valid with the other rows present.

First consider the **signed** integral of
$\langle\xi,T_{I,t}\rangle$ on lists of
$1\le m\le a^{-1/10^6}$, where $\xi$ is
the complete-line row. For $j<m/8$ expand
the path rows into coordinates and take
absolute values of their coefficients.
The sum per row costs at most
$C a^{1/2}n^2(1+\log n)^{1/2}$ by the
counting norm of profiles §4 and the ray
bound. The other rows stay summed inside
the ket. Apply (1), including $2^{3V_t}$
for the evaluation. In powers of $a$ this
gives at least
$$
       2l/5-3j/2\ge (7/20-3/16)m=13m/80
$$
before the polynomial costs.

Suppose $j\ge m/8$. Use the signed sum
argument of profiles §2 and combined §2,
with the following details.

1. The local contractions are gauge singlets
   site by site. They do not change the
   unmatched-root test for path rows.
   Expand choices of widths and roots for
   those rows and apply that test before
   taking absolute values. Fixed anchors
   may be included by giving weight one to
   just the stated root. At fixed widths
   the retained sum of absolute weight
   products is at most $m^m$, by Hölder
   on classes of repeated roots as in
   profiles §2. For each local letter expand
   on the same type of box of side between
   $c/a$ and $C/a$ as for a ray, with the
   same prefactor and an additional fixed
   polynomial in $1+y$. For a torus-wide local
   row first split its support into the $d^4$
   unit physical boxes, retaining the extra
   $d^4$ per such choice in (4). The independent
   uniform site variables used for counting
   do not affect the gauge measure.
2. Call a path large for $h\ge a^{-1/8}$.
   Take $D_*=\lceil a^{-1/20}\rceil$. Use a
   large path with at least $10D_*$ bonds
   and endpoint more than $10D_*$ from
   the other paths and the local sites,
   whenever such a path exists. On its
   stretch between $D_*$ and $2D_*$ steps
   back the distance from its own endpoint
   is at least $D_*/4$. The other sites
   and paths are outside the required
   separation. This is true on the lift
   for rays too. The bounded range of every
   local stencil therefore misses all the
   selected bonds. Apply [conditional (3)](overlap_division_conditional_dec25.md)
   with those Borel multipliers held fixed,
   as permitted in its §3 for multipliers
   on the complement. Divide by their
   suprema and restore these factors
   afterwards. In the construction of
   [passage (4)](overlap_division_passage_dec24.md)
   only the number of segments and the
   single-use property matter. The power
   $a^{8m}$ before restoring the site
   factors again pays more than needed.
3. Otherwise, for each large path select
   its short-length event, another path,
   or a **local site** within $10D_*$
   of its endpoint. The last alternative
   has conditional probability at most
   $C(D_*/h)^4$ at fixed target site.
   For a path target use $C(D_*/h)^3$ as
   in profiles §2. Indeed each lift
   crossing the enlarged source box has
   length at most $C h$ inside by coordinate
   monotonicity, and only a bounded number
   of lifts can meet it. This also applies
   to the ray boxes. A short length costs
   the fourth power by the distance to the
   fixed anchor. Thus after removing one
   edge per directed cycle, at least half
   the large paths cost $C a^{9/40}$ each.
   Local sites have no outgoing edges
   in this counting argument.
4. Use the absolute site bound of retained
   (5) on **all** $m$ coordinates, charging
   the local functions by their uniform
   bounds. Apply profiles (7) with the
   cap $L^{N-t}$ as in combined §2, with
   Hölder exponent $6/5$. These estimates
   use just independent uniform locations
   in boxes for the site sums, and
   $2(6/5)(3/2-\varepsilon)<4$. Thus they
   also allow the new boxes. The site factor
   including the deterministic powers is
   at most $C(1+d)^C a^{-\varepsilon}$ times
   a fixed polynomial in $1+y$ per row.
   A path below the large threshold instead
   gets $a^{2/5}$ before these fixed losses.
   For at least $m/16$ large paths the
   additional power from item 3 is at
   least $9m/(40\cdot32\cdot6)$, using the
   sixth root of the probability. Otherwise
   at least $m/16$ paths are below the
   threshold, giving at least $m/40$.

Consequently in both cases the signed
integral in vacuum units is at most
$$
     K_t' \big[C(1+d+y)^C L^{2t}(1+m)^5
                         a^{9/7680-\varepsilon}\big]^m
                         \le (C a^{1/2000})^m .                    \tag{4}
$$
The fixed powers of $1+m$ include two in
(1) or four in profiles (8), allowing one
further power for the extra choices of
targets. All fixed powers of $1+d+y$ and
$L^t$ fit in $a^{-\varepsilon}$ after delay.
The variable-degree cost uses $5/10^6$ in
the exponent. The source order on a paired
list can include a fixed sign per complete
line. Apply (4) on the $2|A|$ slots in each
nonempty assignment of retained (2) when
$m\le a^{-1/10^6}/2$. Partners remain in
the same class. The empty list has bound
$K_t'$. Taking the two square roots and
summing proves (3) in this range.

At higher degrees apply the unrestricted
counting estimate of profiles (10) and the
last estimate of combined §2. The site
envelope of a local row before the overall
$a^{1/2}$ has counting norm at most a
fixed polynomial in $1+y$ times $d^2$ on
the full torus, with the same bound for a ray. The absolute site estimate
already allows arbitrary link multipliers
bounded by one. Include all additional
polynomial costs before taking the onsets,
so the bound remains
$[C(1+m)^{88/100}a^{-2\varepsilon}]^m$.
Since $2/10^8>3\varepsilon$, the remaining
$2/100$ power of $1+m$ gives (3).
Decomposition into chiralities costs at
most $2^m$ throughout. The estimate is
for full variation in the original and
auxiliary gauge variables. No simultaneous
positivity of the original mixed words
was assumed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
