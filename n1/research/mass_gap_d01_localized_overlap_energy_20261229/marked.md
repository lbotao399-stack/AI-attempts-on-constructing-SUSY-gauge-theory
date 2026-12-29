# A strong bare mark with one prescribed mass site

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## 1. The positive source to be estimated

Take the selected massless adjoint $SU(2)$ Majorana half-overlap
with four antiperiodic spin axes, periodic gauge, zero angle,
trivial imposed center, fixed orientation, positive exponent and
the fitted smooth collar and Wilson weight. Keep the original
coupling and zero-energy selections, the increasing schedule with
the strengthened terminal plateau and the hypotheses of the
adjoint results cited below, including the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
(PDF Git blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
especially Lemma 16.1, pp. 190–193, Proposition 118.6 and
Lemma 118.7, pp. 954–955). Transfer the entire list on the
common history. No separated factorization is used here.

Use the fixed-period, fixed-$s$ order of
[Interval §1](../overlap_adjoint_20261205/overlap_window_interval_dec28.md)
on the arbitrarily extendible constant plateau of ratio $L$.
Use $a=a_N$, $q=a/\beta_N$, and the bare $b_N,t$ of
[Cores](cores.md). $P_N$ denotes a polynomial in $1+N$, allowed
to increase at fixed degree, with constants depending on the
plateau data including the fixed prefix. Write
$[Y]=\mathcal Z^{-1}\int Y\,d\mu$ with gauge and history
integration **before** the vacuum Pfaffian. In particular
$[p_0]=1$. No bound on $[1]$ is used.

Let $P(e_1,\ldots,e_d)$ be the complete-pair coefficient of
[Square §1](../overlap_adjoint_20261205/overlap_division_square_dec24.md)
with no retained extras. Each $e_i$ ranges over microscopic
first coordinates, including both signs, each site and color.
Keep the signed partner of each, and count repeated rows with
their actual value zero. The coefficients are nonnegative.
For a fixed $d\ge1$ and $j=1,2$, the result is
$$
 \boxed{\displaystyle
 \left[q^d\sum_{e_1,\ldots,e_d}
          H_j(x(e_1)) P(e_1,\ldots,e_d)\right]
      \ \le\ P_N a^{b_j^*-d},\qquad b_j^*=17j/8 .}                \tag{1}
$$
Here $H_j$ is Cores (3). The bound with $H_j$ replaced by one
holds with $b_j^*=0$. This is a crude estimate for high orders.
We will only need its positive power for $d=2$ with one
chirality of energy and for $d\le4$ with two.

We use the strong reserve of
[Strong §2](../mass_gap_d01_local_integer_charge_bare_startup_dec29/D01-original-bare-startup-strong-failed-action-mark-dec29.md)
and the site marginal of
[Marginal §§1–3](../mass_gap_d01_mixed_geometry_unbalanced_power_ultrasoft_dec29/d01-actual-strong-bare-flag-action-site-marginal-dec29.md).
Below we retain explicit numerical exponents and give the
fixed-site count before any choice of a native spectral subset.

## 2. Reserve at the original bare group

Write $z=\beta_{\rm bare}+2\kappa$ in
[Startup §§1–4](../overlap_adjoint_20261205/overlap_occupied_startup_dec24.md)
at the real fit. By
[Weights §1](../overlap_adjoint_20261205/overlap_deletion_product_dec28.md),
$z/\log(1/a)\to3/\pi^2$. This uses the fitted $9/11$ slope,
not the reference increment alone. On a failed row the remaining
Wilson price before summing is $E_p-b_f t r_p$, $b_f<1/8$.
It is at least $3 E_p/4$ on all failures and at least
$31 E_p/32$ for $r_p\ge8t$. This follows also from the row table
on November p. 192 and the assignment on p. 193. The identities
are averaged over orientations with total coefficient one for
each positive face. Each failed face has a single owner in the
original flag groups. The other failed-selector case has
nonnegative price.

Fix a site $y_0$ and insert a single neutral square-zero mark
$\xi$ for $I_{y_0}^{(j)}$ of Cores. In the group which owns
$y_0$ reserve
$$
                 A_j=\exp((15/16) z S_j),\qquad S_j=j\,62\pi^2/81 .
$$
Only a group satisfying the indicated energy test receives
the marking. Its coefficient multiplied by $A_j$ still has
at least $1/32$ of the full failed-face energy as residual,
including for the strongest faces. With $m$ flags at least
$m/4$ faces fail, so the residue is at least
$zmt^2/256$. This pays the original fixed collar and
$C(1+b_N)^C m$ costs in the exponent and leaves
$\exp(-c S_y^2 m)$ for the initial packing estimate.
The same choice of delay works after increasing it at fixed
$L$. In particular
$$
      \frac{\log A_j}{\log(1/a)}
        \longrightarrow \frac{15\cdot62j}{16\cdot27}
        =\frac{155j}{72}>\frac{17j}{8}.                             \tag{2}
$$

More explicitly, on the pre-merge terms multiply by
$1+\xi$ just for this owning group when the test holds.
After merging, keep that same test and ownership in the term.
All chords in the test are failed rows with incident flags, held
in the exceptional norm. No derivative of the new hard test
is taken. Separated terms keep the assigned failures and
negative tests on the original halos. The test uses no
unassigned plaquette outside the component. Conversely the
exact packing at a field reconstructs the original groups by
Startup §4. This inserts the desired indicator once on the whole
coefficient. Use the ordinary label radii of
[Sites §§1–2](../overlap_adjoint_20261205/overlap_division_sites_dec24.md)
with the extra factor $A_j$ on $\xi$, decreasing the spare
per-flag exponential constant there. This gives its hit estimate
on the same three lists. In particular a mass at $x$ is on the
left of the occupied density and is not moved into a separate
copy of the group at $y_0$. The proof works uniformly in $x,y_0$.

## 3. Keeping the first mass at a fixed site

For clarity we detail the $a^{-d}$ loss in (1). Work with
one sign at a time in each ordinary label and take its color
sum as in Sites. Fix the first mass at $x$ and the flag at $y_0$.
All masses carry $q$. All remaining mass labels are constant
sums over the full torus. The flag carries $A_j$ until the end.
Treat the labels independently, including when $x=y_0$.
Use the fixed-order estimates of
[Local (1)–(3)](../overlap_adjoint_20261205/overlap_division_local_dec24.md),
[Linear (1)](../overlap_adjoint_20261205/overlap_division_linear_dec24.md)
and [Connected (1)–(3)](../overlap_adjoint_20261205/overlap_division_connected_dec24.md).
We spell out which counts use a fixed anchor.

For any subset let $r$ be the number of **globally summed**
masses in it. Before extracting its scalar use the following
bounds on rooted increments at level $k$ and on the new scalar
per same root at that step, increasing $P_N$ at fixed order.
Here $a_k=aL^{N-k}$ and $\lambda=L^{-2}$.
$$
 \begin{array}{c|c}
 \text{other labels of the subset}&\text{bound}\\ \hline
 \text{none},\quad r\ge1 & P_N a_k^r\\
 \xi & P_N a_k^r\\
 \text{fixed mass, with or without }\xi
                 & P_N q\,\lambda^{N-k}a_k^r .
 \end{array}                                                        \tag{3}
$$
A subset meeting the fixed mass is rooted at its actual parent,
then use the flag parent if present, then the first global mass
parent. The first line is per possible root. The last two
have one prescribed root each. Root order is chosen once for the
whole list. The parent sites of all original arguments, including
$y_0$ if present, stay in the recorded supports.

Here is the induction. For a global singleton the first line is
[Probe §2](../overlap_adjoint_20261205/overlap_window_probe_dec28.md)
with coefficient $q$ instead of $a$. The constant profile has
no replacement error. The bound uses the actual two-orientation
running product, with the unfinished interval and first raw step.
For a global subset of size $r\ge2$ the linear ratio after division
by $a_k^r$ is at most $C_A L^{1-r}$, by Connected (2).
For a prescribed root the linear ratio **before** changing weights
is at most $C_A L^{-3}$ by Linear (1), with no $L^4$ count.
We use the original sufficiently large ratio for which this is
at most $\lambda$, also allowing the small errors of Local (2).
For the first exceptional step one may pay a fixed constant.
Dividing by the second or third weight of (3) costs at most
one or $\lambda^{-1}$ respectively, with a further $L^{-r}$.
The bare costs satisfy (3) by §2 and the raw entry estimate
of Sites.

At each proper partition use the absolute multilinear bound
Connected (3). Its proof takes one incident input root, estimates
the remaining hits by a polynomial in the scale parameters and
retains that incident root in the support. When the incident
root is prescribed, using the per-root bound of Connected for
the nonlinear term is also sufficient, since there is just one
possible output root. The weights in (3) multiply exactly for
disjoint label sets, with at most one fixed mass. In particular
if one branch contains $\xi$ and a different branch the fixed
mass, the product still has the factor $q\lambda^{N-k}$.
The coefficientwise bound follows by polarization at zero
with the fitted unmarked data fixed. The small radii in the
proof of Connected (3) can be imposed first and divided out
on that coefficient. The first push includes the raw third
list of Sites and the exceptional coefficient with the very
same seed reserve of §2. There is no factor involving $A_j$
again after the initial push.

The polynomials in $1+b_{k+1}+S_{x_{k+1}}$ are bounded by
polynomials in $1+N$. They occur at proper partitions and
are not repeated linear multipliers. The linear ratios above
are at most one, so even summing $N$ times per fixed subset
degree gives (3) by induction. All field-independent scalars
extracted earlier are kept outside the next linear step.

## 4. Summing scalar factors

An extracted scalar has an even number of ordinary masses
because each has charge two modulo four and the flag is neutral.
For a pure global block of $r\ge2$ masses sum its first-line
cost over at most $C_d' a_k^{-4}$ sites at extraction and
over all levels. Here the constant may depend on the fixed
physical period. The result is bounded by $P_N a^{-2}$,
including $r=2$. For $r\ge4$ it is at most $P_N$.
A flag-rooted block missing the fixed mass has no volume
factor and costs at most $P_N$ even if it has no mass.
Unextracted blocks at the fixed output cost $P_N$ in the
first two cases, using the same one-divisor comparison as in
Probe §3. All the remaining ways of reading the finite
product there have fixed bounds at that output.

For the unique block containing the fixed mass first consider
scalar extraction. Then $r\ge1$, so
$$
  \sum_k q\lambda^{N-k}a_k^r
       \le C q a\sum_{i\ge0}(\lambda L)^i\le C a^2 .
$$
If it remains to $s$, (3) instead costs $P_N a^3$, including
$r=0$, since $\lambda^{N-s}=(a/a_s)^2$. These bounds are
uniform in both fixed sites. Now impose $y_0=x+z'$ for a
fixed offset and count at most $C_d' a^{-4}$ choices of $x$
**once**. This costs at most $P_N a^{-2}$ when a scalar used
at least two masses including the fixed one, and at most
$P_N a^{-1}$ when at least one mass survived. Thus the total
loss in any partition of the original $d$ labels is at most
$P_N a^{-d}$. This count includes a standalone flag scalar at
a different stage. The scalar products are those in the
linear transfer with its original normalization, not products
of separately averaged gauge observables.

Undo $A_j$, use (2), and sum over the polynomially many
offsets of Cores (3), using positivity on the original fields.
This proves (1). Removing the flag throughout gives its
unmarked version.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
