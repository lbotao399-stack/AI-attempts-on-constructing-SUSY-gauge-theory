# Independent spectral heights at a growing number of measured rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2 with C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input 9e1d4f5f01d42c6e158c5bd5df8c0705ab383d42](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/9e1d4f5f01d42c6e158c5bd5df8c0705ab383d42).

Use the real sequence and either application in [Law](law.md),
separately. The input for the new estimate is
[Ordinary (1)–(2)](ordinary.md) at
**a104b3cb954367330c0b90c4077dd4bc1035c816**.
The external files are unchanged on
[the integration base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a002e87657453c850337ec0c5d6a2112a4485110).

## 1. The assignments and the two bounds

At the measured birth $t$ of Law take the $b$ ordered
ordinary microscopic rows of Ordinary, with all their
physical factors, and all $12V_t$ unfiltered output
slots. On $k$ specified ordinary rows, $1\le k\le b$,
replace each such row $f$ by $f E_c$ with an independent
label $c$ for each occurrence. As in
[Source §1](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md), $E_c$ is the whole
spectral projection at singular value $c$ of $D$,
including its kernel. The massive heights $d_c$ give
the same decomposition. Write $T^m_{I,t}(\mathbf c)$
for this unscaled centered coefficient ket of Law (3)
at the tuple of assigned heights. We take the **sum of
norms**, before the original and auxiliary gauge
integrals. On the original plateaux put
$\varepsilon=10^{-9}$ as in Ordinary and take any fixed
$C'>0$. Then, after delay, for every $b,k$,
$$
\begin{aligned}
 e^{C' V_t}
 \left[\sum_{\substack{\mathbf c\\\mathrm{height\ assignments}}}
           \|T^m_{I,t}(\mathbf c)\|\right]_m
 &\le [C(1+b)^{9/10}]^b
 \min\left\{
      a^{1/3000}(y/\rho)^{b/2},
      a^{\varepsilon/2}(y/\rho)^k
      \right\}.                                                     \tag{1}
\end{aligned}
$$
Moreover on the entire range
$$
                1\le k\le
 \left\lfloor \frac{\log(1/a)}{6000\log(y/\rho)}\right\rfloor
$$
the stronger estimate is
$$
 e^{C' V_t}
 \left[\sum_{\substack{\mathbf c\\\mathrm{height\ assignments}}}
        \|T^m_{I,t}(\mathbf c)\|\right]_m
       \le a^{\varepsilon/2}[C(1+b)^{9/10}]^b .                      \tag{2}
$$
This count tends to infinity by Law (1)–(2). The
number $b-k$ of other measured ordinary rows is
unrestricted in both assertions. The norm is still
taken **after** the actual path and profile sums
within each row. The physical centered scaling only
decreases these bounds.

## 2. One integrated pair and pointwise bounds on the others

Take one chiral component $f$ of a measured row, with
its paired row $f'=\bar f J_{\rm spin}$ and chirality
sign $\sigma$. By [Source (5)](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md) and
Ordinary (2) at degree two,
$$
 0\le [P_m(f)]_m\le [P_{m,t}(f)]_m
   =[\langle\xi_t,\sigma T^m_{(f,f'),t}\rangle]_m
   \le C a^{1/1000}.                                                \tag{3}
$$
This is exactly a complete-line test. In particular
there is **no** spectral multiplier or held path
spectator inside the signed argument for (3).
With $\mathbb E_m$ the physical probability including
the one factor $p_m$, [Source (4)](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md)
now gives
$$
 \mathbb E_m\sum_{\substack{c\\\mathrm{heights}}}|A^m_c(f,h)|
       \le C a^{1/2000}\sup\|h\|/\sqrt m .                          \tag{4}
$$
Here $A^m_c(f,h)=fE_cK_m C^{-1}h^T$ is the unscaled
centered contraction at one height and $h$ can be
another measured row or any one output row on the
same history. Resolve both chiralities by the triangle
inequality. If both ends are assigned, only equal
heights contribute, by $CE_c=E_c^T C$ and the
commutation of $K_m$ with the projections. Thus
there is still only one height sum on that pair.

For all other pairs use the pointwise bound
$\sum_{\substack{c\\\mathrm{heights}}}|A^m_c(f,h)|\le\|f\|\|h\|/m$,
also valid on an unassigned pair by summation.
By [AP Raw (3)](../overlap_ap_raw_dec25.md),
each ordinary argument costs at most
$C_d\sqrt{y/\rho}$ after division by $\sqrt m$,
and each output argument costs at most
$\rho^{-1/2}\exp(C S_y(1+\log y))$, where
$S_y=\exp((\log\log y)^2)$. On a fixed plateau
the latter bound taken to power $12V_t$, times
$2^{12V_t}e^{C' V_t}$, costs less than $a^{-\delta}$
eventually for every fixed $\delta>0$. Indeed its
logarithm is bounded by
$$
 C_{d,C'}\sqrt{\log y}
       \{1+\log(1/\rho)+S_y(1+\log y)\}
$$
and its ratio to $\log(1/a)$ tends to zero by Law (2).
Any fixed additional factor
$\exp(C V_t\log(2+V_t))$ is allowed in this price.

It is useful to absorb the period dependence of $C_d$
in the measured row estimate only when needed. The
square budget for the tree and the bounded norm of each
extra path type in AP Raw (3) give $C\sqrt y$
independently of $d$ since $1+J\le C y$ after the
period onset. The local rows have a fixed compact
support with at most $C_{\mathcal B}a^{-4}$ sites
and per-site bound $C a^2\sqrt y$ before $\sqrt a$.
Thus the constant per ordinary slot in (1)–(2)
depends on the fixed test class, with no growth in $d$.

## 3. Full and partial Pfaffian expansions

We work first on one monomial in the output, with
$q\le12V_t$ occupied slots. An odd total degree
vanishes. Otherwise the coefficient is $p_m$ times
the Pfaffian on these $b+q$ rows. The vacuum factor
is retained just once.

Expand all pairs, distinguishing the edge at the
first assigned row. For each pairing take (4) on
that edge and the pointwise bounds of §2 elsewhere.
All height sums then factor over the touched pairs.
We allow an extra factor $\sqrt{y/\rho}\ge1$ for
the first endpoint. There are at most
$(1+b+q)^{(b+q)/2}$ pairings. For nonnegative
integers $b,q$,
$$
 (1+b+q)^{b+q}
        \le 2^{b+q}(1+b)^b(1+q)^q .                               \tag{5}
$$
Indeed $x\log(1+x)$ is convex for $x\ge0$, so
use its values at $2b,2q$ to bound its value at
their midpoint. Sum over output monomials in place
of taking the smaller Hilbert norm. Equation (5)
and §2 cost at most $a^{-1/6000}$ beyond the
ordinary factors $[C\sqrt{1+b}]^b(y/\rho)^{b/2}$
after delay. This proves the first bound in (1).

For the second bound stop the expansion as soon as
every assigned slot has a partner. More precisely,
expand on the first remaining assigned row in the
original order, removing it and its partner at each
step, and stop when no assigned row remains. The
unmatched block is an **uncut Pfaffian**. If $p$ pairs
were exposed and $i$ ordinary slots remain, then
$$
        p\le k,\qquad b-2k\le i\le b-k,\qquad
                        2p\le b+q-i.                                \tag{6}
$$
The order rule is unique on each partial matching.
For a chosen set of $2p$ vertices the number of
matchings is at most $(1+b+q)^p$. There are at most
$2^{b+q}$ such sets in total. By division of (5)
by $(1+b+q)^i$ the combined degree price, including
Ordinary (1) on $i$ surviving slots, satisfies
$$
 (1+b+q)^p(1+i)^{9i/10}
 \le 2^{(b+q)/2}(1+q)^{q/2}(1+b)^{(b-i)/2+9i/10}
 \le 2^{(b+q)/2}(1+q)^{q/2}(1+b)^{9b/10}.                         \tag{7}
$$

If $b\le2k$, the first bound in (1) already gives
the second since $y/\rho\ge1$. Otherwise $i\ge1$.
On the exposed pairs the pointwise bounds cost at
most $(y/\rho)^k C^b$ times the output price of §2.
The absolute coefficient of the remaining monomial
**times** $p_m$ is bounded by the norm of the whole
unassigned ket on the $i$ ordinary slots. Thus the
integrated bound uses Ordinary (1) at that order,
with $a^{\varepsilon i}$. No pointwise bound on
this last ket and no second vacuum factor enter.
The output prices including (7) are absorbed in
$a^{-\varepsilon/2}$ by §2. This proves (1).
All norms were taken prior to any cancellation
between distinct assignments.

To prove (2) in the range $b<3k$ the loss of the
first estimate in (1) satisfies
$$
           (y/\rho)^{b/2}\le a^{-1/4000},\qquad
            1/3000-1/4000=1/12000>\varepsilon/2.
$$
For $b\ge3k$ retain $i\ge k$ in (6). After delay
$y/\rho\le a^{-\varepsilon/4}$ by Law (2). The
product $a^{\varepsilon i}(y/\rho)^k$ costs at
most $a^{3\varepsilon i/4}$. Use §2 now with
$\delta=\varepsilon/4$ for the output prices.
This proves (2). All delays are independent of
the degrees and of the chosen assignment subsets.

## 4. Joint measured readings

The quantity in (2) allows any sharp coarsening, even
on joint tuples with the cells chosen measurably on
the gauge draw. Summation after restriction, or
multiplication by any measurable scalar of modulus
at most one on the tuple and draw, cannot increase this bound. It includes
simultaneous low and high cells and both Weyl blocks.
Nonzero coefficient patterns involving repeated labels
are evaluated before identifying the copies.

Take any fixed total radii in the ordinary and equation
lists and use the prescribed current and pair radius at
$t$. Allow the auxiliary evaluations through a fixed
finest level $s$ at fixed total auxiliary radii as in
[AP Radius §1](../overlap_ap_radius_dec25.md). On ordinary
arguments in the centered ket one can
make the assignments of §1. On the nonspectral factors
leave the **same** original contacts in both readings.
For clarity, expand the joint product by the label
subsets entering the centered ket, with the actual
source order of [Paths §2](../../mass_gap_d01_vanishing_sea_mass_20261229/paths.md).
An ordinary occurrence used in an equation contact,
a shared birth or a fine unit contact is not counted
as a resolved centered occurrence. An output pair
and the incident equation on the output are also
unfiltered. No projection is inserted into an equation
subtraction. The comparison discards only terms with
at least one resolved centered occurrence. Terms with
no such occurrence are identical. The empty word,
saturation convention and normalizing vacuum stay fixed.

The absolute sum on the discarded terms, retaining
the full history and all assignments, is at most
$C_R a^{\varepsilon/4}$ after the period and class
delay in any of the following cases.

1. Use the original radii and at most the count of (2)
   per list, choosing the subset in any way or summing
   over all such subsets.
2. Allow every count. Give each resolved occurrence
   the additional radius factor $\rho/y$, leaving
   all other radii fixed.
3. Resolve every ordinary occurrence in the centered
   ket and give each of those occurrences the factor
   $\sqrt{\rho/y}$.

For case 1 use (2), and for cases 2 and 3 respectively
use the second and first estimates of (1). At each
ordinary degree $b$ summing over the possible subsets
costs at most $2^b$. For radii with sum at most $R$
the total weight of the size-$b$ subsets of labels is
at most $R^b/b!$ by expansion of the $b$-th power.
Consequently the centered part costs at most
$$
 a^{\varepsilon/2}
 \sum_{\substack{b\ge1\\\mathrm{ordinary\ degrees}}}
              \frac{(2CR)^b(1+b)^{9b/10}}{b!}
 \le C_R a^{\varepsilon/2}.
$$
The last series converges by the ratio test. These
statements include the unitary signs of moving an
inserted operator past the remaining output slots.

The absolute coefficient norm is submultiplicative
for products on disjoint label subsets with the same
radii. For output multiplication by the incident
forms use their exterior operator bounds in
[AP Raw (3)–(6)](../overlap_ap_raw_dec25.md). The
joint noise and mixed exponential costs at most
$\exp(C_{d,R}\sqrt y)$ by its skew Gram bound.
The fine ordinary unit factor can be included by a
direct sum in that same bound. The extra output
exponential terminates through $12V_t$. Its log cost
is at most $C_{d,R}(1+\log y)^{3/2}S_y$. These prices
are pointwise, including the shared-noise matrix
before any observation. Thus they can be used **after**
(1)–(2), which have already taken variation. The
factor $e^{C' V_t}$ permits the original masked
operators of [AP Radius §3](../overlap_ap_radius_dec25.md).
Take their reference coefficients on the same data
in both readings. For simultaneous later unfiltered
auxiliary evaluations use the ordered row bounds
of AP Raw §3, acting on both ends of each incident
form. Bounded gauge observations and the gauge
exponential of [AP Graphs §1](../overlap_ap_graphs_dec25.md)
add only the fixed budgets. All these logarithmic
costs divided by $\log(1/a)$ tend to zero. Pay them
with $\varepsilon/4$ as stated.

Finally the exact pullback of
[AP Continuation (1)](../overlap_ap_continuation_dec25.md)
uses a single ordered list, its shared increments and
the remaining radii. Put the projections on the actual
microscopic ordinary arguments **after** pulling the
list back. Use case 1 on the total resolved count on
the union, or cases 2–3 on its indicated radii.
Pushforward of the resulting measure cannot increase
variation, so this estimate is uniform over the
allowed observation depths. There is no assumption
that a fine spectral projection commutes with blocking.

These conclusions do not supply an order-independent
fixed radius on arbitrarily many independent height
slots. They concern the elementary measured rows.
They do not delete the retained $B_t$ arguments
or replace the sharp comparison on physical composite
rows by one on elementary rows alone.
