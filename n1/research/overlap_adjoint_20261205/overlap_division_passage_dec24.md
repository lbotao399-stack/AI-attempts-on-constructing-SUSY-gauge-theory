# An isolated passage in the actual descending gauge transports

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the sparse derivative estimate](overlap_division_bonds_dec24.md)
through **621d368a86fe5ce71a60f5b0ccccc2e2ab383278**,
the [original link law](gauge_weight.md) and
[the prescribed averages](uv20_exact_blocking.md),
blob **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
In the following proof $\beta$ is the fitted
$\beta_{\rm bare}$ of [trajectory (8)](overlap_occupied_trajectory_dec24.md).
By its bands $c y_N\le\beta\le C y_N$ after delay.

## 1. A conditional identity for one bond

Select bonds such that no plaquette contains
two selected bonds. Condition on their complement
in the gauge product **without** the fermionic
factor. At nonzero conditional mass the selected
links are independent, each with density proportional
to
$$
       \prod_{\substack{f\\\mathrm{six\ incident\ faces}}}
                 W_\beta(U_e V_f^{-1})
$$
relative to Haar. The staple $V_f$ uses only the
complement, orienting the face or taking its inverse
so that its trace and collar have the displayed
argument. No conditional independence of the full
dynamical law is assumed.

Take a small fixed radius $r_0>0$ in the metric of
the unit three-sphere. Use one incident staple $V_1$
as center. Require all staples within distance
$r_0/20$ of $V_1$ and $U_e$ within $r_0$ of $V_1$.
On failure at least one of the six plaquette chords
exceeds a fixed positive constant depending on $r_0$,
by the triangle inequality and the chord formula.
Both endpoints of $e$ are then flags after delay.
On success use coordinates $v$ with
$U_e=\exp(\mathrm i v\cdot\sigma)V_1$, where
$\sigma$ denotes the three Pauli matrices.
At fixed successful staple test, restrict the
link law to $|v|\le r_0$ and normalize just this
restriction to a probability density $p(v)$ in
Lebesgue measure. Its probability mass in the
original law will always be restored.

For $r_0$ sufficiently small, the collar is
strictly positive on this closed chart and all
six arguments. The Haar Jacobian is smooth and
strictly positive there. Write $W=-\log p$.
Uniformly in the tested staples,
$$
       c\beta\,1\le W''\le C\beta\,1,\qquad
       \sup p\le C\beta^{3/2}.
                                                                    \tag{1}
$$
Indeed minus the half trace at coincident centers
is $-\cos|v|$, with Hessian identity at zero.
Take $r_0$ small so every Wilson Hessian per
$\beta$ is between $1/2$ and $2$ in this chart.
The remaining Hessians are bounded independently
of $\beta$. The gradient at zero of each
Wilson term per $\beta$ has norm at most
$r_0/20$. Thus, taking the lower Hessian bound
of their sum at least $5\beta/2$ after delay,
the minimum is inside $|v|<r_0/2$. Taylor's
formula and the two Gaussian integrals centered
there give (1) and the lower bound $c'\beta^{3/2}$
in the radius-$\beta^{-1/2}$ ball at the minimum.

Let $O(v)$ be the adjoint transport in either
orientation, $\overline O=\int O p$. Then
$$
  \|\overline O\|\le 1-c/\beta,\qquad
  \int (O-\overline O)F p
       =\int\sum_{\substack{1\le l\le3\\\mathrm{chart\ directions}}}
                         K_l\,\partial_l F\,p,\qquad
                 \sup\|K_l\|\le C/\beta                            \tag{2}
$$
for every continuously differentiable scalar
$F$, also componentwise on extra variables.
For the first assertion use independent $v,v'$
and a unit color vector $u$. Then
$1-\|\overline O u\|^2=
\mathbb E\|(O(v)-O(v'))u\|^2/2$.
On the small ball about the minimum, rescale
by $\sqrt\beta$. The integral of the square
of the linear difference against the two
unit balls is at least $c/\beta$ by the three
adjoint generators. Indeed the differential
of the group chart in left coordinates has
a uniformly bounded inverse, and the sum of
the three squared cross products with a
unit vector is two. The two second-order
remainders cost at most $C/\beta^2$ in
squared norm. Use $\|a+b\|^2\ge\|a\|^2/2-\|b\|^2$
and the density lower bound in those balls.
The estimate for real vectors suffices since
the matrices are real.

For the second assertion take half the integral
of $(O(v')-O(v))(F(v')-F(v))$ under the two
copies. Integrate the second difference along
the segment from $v$ to $v'$. For parameter
$s\in[0,1]$ change variables to $w=v+s z$,
$z=v'-v$ with Jacobian one. The other
convex combination is $w'=w+(1-2s)z$.
The Hessian bound gives
$$
  p(w-sz)p(w+(1-s)z)
        \le p(w)p(w') e^{-c\beta s(1-s)|z|^2}
$$
whenever the two original points are in the
ball. This follows by applying strong convexity
to the two convex combinations and adding.
The norm of each coefficient after factoring
out $p(w)$ is bounded by a constant times
$$
  \int_0^1\int |z|^2 p(w+(1-2s)z)
                          e^{-c\beta s(1-s)|z|^2}\,dz\,ds .
$$
For $1/4\le s\le3/4$ use (1) and integrate
the Gaussian. For $0\le s\le1/4$ change from
$z$ to $w'$, with Jacobian cost at most eight
and $|w'-w|\le|z|\le2|w'-w|$. Integrating
$|w'-w|^2 e^{-c'\beta s |w'-w|^2}$ in $s$
costs at most $C/\beta$. Then integrate
$p(w')$. The last quarter has the same
bound with $1-s$. This proves (2) including
the uniform coefficient bound at the edge
of the truncation. A chart derivative is a
left derivative along a uniformly bounded
Lie direction, and distinct bond charts do
not depend on each other's variable.

## 2. Successive segments

Use a centered coordinate word $T$ of length
$m$ as in bonds §1. Its external coefficient
can include a norm-one matrix element of an
ordered product of adjoint links and any
additional factor of modulus at most one.
Select $b'$ successive disjoint segments of
that product, each containing
$$
                   M=\lceil C_1\beta\log\beta\rceil
$$
selected bonds. Assume every selected bond
is used just once, all other factors depend
only on their complement and no two selected
bonds are in one plaquette. Require distance
at least $20 a^{-1/100}$ between the selected
sets in distinct segments and from the sets
to all word sites. Let $m+b'\le a^{-1/2000}$.
Denote the resulting external coefficient by
$P$. Then for sufficiently large $C_1$,
$$
 \boxed{\displaystyle
    \frac{\left|\int P T\,d\mu\right|}{\mathcal Z}
     \le e^{C_0 V_0}
           [C(1+m)^{13/100} y_N^{\varepsilon/2}]^m
                                         y_N^{-b'/32}.}            \tag{3}
$$
The absolute value is **outside** the
gauge integral in (3). The selected links
in one segment can change orientation and
direction along the passage.

Classify each segment by whether all $M$
tests in §1 succeed. At fixed complement this
is one event on that segment's links. At
success retain the probability of the event
and use the corresponding product of the
restricted laws. If it has zero probability
omit the term. On a successful segment telescope
the matrix product to its product of means,
replacing the selected matrices in order and
retaining every intervening factor. The term
at the $j$th replacement has the preceding
$j-1$ means, the centered $j$th matrix and
the subsequent actual matrices. Apply (2)
at position $j$ to the word. All other
matrices of this term are fixed there.
Consequently the possible operations on
this segment are:

* no derivative and a multiplier of norm
  at most $(1-c/\beta)^M$,
* one derivative and coefficients with
  summed supremum at most
  $(C/\beta)\sum_{1\le j\le M\ {\rm positions}}
                     (1-c/\beta)^{j-1}\le C'$.

At failure leave the segment unchanged and
keep the failure indicator. It is bounded by
the sum of $M$ prescribed flag indicators,
one at the start of each selected positive
bond. These alternatives are on the gauge
product, with the word still **undivided**.
In particular the differentiated entry is
always the original $T$. For multiple successful
segments the product identities are applied
successively. The mixed derivatives are on
distinct variables. No derivative can hit a
kernel, mean or test on another segment.
The chart is inside the positive gauge
support in all these variables, so the
differentiability needed in (2) holds even
at a zero of the Majorana vacuum, by the
Wilson contour and the polynomial identity.

Restore the success probabilities and combine
them with their normalized restricted densities
**before** dropping any indicators. This gives
the original gauge product restricted to the
success events. Keep the chosen flag evidence
for each failure. We may now take absolute
values, bound all matrix multipliers and
drop the success tests in the nonnegative
integral. Apply bonds (2) once to this term.
The number of derivatives plus the number
of prescribed flags is at most $b'$. Thus
the additional cost, summed over all
alternatives in all segments, is at most
$$
       \left[(1-c/\beta)^M+
             C' y_N^{-1/16}+M e^{-c' S_{y_N}^2}\right]^{b'}
                    \le y_N^{-b'/32}.
$$
This proves (3). In particular there is no
factor exponential in the **number of links**
in a long transport from absolute expansion
of the underlying Boltzmann weight.
## 3. The actual digit geometry

Use a product of $m$ individual transported
entries, with $1\le m\le a^{-1/10^6}$.
Their endpoints are the word sites and
the other ends are the prescribed roots
of their cells of widths $h_j$. All cell
partitions are those from the same origin
as in actual blocking §1. The entries
may have arbitrary deterministic spin
and color coefficients of norm at most
one. The paths use the prescribed order
of digits and axes, including the original
thermal signs.

Partition the fine torus into cubes of
side $B$, the least power of three at
least $a^{-1/10}$. Then $B\le 3a^{-1/10}$
and the torus side is divisible by $B$
eventually. Put $D_*=\lceil a^{-1/20}\rceil$.
Say a site qualifies if

1. its own width $h_j\ge a^{-1/8}$,
2. it is at distance at least $10D_*$
   from every face of its $B$-cube,
3. that cube has no other word site,
   counting all the other occurrences.

If one site qualifies, the product $P$
of the entries obeys
$$
       \frac{\left|\int P T\,d\mu\right|}{\mathcal Z}
                        \le e^{C_0V_0} a^{8m} .                    \tag{4}
$$

Indeed a path on any width at least $B$
runs on the grid of edges between $B$-roots
through its digits at places at least $B$,
then stays in the $B$-cube of its word site.
A path on a smaller width stays in that cube
as well, by divisibility. These statements
use the actual lifted paths of length the
sum of their four coordinate displacements.
In particular the part from $D_*$ to $2D_*$
steps back from the qualifying site lies
strictly inside this cube and is read by
no other path. It exists since reaching
the site from its $B$-root requires at
least $10D_*$ steps. Every two positions
on this portion at path distance $l$ are
at periodic maximum distance at least
$l/4$ by monotonicity and the size of the
torus. In particular its distance to every
word site is eventually at least
$20 a^{-1/100}$, allowing one step at
bond endpoints.

Within the portion choose $b'$ consecutive
segments, using every fourth bond for $M$
choices per segment and gaps of
$\lceil 200 a^{-1/100}\rceil$ steps between
segments, with
$$
      b'=\left\lceil\frac{400 m\log(1/a)}{\log y_N}\right\rceil .
$$
For large depth, $4M b'+
\lceil 200 a^{-1/100}\rceil b'<D_*$ and
$m+b'\le a^{-1/2000}$ uniformly in the
indicated range of $m$, since $y_N$ and
$\beta$ are bounded above and below by
positive constant multiples of $\log(1/a)$.
Two bond starts four steps apart on a
monotone path cannot be on the same face,
whose taxicab diameter is two. All the
separation and single-use conditions of §2
therefore hold with all unused bonds left
in the complement. Use (3):
$y_N^{-b'/32}\le a^{25m/2}$, and the
remaining bracket there is at most
$a^{-1}$ after delay. This proves (4)
uniformly also in the number of coarser
digits. It gives no assertion of
cancellation against a further spectator
depending on the selected links.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
