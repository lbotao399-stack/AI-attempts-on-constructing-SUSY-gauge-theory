# A lower test at the given real fit

Fix $s=s_*$ and use the same reference ball as in [row](row.md).
Only the real held-output data there are needed. This is a
conditional use of the unmarked comparison, with no assumption
on the size of the mass coefficient.

## 1. The local price

Assume the actual all-good formula of Odd/charts 367–406,
including the common scalar $u_s^A$, with the regular log $R$
at this stop. Thus
$$
 \mathcal H_s(U)=e^{u_s^A-S_s(U)-I_s(U)}
          E_P(e^R)\bigwedge(1+C_s)\Psi_P .
$$
The gauge action $S_s(U)$ here is distinct from a column.
Keep all winding terms, scalar and kinetic residuals and the
actual common fitted wave. Use the formula on the full-measure
held set. On this ball the assigned packing equals one.
Write $r_{\lambda I}$ for each coefficient, with anchor $o$,
support $X$ and ordered list $I$ of distinct signed coordinates.
Use the original even arrays in the **labelwise** N (119.5) anchored norm with
$h=h_*$ and $b=b_s$. Write $\eta$ for a uniform bound on that
norm on the ball, for example $w_s/500$ under the initialized
Inherited conclusion. A total bound on the log without its anchored norm
does not give the second inequality below. The following
pointwise quantities suffice.
$$
 A=\sum_{\lambda,I}|r_{\lambda I}|h^{|I|}\le V\eta,\qquad
 U_*=\max_a \sum_{\lambda,I:\,a\in I}
                         |r_{\lambda I}|h^{|I|}
                  \le C_{\rm hit}(1+b)^2\eta .                     \tag{13}
$$
To see the second inequality use that all slots lie in $X$,
which includes the anchor. A connected cover by $k$ balls of
radius $b$ gives $\operatorname{diam}X\le 3(1+b)k$.
At distance $r$ from the indicated slot, a fixed anchor thus
costs at most
$\eta e^{-r/(3(1+b))}(1+r)^{-2}$ by the cover and the
farthest-slot weight. At most $80(1+r)^3$ anchors occur
in that maximum-distance shell, also with periodic boundaries.
Consequently $C_{\rm hit}=2880$ suffices, by summing the
geometric derivative and $1-e^{-u}\ge u/2$ for $0<u\le1$.
The anchored moment matters for the power of $b$.

A sharper estimate follows by summing a contracted slot
**before** taking the largest incidence. Let
$h'=(h+G)/2$ with $G<h$ and write $U_c(h')$ for
the sum defining $U_*$ at slot $c$ with $h'$ in
place of $h$. With $C_h=\sup_{k\ge1} k(h'/h)^k$,
$$
  \Xi=\max_a\sum_c |K_{ac}|U_c(h')
        \le \min\{B U_*,C_h\eta\mathcal M(K)\}
        \le C_{L,h} n\eta .                                       \tag{13a}
$$
Indeed fix $a$ and group the sum by the anchor of the
child monomial. At anchor $o$, after using its cover
and slot moment in (13), the sum over all attaching
slots of a given word costs at most $|I|$ times
the supremum for $o$ in (12a), as
$e^{-n_b(X)}(1+d_o(I))^{-2}\le v(d(o,c))$
for every attaching slot $c$. The weight ratio
$(h'/h)^{|I|}$ pays this multiplicity. Sum first
the coefficients at $o$, then the anchors.
This works without a bound on word length.

## 2. A terminal Wick estimate

Use $F,\mathcal U,K,G,B$ from [row §3](row.md). For a complex
bookkeeping variable $z$ define
$$
       f(z)=\langle\Omega_F,\mathcal U^{-1} E_P(e^{zR})
                                    \mathcal U\Omega_F\rangle .
$$
This varies no physical parameter. The key criterion is
$$
 \boxed{ \quad h>G,\qquad 2B U_*\le h(h-G)
       \quad\Longrightarrow\quad |f(1)|\ge e^{-A} .\quad}           \tag{14}
$$
It permits an extensive $A$. It also works with the actual
slot sums and covariance on a particular ball even when
their worst-case estimates are large.

Here is the proof. Expand in occurrences of vertices
$(\lambda,I)$ with the exponential factorial. Evaluate
the ordered Wick polynomial on the concatenated words.
Because all vertices are even, reordering vertices carries
no sign. A pairing graph partitions the occurrences into
connected components, with the signs and weights factoring
over those components. Hence the formal logarithm keeps
connected graphs, also the one-vertex graph for a scalar.
One can truncate the label sums first. Although the
unrestricted Wick evaluation can vanish by a repeated
letter, the connected part may still need repeated
coordinates across different vertices.

For clarity, on any connected pairing assign independent
uniform $[0,1]$ numbers to the intervertex edges. Keep in
decreasing order the edges joining different components.
For a fixed spanning tree and given numbers on it, this
selects exactly that tree when each other edge is below
the minimum along its tree path, up to ties. This follows
by cutting a tree edge or by following the decreasing
order. It also treats parallel edges. Integrating the
unused numbers gives those minima as factors. Thus one
can sum first over spanning trees with an injective slot
choice at each vertex for the incident edges. Extract
each selected contraction with its permutation sign.
Sum the remaining Wick polynomial with the minima on
the cross contractions and diagonal factors one.
Indeed the sign for extracting the fixed disjoint pairs
depends only on their positions. Internal pairs retain
weight one. With tree numbers fixed the matrix of these
minima, including its diagonal, is a Gram matrix of
unit vectors. It is the integral from zero to one of
the partition matrices of the forests above the threshold.
Therefore (12) pays for tree edges and the last paragraph
of row §3 pays $G$ for each remaining letter.

Root the trees at a distinguished occurrence, charging
one more factor equal to the number of vertices. Dropping
this multiplicity later is harmless. The labelled product
with factorial now sums unordered child sets. More
explicitly, a given root with $k$ child subtrees has
factor $1/k!$ when those subtrees are ordered, by the
multinomial assignment of the remaining vertex labels.
Their distinct attachment slots on the parent cancel
that factorial upon ordering the chosen subset. Repeating
this count works also when some monomial labels coincide.

Let $M$ bound the sum for a child branch attached to a
specified parent slot, including that connecting edge.
Start at $M=0$ and increase the permitted tree depth.
Each free slot may carry a residual factor $G$ or one
child. Since a specified signed slot occurs at most once
within one monomial, the next bound for $|z|\le2$ is
$$
  M_{\rm next}\le |z|\max_a\sum_b|K_{ab}|
          \sum_{\lambda,I:\,b\in I}
             |r_{\lambda I}|(G+M)^{|I|-1}
       \le 2 B U_*/h \le h-G                                      \tag{15}
$$
when $M\le h-G$. This is a positive majorant, with no
assumption that the signed sum has a preferred phase.
The root with no parent costs at most $|z|A$.
The bounds are uniform over finite truncations and tree
depths. The connected series therefore converges absolutely
in this tree representation for $|z|\le2$, and at $z=1$
its modulus is at most $A$. Exponentiate the series on
the open disk and compare Taylor coefficients with the
entire function $f$. Summable original label tails pass by
continuity in the finite exterior algebra. This proves (14).
In particular there is no logarithm of an exceptional
packing or of a zero plus pairing.

For the sharper test use (13a). In (15) keep the
sum over $b$ until after summing the incident child
vertices, using $G+M\le h'$. The next cost is at
most $2\Xi/h'$. Thus $2\Xi\le h'(h'-G)$ suffices
for the same conclusion, with $A$ unchanged as an
upper bound.

## 3. Returning to the actual positive pair

In the adapted bra of row §3 and with the quaternionic
orientations of Odd/normalization §2 write
$$
 \bigwedge(1+C_s)\Psi_P=j\,a_F\,\mathcal U\Omega_F,
 \quad j=\det_{\operatorname{ran}P}(1+C_s^\dagger C_s)^{1/2}
 \ge1,\qquad a_F=\det_F(1+Y^\dagger Y)^{-1/2}\ge(c/n)^{6V}.
$$
The last estimate uses the nonzero singular values on the
regular plus overlap and the input gap, with $0<c\le1$.
The mismatching pair is accounted for by the test. Since
$\langle\Omega_F|\mathcal U=\langle\Omega_F|$, the modulus
of the adapted reading at those links is exactly
$|e^{u_s^A-S_s-I_s}|j a_F |f(1)|$. It is nonnegative
before taking modulus by the positive disintegration
in (1) applied to one paired test, and is bounded above
by the full held trace. This comparison holds simultaneously
for all unit tests by continuity on each finite chiral
space after taking a common full-measure set. The adapted
row can therefore depend on the held link. Elsewhere the
complete trace stays nonnegative, even where the assigned
packing cannot be simplified.

Put $E_s=\sup_{\rm ball}(|S_s|+|I_s|)+|u_s^A-u_0^A|$.
Use the original unmarked absolute scalar estimates
$E_s\le C_{L,h}(1+x_s)V$ of Odd/normalization 117–125,
or retain the actual $E_s$. If either (14) or the sharper
test following (15) holds almost everywhere on the ball, Haar mass and (13) give
$$
 D_s:=e^{-u_0^A} T_s\ \ge\
 d_s:=(c' n^{-12})^{4V}(c/n)^{6V}
                    \exp(-E_s-V\eta).                            \tag{16}
$$
Indeed the chart has $4V$ independent Haar bonds with
radius $n^{-4}$ in three dimensions. For the scalar
estimate use the original compensated telescope, including
the bare constant exactly once. There is no microscopic
gauge support lower assumption in (16).

Two sufficient tests, in order of increasing use of
the source geometry, are
$$
 \begin{array}{ll}
 h>G,& 2 C_L n\, C_{\rm hit}(1+b_s)^2 \eta\le h(h-G),\\
 h>h'>G,& 2 C_{L,h} n\eta \le h'(h'-G).
 \end{array}                                                       \tag{17}
$$
The second uses (12a)–(13a) with $h'=(h+G)/2$.
All row constants and the site constant in $G$ are
fixed before delay. Use either test at the **given
real fit**. For the stipulated $s_*$,
$4\tau_0^{-1/2}\le n_0L^{s_*}<4L\tau_0^{-1/2}$
after delay, $x_s=x+O_L(\log x)$ and
$w_s\asymp S_x/x$. With $\eta\le w_s/500$, the second
test includes every allowed $d=3^i$ satisfying
$$
    d\le c_{L,h}\,x^{3/4}/S_x^{1/2}.                               \tag{18}
$$
The first gives the same window divided by $(1+b_0)^2$,
up to fixed constants. The previous small-total criterion
$Vw_s\ll1$ only guarantees a range up to a constant times
$S_x^{1/4}$. In particular sequences with $d$ comparable
to $x^{1/2}$ test a genuine difference between sufficient
conditions. The delay calculation describes how large
a window the common parameters guarantee. It does **not**
vary $x$ with side in an already specified theory.
At fixed fit this window is finite. For larger sides
failure of (17) is not evidence that the physical
reading vanishes.
