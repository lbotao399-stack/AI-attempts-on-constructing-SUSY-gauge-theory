# The operator estimate for localized tests

Use $S,G,o$ for a selection, its kernels and its
operations. Write $T_t$ for translation in time.
In this section a mark $p=(V,h)$ has label in a
finite reflection-closed family. The test is compact,
supported at $|x_0|\le\varepsilon/2$ with
$0<\varepsilon\le1$, and supported with margin one
in the spatial cube of width $R$ centered at zero.
Its derivative seminorms of weight zero through order
$r$ are at most one. Fix an admissible $R>4+2a_0$.

## Keeping the two sums intact

A [packet](States.lean) $F$ is any finite list of
positive-time ordered words $u_i$ with complex weights
$c_i$. For a second packet $H=(d_j,v_j)$ put

$$
 [F,H]=\sum_{i,j}\overline{c_i}d_j\,
         S(\Theta u_i\,v_j),\qquad Q(F)=\Re[F,F].
$$

Here $\Theta$ reverses the order, reflects the tests
with conjugation and applies $o.\mathrm{star}$ to the
labels. [Witnesses](Witnesses.lean) identifies these
operations with the relational witnesses of the graph.

[Reality](Reality.lean) uses the
[reflection clauses](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L150-L160)
to show $[H,F]=\overline{[F,H]}$. Double adjoints
can differ from the original labels by null fields.
[Labels](Labels.lean) removes such a difference in
one slot. In the ordered kernel integral a nonzero
product of tests forces distinct points. This gives
the exact equality needed there and also justifies
[common translations](Kernels.lean). The argument
imposes no rule at coincident points.

The diagonal is real and nonnegative for every packet,
in particular for the concatenation with weights
$a c_i,b d_j$. Hence $|[F,H]|^2\le Q(F)Q(H)$.
The proof allows an empty sum and a nonempty sum with
zero diagonal. It needs no positive lower bound on
the norm of a state.

## A sparse growth test

[Geometric](Geometric.lean) proves that if $x_n\ge0$,
$x_{n+1}^2\le x_n x_{n+2}$ and for some fixed
integer $M\ge1$ and $B>0$ we have

$$
 x_{bM}\le C B^{bM}\qquad(b=0,1,2,\ldots),
$$

then $x_1\le Bx_0$. If $x_0=0$ use the inequality at
zero. Otherwise a larger ratio $q=x_1/x_0>B$ forces
$x_n\ge x_0 q^n$ by induction. This contradicts the
bound at a sufficiently large multiple of $M$.

First apply the test to $Q(T_{nt}F)$ for $t\ge0$.
The symmetry $[T_tF,H]=[F,T_tH]$ and Cauchy–Schwarz
give log-convexity. For an individual word the bound
on the diagonal follows from `ReflectionClauses.bounded`
at time $2nt$. Apply Cauchy–Schwarz to the mixed
terms and sum their finitely many bounds. With
$M=B=1$ this proves [contraction](Delay.lean)

$$
 Q(T_tF)\le Q(F).
$$

## Moving the insertion

For $3\varepsilon/4\le s\le\varepsilon$, define

$$
 A_s(p)u=(T_s p)\,(T_{2s}u).
$$

This is a positive-time ordered word. A translation
of the whole integrand shows
$[A_s(p)F,H]=[F,A_s(Jp)H]$, where $J$ reflects
the test with conjugation and acts on the label by
$D.\theta_0$. [Insertion](Insertion.lean) first obtains
this with the continuum adjoint. The
[compatibility premise](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Chessboard.lean#L21-L23)
then allows replacement by $J$ in that slot.

Let $\tau=\varepsilon-s$. The desired matrix element
with a mark between the states at distance $\varepsilon$
is exactly $[T_\tau F,A_s(p)T_\tau H]$ by
[Central](Central.lean). Put $H_0=T_\tau H$ and
$H_{n+1}=A_s(J^n p)H_n$. The adjoint identity gives

$$
 Q(H_{n+1})=[H_n,H_{n+2}],\qquad
 Q(H_{n+1})^2\le Q(H_n)Q(H_{n+2}).
$$

This uses the same sequence of marks in every word
of the packet. [Iteration](Iteration.lean) proves
that the sparse growth test with $B=X^2$ will give
$Q(H_1)\le X^2 Q(H_0)$.

## Packing a subsequence of powers

Choose an admissible time width $\ell>6$ exceeding
a common upper bound for the times of all words of
$H$ by more than one. [Timing](Timing.lean) takes

$$
 M=\left\lceil\frac{\ell}{2\varepsilon}\right\rceil,
 \qquad s=\frac{\ell}{2M}.
$$

Indeed $\ell\le 2M\varepsilon<\ell+2\varepsilon$,
so $3\varepsilon/4\le s\le\varepsilon$. This also
puts every word of $H_0$ strictly in $(0,\ell)$.

At power $n=bM$, each pair in $Q(H_n)$ has $2n$
central marks around the times $\pm(2j+1)s$ for
$0\le j<n$, flanked by two translated outer words.
[Representatives](Representatives.lean) replaces
the adjoints of the central labels on the left by
their $D.\theta_0$ representatives. This keeps the
whole central train in the same fixed label family.
[Repeated](Repeated.lean) and [Packing](Packing.lean)
divide the train into $2b$ strips, each containing
$M$ marks with margin at least $\varepsilon/4$ from
the strip faces. Successive supports have distance
at least $2s-\varepsilon\ge\varepsilon/2$.

By [the centered price](limits.md) and
[Interior](Interior.lean), one such strip costs at most

$$
 X^M,\qquad
 X=\frac{e^{2CR^3} C\,4^K(1+e^{CR^4} C)}
          {\varepsilon^K}.
$$

Here $\ell=2Ms\le2M$. In particular $X$ is independent
of $M,\ell$ and both packets.

The two outer strips contain fixed words translated
by $-b\ell$ and $b\ell$. [Ends](Ends.lean) uses compact
support and strict time order to give each its own
margin, transverse width and derivative bound.
[Outer](Outer.lean) pays each price once. For arbitrary
outer labels, [LinearEnds](LinearEnds.lean) applies span
induction with the same tests and translations at
every power. The class of sequences bounded by a
constant times $(X^2)^{bM}$ is closed under these
finite linear combinations and under the final
[weighted sums](Growth.lean).

We have thus proved $Q(H_{bM})\le C_H(X^2)^{bM}$,
where $C_H$ may depend on the packets and the
chosen parameters, but is independent of $b$.
The sparse growth test eliminates $C_H$.
Cauchy–Schwarz and contraction now give

$$
 |[T_\tau F,A_s(p)T_\tau H]|
 \le X\sqrt{Q(F)}\sqrt{Q(H)} .
$$

The final step [sums localized tests](smearing.md)
while preserving both square roots.
