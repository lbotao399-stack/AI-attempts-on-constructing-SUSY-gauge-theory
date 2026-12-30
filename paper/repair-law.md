# Why distant repairs can be averaged separately

[November (118.3)–(118.4), pp. 945–947](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=945) · [Transfer of insertions](transfer.md)

The component rule can inspect a large region to find the smallest
priority. Its **law** at a fixed input has a finite dependence range.
The distinction is needed for Lemma 118.7. The argument below checks
the probability calculation, conditional on the repair map having the
locality and retention properties stated on p. 945.

## Deletion weights for four colors

A word is proper if consecutive colors differ. A cyclic word must
also differ at its two ends. Write $B(x)$ for the open deletion
weight, zero on improper words, one on the empty word, and otherwise
the sum of the weights after each possible one-letter deletion.
Positions are counted separately. The cyclic version $B_{\rm cyc}$
has weight two at length two for different colors and uses cyclic
deletions at higher lengths.

For open words $x,y$ of lengths $m,n$, the two identities are

$$
\begin{aligned}
\sum_{\substack{b\in\{1,2,3,4\}\\\text{colors}}} B(xby)
&=2\binom{m+n+2}{m+1} B(x)B(y),\\
\sum_{\substack{b\in\{1,2,3,4\}\\\text{colors}}}B_{\rm cyc}(bx)
&=6B(x)\quad(m\ge1).
\end{aligned}
$$

An improper input makes both sides zero. For proper $x,y$, expand by
the first deletion. Deleting the middle letter gives $4B(xy)$ before
excluding forbidden colors. For each nonempty side one must subtract
$B(xy)$ for a color agreeing with that end. If the two ends agree,
the doubly subtracted weight $B(xy)$ is already zero. For deletions
elsewhere, sum first over all colors in the shorter word. A forbidden
color can now survive only when the neighboring end itself was deleted.
Its contribution is again $B(xy)$ per nonempty side. Thus the total
correction is

$$
(4-2\mathbf 1_{m>0}-2\mathbf 1_{n>0}) B(xy).
$$

For two nonempty sides it is zero. The recursion for the coefficient
of $B(x)B(y)$ is Pascal addition of the coefficients at $(m-1,n)$
and $(m,n-1)$. With just one nonempty side the coefficient increases
by two at each step, starting at four. These boundary values and the
recursion give the displayed binomial coefficient.

For a cyclic word with $m\ge3$ the same two-end correction applies,
now with $B_{\rm cyc}(x)$ in place of $B(xy)$. It vanishes. The other
deletions give six times the sum of the open deletion weights for $x$
by induction. At $m=1$ there are three choices of weight two. At $m=2$
there are two choices of weight six for a proper $x$, and $B(x)=2$.
These verify the initial values.

Summing over one unobserved vertex of a cycle cuts it into an open
path with weight $6B$. Each remaining unobserved separating vertex
splits an open path into two paths, with a factor depending only on
their lengths. Successively summing out all unobserved vertices
gives a constant times the product of open weights of the observed
runs. After normalization the runs are independent. In particular
two disjoint sets with no edge between them have independent
restrictions, jointly for all colors within either set.

## The finite record used by the source

For each allowed nonzero displacement $v$, translation by $v$
partitions the torus into cycles. Use independent cyclic laws on
these cycles and independently for each $v$. Then two restrictions
are independent when no pair of their sites is equal or differs by
$\pm v$ for any such displacement.

Let $r=1000H$ be the source separation and $h=2^4 4!=384$ the order
of the signed permutation group. The periods exceed $2hr$. For each
site $x$ the record reads the displacement colorings up to distance
$hr$ from $x$ and independent marked frames up to distance $h^2r$
from $hx$ on the enlarged torus. All distances here are in the
maximum norm. Number records modulo the simultaneous symmetry action.

Suppose distinct lifts $x,y$ at distance at most $r$ have equal
record numbers. The identifying symmetry gives an affine map $T$
with $Tx=y$ and signed permutation as its linear part. Consecutive
iterates of $x$ are at distance at most $r$, so the first $h$ steps
are visible in the window. The linear part of $T^h$ is the identity.
Repeated use of the identification shows that at $T^h x$ the
displacement colors agree with those at $x$, with their original
labels. A nonzero displacement $T^h x-x$ has norm at most $hr$ and
is among the labels. Its own proper coloring excludes agreement.
The period bound forbids a nonzero multiple of a period in this
comparison, so $T^h x=x$ on the lift.

Write $Tz=Pz+t$ and take the integer vector

$$
z=\sum_{\substack{0\le j<h\\\text{orbit positions}}} T^j x .
$$

It lies within $h^2r$ of $hx$ and is fixed by $z\mapsto Pz+ht$.
The mark there transforms by left multiplication on signed frames
with a charge bit. A fixed mark forces the identity signed frame and
trivial bit. Thus $T$ is a translation of a lattice lift with a closed
orbit, forcing $t=0$, contrary to $x\ne y$.

At distance greater than $3hr$ the radius-$hr$ windows are separated
by more than $hr$. No displacement coloring has an edge between
them. The enlarged mark windows are disjoint as well. Applying the
deterministic numbering to independent restrictions preserves their
independence. This gives the instruction dependence range $c=3hr$.

## From components to one draw

Fix the measured links $U$ and first condition on the Haar site
frames $g$. The marks are gauge invariant, so the components are
fixed by $U$. Suppose the one-record repair $E_\xi$ reads a radius
$b$ window and returns the input on any edge whose window misses
all marks. The source takes the component search radius
$k_0\ge2b+c+1$ and joins marks at distance at most $2k_0+20$.
An edge's two endpoint windows of radius $k_0$ can meet at most one
component, since two marks in them are within $2k_0+1$.

On a component of $m$ marks the least of $m$ independent uniform
priorities has distribution function $1-(1-t)^m$ for $0\le t\le1$.
It is continuous, so evaluating that distribution function at the
minimum gives a uniform draw. The independent symmetry tag of the
selected site preserves the record law. Distinct components draw
independent records.

Only the restrictions of these records within distance $2b+1$ of
their respective components can affect the output, by retention off
the marks. The distance between two such neighborhoods exceeds

$$
2k_0+20-2(2b+1)\ge2c+20>c .
$$

The restriction to any one neighborhood is independent of the
restriction to the union of the rest. Induction gives joint independence.
The separate records restricted to those neighborhoods therefore have
exactly the law of the corresponding restrictions of one common draw
$\xi$. Unconditioning the frames gives the equality in distribution
of (118.4),

$$
W_s(U,\iota)\ \stackrel{\rm law}{=}\ g^{-1}\cdot E_\xi(g\cdot U).
$$

For tests on a set $S$ the right side reads only the input, frames and
instructions in the radius-$b$ neighborhood, with both edge endpoints
included in $S$. Sets separated by more than $\lambda=2b+c$ therefore
have independent repaired restrictions conditional on $U$. A subsequent
tag-dependent reweighting is outside this conclusion.

This calculation checks the sampling law. Construction of the
five-pass map with the prescribed plaquette and retention bounds is
a different assertion. The deterministic SU(2) average in the draft
does not use this sampling law.
