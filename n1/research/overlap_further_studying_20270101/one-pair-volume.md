# The separated volume law at every fixed order from one neutral pair

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Keep the massless all-AP selection,
physical hypotheses and limits of [Volume law](volume-law.md)
and [Slab moments](slab-moments.md). Use one fixed radial smooth
nonnegative unit-integral bump supported in a ball of radius $a$.
Use the same calibrated marks in the two notes. Write $S_x$ for
this chiral mass at center $x$, $\overline S_x$ for its reflection
in a coordinate plane through $x$, and $B_x=(S_x+\overline S_x)/2$.
They have vacuum functions $v,v,v$ with $v^2=\xi\ge0$ real. At finite
period these are different fields. The arguments use the fixed-period
reflection, translation and proper signed permutation symmetries of
their separated readings. We use indices and phases consistently
with [Neutral test §1](neutral-test.md).

## 1. Result

Write $J_k$ for the separated integral of Volume law (2) with
fixed exclusion distance larger than $2a$. Define the one number
at each period
\[
                   G_L=\omega_L(\overline S_0 S_{(L/2)e_1}).       \tag{1}
\]
The cutoff is already removed at this period. The same number
can be tested before the limit with a reflected pair centered
a quarter period from the plane, using a plane displacement of
at most one mesh. It uses **index zero only**, by the two
opposite mass marks of Neutral test (1). There is no subtraction
of a coincident coefficient. Then
\[
 \begin{split}
    &0\le\liminf J_k\le\limsup J_k\le\xi^k,\qquad
                    0\le\liminf G_L\le\limsup G_L\le\xi,\\
    &\boxed{\quad G_L\longrightarrow\xi
      \quad\Longleftrightarrow\quad J_1\longrightarrow\xi
      \quad\Longleftrightarrow\quad
                     J_k\longrightarrow\xi^k\text{ for every fixed }k\ge1 .
            \quad}                                                 \tag{2}
 \end{split}
\]
In fact when the first condition holds, convergence of the
$2k$-point chiral reading is uniform on tuples with mutual
time separations at least $\delta L$ in any one chosen axis
for each fixed $\delta>0$. We never assume decay of a
current with a growing number of spectators.

In the notation $\lambda=2c/V$ of Volume law, for $\xi>0$
the first condition gives
\[
 \frac{2R_0R_2}{R_1^2}
      =1-\frac{2}{3}\left(\frac{\xi}{\xi+\lambda}\right)^2+o(1).
                                                                    \tag{3}
\]
It also gives the full formula there for each fixed sector.
In particular $c/V\to0$ and (1) tending to $\xi$ suffice for
$R_k R_0^{k-1}/R_1^k\to2^k/(2k)!$. The two tests refer to
a local same-sign pair and a distant opposite-sign pair.
Neither test is evaluated by the argument.

## 2. The two-point implication

Use Slab moments (1) on distinct time slabs to obtain the upper
bounds in (2). Indeed outside the set of tuples with all time
distances at least $\delta L$ the normalized volume is at most
$2\binom{2k}{2}\delta$. On the separated part of that set
the integrands have a uniform bound by Volume law §2, because
the subtraction has no support there. Let $\delta$ decrease
after the two limits. The lower bounds use saturated positivity
for the chiral readings and reflection for (1). These arguments
also cover $\xi=0$.

For the real field put $K_L(t)=\omega_L(B_0 B_{te_1})$ on
$2a<t<L-2a$. It is nonnegative, symmetric about $L/2$ and
convex there. Reflection Cauchy–Schwarz for times $t/2,s/2$
gives the geometric midpoint inequality, which implies the
arithmetic one. Symmetry uses translation and even parity.
In particular its minimum is $K_L(L/2)$. For each fixed
$\delta>0$ Slab moments §3 gives uniformly on
$[\delta L,(1-\delta)L]$
\[
       K_L(t)=\omega_L(\overline S_0 S_{te_1})+o(1)
             =\omega_L(S_0 S_{te_1})+o(1),\qquad K_L(t)\le\xi+o(1).
                                                                    \tag{4}
\]
Thus (1) tending to $\xi$ implies uniform convergence to $\xi$
on every such interval. This holds on every axis by the box
symmetries.

For the converse from $J_1$, the transverse separation $y$
is arbitrary. Reflection halfway between the two times bounds
\[
        |\omega_L(S_0 S_{te_1+y})|\le K_L(t)+o(1)
\]
on the same interval: one may first replace both fields by
$B$ by Slab moments (1), and use the two equal reflected norms.
If $G_L\le\xi-\epsilon$ along a subsequence, (4) and convexity
between $L/4,L/2,3L/4$ give a deficit at least $\epsilon/3$
on $[3L/8,5L/8]$ eventually. This contradicts $J_1\to\xi$
by the previous small-exceptional-volume bound with $\delta$
arbitrarily small. Thus the first two conditions are equivalent.

## 3. Moving one mark transversely in an arbitrary word

Assume (1) tends to $\xi$. Use real masses by Slab moments §3.
Keep all first coordinates at pairwise circular distances at
least $\delta L$. A change of just the second coordinate of
one mark costs $o(1)$, uniformly in the positions of the other
marks. We prove this even for arbitrarily large fixed word length.

First take a second-coordinate displacement at circular distance
at least $L/5$. Place the difference of the two real masses in
one slab perpendicular to axis 1, the other marks singly in their
own slabs, using the fixed dyadic $m$ of Slab moments §1. Bound
by the product of the corresponding roots. The spectator roots
stay bounded. For the difference use its filled pattern, and
apply the successive endpoint inequalities of Slab moments §2,
with first gap parameter $h$. Each final window is an expectation
of a product of $m$ differences between two columns. These lie at
the **same** two second coordinates for every factor, since the
reflections are in axis 1. The windows are fixed in this axis
at fixed $h$, with separations at least $h$ for $h$ large.

Expand the product into its $2^m$ choices of columns. In each
summand apply Slab moments §4. If the counts in the two columns
are both even the replacement gives $\xi^{m/2}$. If both are
odd it gives $\xi^{(m-2)/2}$ times the on-axis real two-point
function at the transverse displacement. The representatives
of both columns can use first coordinate zero and the same
remaining transverse coordinates. By (4) their two-point
function tends to $\xi$. Thus all summands have the same
limiting value, first in $L$ then in $h$, while the signed
sum of their coefficients is zero. More explicitly the upper
limit of the absolute error from each replacement tends to
zero in $h$, independently of the macroscopic displacement.
This proves the difference bound. For any shorter displacement
introduce an intermediate coordinate at circular distance at
least $L/5$ from both endpoints. The two forbidden intervals
have total length at most $4L/5$. The triangle inequality
finishes the proof. The other transverse coordinates can be
treated one at a time.

## 4. Removing a pair

For $2k$ macroscopically time-separated real masses choose any
two of them. By §3 put this pair at transverse position zero
and the remaining marks at second coordinate $-L/4$, all with
third and fourth coordinates zero. Leave every first coordinate
unchanged. Write $U=B_i B_j-\xi$ for the distinguished pair less
its proposed value. Reflect across the plane at second coordinate
$-H$ with $H>a$ large and fixed. The pair and all other marks
are on opposite sides, with their supports strictly inside.
Reflection positivity bounds the insertion of $U$ by its reflected
norm times that of the remaining word. The latter stays bounded:
its reflected and original marks are a macroscopic distance apart
in the second coordinate, and the marks on each side are separated
in the first. Use the multiple-cell bound of Limits §4 exactly as
in Volume law §2. This bound can be chosen independently of fixed
$H$ in the large-$L$ upper limit.

In the squared norm of $U$ the four-field term is a product of
two columns of height $2H$ along axis 2, at macroscopic separation
along axis 1. By Slab moments §4 this term tends to $\xi^2$
in the ordered sense, $L$ first and then $H$. The cross terms
are $-\xi$ times two on-axis pairs at the first-coordinate
separation, hence tend to $-2\xi^2$ in sum by (4). The last
term is $\xi^2$. The squared norm therefore tends to zero.
The original insertion after relocation was independent of
$H$, so its large-$L$ upper limit is zero. Removing successive
pairs proves the claimed uniform result. Replacing $B$ back by
the pure $S$ and integrating with the exceptional-volume estimate
of §2 proves (2). Equation (3) follows from Volume law (3).

The difference between local and macroscopic information is
essential. For instance, on an auxiliary circle of length $L$
take propagation with eigenvalues $1,\exp(-t/L)$ over distance
$t$ and field matrix interchanging the two basis vectors.
Normalize by the trace at $L$. This gives even reflection-positive
word moments by the matrix trace inner product on a half-circle.
Every fixed two-point separation has limit one, whereas the
antipodal pair is $2e^{-1/2}/(1+e^{-1})<1$. This example only
tests the inference from fixed distances and reflection. It
does not satisfy all the gauge-theory hypotheses.

[Checks](test_np_slab.py) treat the filled-pattern translation,
the endpoint recursion, both column parities, and finite transfer
matrices with and without saturation.
