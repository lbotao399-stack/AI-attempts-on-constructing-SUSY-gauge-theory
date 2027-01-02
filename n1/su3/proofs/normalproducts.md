# One subtraction for the two currents and the symmetric stress

OpenAI Codex, 2027-01-01. E15.2. Compare
[the even lifts §§1–3](../../research/overlap_adjoint_20261205/overlap_gap_ward_lift_dec27.md).
Use the products in [auxiliaryjets](auxiliaryjets.md) and
the **base** coefficients of [momenta](momenta.md).
We permit insertions of local equations, including
the cutoff insertions specified there, in the hierarchy.
We keep the derivative declarations of descendants.
The formula after restriction to the unindexed products
is given below.

## 1. Output prescription

Write the list of independent jet sources as $x_v$
and the sources in the complete list as $\eta_{v,j}$,
$j\ge0$, with top $d=b+j$ for $v\in V_b$.
All source expressions are polarized, so every equation
is a finite computation on each given input. Let
$Z^\circ$ be the limiting product before the following
finite change. By auxiliaryjets §4
\[
     Z^\circ[\eta;W_{\rm ext}]= Z[x;W_{\rm ext}],
            \qquad x_v=\sum_{j\ge0}\eta_{v,j}.                      \tag{1}
\]
Use this also for each good component. In a marked
divergence $\xi$ of momenta (3) use the ordinary
current or stress with $j=0$. In $X$ on the incident
list $A$ use the underlying base labels and homogeneous
test derivatives, expanding every derivative of
a product, including the variation profile.
For each field term of weight $b$ and derivative
order $k$ replace the output $v$ by
\[
     v[j],\qquad
     j=w'_A+s-b-k,\qquad
     w'_A=4+\sum_{i\in A}(d_i-4).                                  \tag{2}
\]
This is an integer by the parity of the output and
nonnegative by contacts (2) at base weights. There
is no mod-four assumption. In particular an orbital
translation on a single slot preserves its index.
Call the result $X^\circ$ and keep $b_{\rm num}^\circ$
equal to the base numerical right side at $x$.
Each replacement uses only $A$ and the variation.
A plateau calculation may be made by specializing
the profiles after these operations.

Thus $\mathfrak d^\circ Z^\circ=b_{\rm num}^\circ Z^\circ$
where $\mathfrak d^\circ=\partial_\xi-\partial_{X^\circ}$.
Indeed any output in (2) differentiates (1) exactly
as its base label. This choice of the equation
terms can also be implemented before taking limits.
In the complete changed coordinates below it is
important to implement this choice **before**
transport by the finite change. The extra insertion
relative to the base coefficient in (2) is precisely
the completed (2) of auxiliaryjets, zero beside the
whole product by (3) there. The difference of
two choices before the finite change therefore
annihilates that hierarchy. No assumption that
the difference vanishes *after* the finite change
is made.

## 2. The numerical change

For a nonempty indexed list $I$ set
\[
   u(I;p)=[W(I_{\rm base};p)]_{\le w'_I},\qquad
   Z'=e^{-u}Z^\circ .                                                \tag{3}
\]
Use the Taylor polynomial at zero on the conserved
plane, zero for a negative bound, with $u$ zero
also on the empty list. Odd terms vanish and all
singletons vanish by momenta §2. This is one numerical
change in both directions, the inverse having opposite
sign. A coefficient of its exponential on joint
tests inserts $-u$ on any collection of disjoint
blocks, with the original product elsewhere and
the field shuffle. The factorial cancels the orders
of the blocks. Derivatives are on the original slots
before the block restrictions. No choice depends on
any other block. A derivative on a slot declared
in advance can be pulled through the prescription
because its order increase equals the degree of its
momentum multiplier.

In the basis $v,\mathsf n_j(v)$ the inverse linear
expansion to $v[j],v[0]$ never increases top.
Each block therefore has order at most the incoming
budget. In particular on ordinary physical sources
the change is **exactly** $[W(I;p)]_{\le w_I}$
with their original weights. It never grants a higher
degree to a lower-weight product. It factors across
positive gaps and transports the reflected form by
an invertible triangular map on each side by momenta
§2. The same finite expression is applied to the
corresponding cutoff products after their scalar
subtractions. The numerical integrals may be used
literally, or as (6) of many by its smooth mesh
estimate. Only the constant source in the exponent
is changed, with all position markers retained.

For a nonempty spectator list $I$ write $h=w'_I+s$.
A component of $\xi$ with $l$ internal profile
derivatives has weight $3+s-l$ before derivatives.
For a current this is immediate from the minimum
odd weight. For stress the only possible unspent
unit would require a neutral even-rank tensor of
weight three. The neutral vector and the two
charged scalars give none. This applies to the
centered symmetric prescription of momentum §1,
including its actual profile derivatives of $R$.
Thus the list on the insertion side has budget
$h-1-l$ with $1+l$ derivatives outside. On the
output side of (2) the list has budget
\[
        b+j+\sum_{i\in I\setminus A}(d_i-4)=h-k .                 \tag{4}
\]
For a homogeneous multiplier $P_k$ of order $k$
on the plane and a linear momentum substitution $L$,
\[
        [P_k W(Lp)]_{\le h}=P_k[W]_{\le h-k}(Lp)
\]
by homogeneous expansion. Here $L$ includes the
variation momentum in the sum for the new slot.
Apply this identity to momenta (3) on the base
lists. Since the entire number has order at most
$h$, we obtain
\[
      \mathfrak d^\circ u=b_{\rm num}^\circ,\qquad
                  \mathfrak d^\circ Z'=0 .                         \tag{5}
\]
The empty spectator equation follows by centering.
In particular the same computation removes the
numbers for nonconstant profiles and for repeated
insertions in both chiralities. It applies in each
sector and beside any admitted separated exterior
because the numerical right side was independent
of them. The functional on the original vacuum
still uses its original mixture.

## 3. Restriction and the numerical equation

For an equation insertion $\mathsf n_j(v)=v[j]-v[0]$
the exact reduction in this prescription is
\[
 \partial_{\mathsf n_j(v)} Z'
         =-(\partial_{\mathsf n_j(v)}u) Z',\qquad
 (\partial_{\mathsf n_j(v)}u)(I;p)=
       \left([\,\cdot\,]_{\le b+t+j}-[\,\cdot\,]_{\le b+t}\right)
                W(v,I_{\rm base};p),
 \quad t=\sum_{i\in I}(d_i-4).                                    \tag{6}
\]
This follows by subtracting the two derivatives of
(3) since the derivatives of (1) agree. In particular
(6) is independent of which operation requested
the equation, including when several equations occur.
One may expand (6) on all subsets or take the indicated
derivatives with the other sources already present.

For $j_i=0$ in the initial list, replacing each output
by its base part **and** its equation gives exactly
the negative missing Taylor degrees on the right
of the unindexed identity. For an incident block
of drop $\ell=w_A+s-b-k$, a term has the multiplier
$-P_k([W]_{\le h-k}-[W]_{\le h-k-\ell})(Lp)$.
Its largest degree is $h$, as allowed on the
original distinguished list. In particular a drop
of one must keep the last homogeneous degree.
This also describes the prescription with no
new independent variables in the external tests.
An output test of an equation then means precisely
the contact operation (6), realized on the physical
polynomial as in auxiliaryjets. Forgetting that
operation by setting all separated zero fields
to zero inside products would not give (5).
We make no claim of a pure derivation on an
arbitrarily fixed minimal jet complement with
all equation insertions forbidden.

## 4. Repeated operations

Write $D_i=\xi_i-X_i^\circ$ with odd parameters
included. On the complete source space the operators
in (5) have commutator
\[
       [\partial_{D_1},\partial_{D_2}]
          =\partial_{\partial_{D_1}D_2-\partial_{D_2}D_1}.           \tag{7}
\]
The second source derivatives cancel by the marked
shuffle. Equation (7) is again a derivation killing
$Z'$, with every earlier test still present. Iterate
before removing parameters. Restoring field order
gives the anticommutator on odd rows. For repeated
divergences differentiate (5) with all later
distinguished tests marked. Each right side consumes
the distinguished position and at least one further
label, returning one output. Thus it terminates and
all orders agree by differentiation of the same
coefficient. For the translated action, $\partial$
in the common direction distributes over each
block of (3), and a numerical block integrates
a total derivative to zero. Hence the plateau
translation remains (4) of nested. Across separated
shells the changes factor. The single-current
action of tensor §3 and both ordered improvements
therefore still give nested (5) on the transformed
words. These statements are on the functional.
They do not identify the vector fields of (7)
modulo equations by just their values on a
single field. Their full reductions use (6)
and the order-independent reductions of nested
§1 conjugated by (3).
