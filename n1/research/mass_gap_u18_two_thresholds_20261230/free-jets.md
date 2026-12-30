# The field-equation count reduces to two free calculations

**Claim.** For every integer $n\ge0$, put $D_n=$ `Label.dim n`,
$N=$ `freeNull` and $d_n=$ `FreeModel.dimF n`. We have

$$
 \tag{1} d_n+\dim_{\mathbb C}(N\cap D_n)=\dim_{\mathbb C}D_n .
$$

The inequality with $\le$ suffices for the application. The all-weight
Lean proof [`PhysicalSector.free_rank_all`](../mass_gap_u18_normalized_sector_20261230/FreeRank.lean)
was contributed in #2121 and incorporated into main in #2126.
[FreeClosed](SectorGap/FreeClosed.lean) applies it directly to the
identical lattice statement and free model. This supplies the
finite samples, a separating lift and the #2105 predicate at all
weights. **The main theorem no longer assumes this inequality.**

An independent proof of the same inequality by Guo Shaoyang and
OpenAI GPT-6.3 Astra is now available in
[#2128](../overlap_free_jets_20261231/README.md). This proof is
useful for comparison. The import here remains the one in #2121,
and the inequality is counted once.

This note gives a separate mathematical proof in the conventions
of the pinned sources. It is submitted for review. The two directions
have different uses. The proof of §5 targets
`FreeSamples.PolynomialTest`, which uses the original `polyDim` and
`Smooth.value`. The theorem `conditional_of_polynomial` accepts this
condition. The slightly more permissive `conditional_of_lift` allows
all free solutions as tests.

* [FiniteRank](SectorGap/FiniteRank.lean) and [FreeSamples](SectorGap/FreeSamples.lean)
  formalize the reduction of the interacting `FieldEquations` to
  the lower bound on the number of independent free readings. The
  [application](SectorGap/Application.lean) calls `from_samples`
  with `FreeSamples.samples`.
* [JetSymbol](SectorGap/JetSymbol.lean) proves invertibility of the
  Weyl coordinates, the determinant identity, the two transverse null
  polarizations, Maxwell and Bianchi at the symbol level, and the
  two projections on the original two-form indices.
  [JetSpin](SectorGap/JetSpin.lean) uses the actual U01 `gammaSpin`
  in both chiralities. [JetPlane](SectorGap/JetPlane.lean) computes
  arbitrary orders of paired derivatives of the homogeneous plane
  polynomials, including the vanishing at unequal orders.
* [JetMaxwell](SectorGap/JetMaxwell.lean) differentiates the complex
  radial potential. [JetFamily](SectorGap/JetFamily.lean) treats the
  finite sums after real-linear projection to the gauge colours and
  complex-linear projection to the gluino colours. [JetData](SectorGap/JetData.lean)
  makes these into tests in the literal `Smooth.Free` type. There is
  no differential equation among the inputs to `Jet.Data`.
* Sections 2–5 give a **paper proof** of that comparison, including
  the nonlinear terms in the original classical evaluation. This part
  for this particular polynomial family has not been fully
  formalized. Section 6 proves the reverse bound on paper.
* [check_free.py](check_free.py) is a separate exact polynomial and
  character check. The verification status of the application is
  [tracked here](replay.md).

The free test in Guo Shaoyang's [#2105 and #2108](../overlap_sector_rank_20261231/RnkClaim.lean)
is the same condition as `Samples`. The comparison
`FreeSamples.independent_iff` uses no sector or interacting limit.
`verify.py` compares the literal propositions at the pinned sources.
The rank criterion asks only for a linear map from the free space into
the labels, injective modulo `freeNull`. Here one can equivalently
specify at most $d_n$ free configurations separating the image in each
weight. For the proposed polynomial realization,
`FreeSamples.finite_polynomials` bounds the number of configurations by
the same $d_n$, with *all* the tests drawn from `Jet.Data`. It shrinks a
separating family without assuming any uniform bound on the number of
monomials per configuration. The existence proof in §5 still matters.
Finite detection by itself does not build the map.

## 1. Why there is a free problem

In the [lattice construction](../lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean),
`Built.dim` identifies the dimension-$n/2$ space of a reconstructed
mixture with the image of $D_n$ under the reading map $R$. By
`Built.ker` its kernel is the subspace of null Euclidean fields.
The [short-distance frame](../lattice_gap_dag_20261229/LatticeDag/Split/Ring/Frame.lean)
is already needed for the ring and the charge argument. Its $J(n,0)$
is a **linear equivalence** from that image to $\mathbb C^{d_n}$.
We use it only after zero energy and label rotations have been obtained.
Rank-nullity gives

$$
 d_n+\dim(\ker R\cap D_n)=\dim D_n.
$$

Consequently $\dim(N\cap D_n)\le\dim(\ker R\cap D_n)$ is the same
inequality at every selected limit. It is precisely (1) with $\le$.
This does not derive a short-distance frame from dimensions.

For each smooth solution $\Phi$ of the actual free equations let
$K_\Phi$ be the kernel of its evaluation on $D_n$. By definition their
intersection is the restriction of $N$. Codimension at least $d_n$
can be witnessed by **at most $d_n$ configurations**, with the full
exterior-algebra value at each. Indeed, if a partial intersection has
insufficient codimension then some $K_\Phi$ cuts it down strictly.
This proves `FiniteRank.exact_test`, including the $d_n=0$ case.
No fixed bound on the number of Grassmann generators of $\Phi$ is
imposed by the definition.

## 2. Two spaces and their grading

Use precisely the following sources.

* [Fields.lean](../lattice_gap_statement_20261229/LatticeGap/Fields.lean)
  defines `Raw` as a free associative algebra. Its letters are ordered
  covariant derivatives of a curvature or a gluino component with a
  colour index. `polyDim n` takes the colour invariants of positive
  weight at most $n$. Passing to classical equivalence identifies
  their image with $D_n$. Passing further to evaluations on
  `Smooth.Free` gives the quotient by $N\cap D_n$.
* [FreeModel.lean](../lattice_gap_dag_20261229/LatticeDag/Split/Ring/FreeModel.lean)
  uses two independent two-spinors $u,v$ (the variables `μ` and
  `μb`). For each colour, order $r\ge0$ and chirality there is one
  letter for each monomial of the following bidegrees.

| Kind | Bidegrees | Parity | Weight |
|---|---|---|---|
| Gluino | $(r+1,r)$ and $(r,r+1)$ | odd | $3+2r$ |
| Curvature | $(r+2,r)$ and $(r,r+2)$ | even | $4+2r$ |

Here weight is **twice** engineering dimension. These are exactly
`Name.Good` and `Name.wt`. Within either parity the different
components, spin monomials and colour slots are independent linear
generators. The [superalgebra](../lattice_gap_dag_20261229/LatticeDag/Split/Ring/SuperAlg.lean)
has the symmetric algebra on the even generators tensored with the
exterior algebra on the odd ones. This follows directly by mapping
generators both ways using the defining relations, with $2$ invertible.
The subalgebra on the listed generators embeds since setting all other
basis elements to zero gives a retraction. In particular there are no
extra relations on these generators. The colour-fixed part of the
positive weights through $n$ is `Low n`, of dimension $d_n$.

We first lift each **individual generator** to a linear combination
of raw letters. On the linearized free jets these combinations will
be independent. There is no need to parameterize the invariant
polynomials by a possibly redundant list of contractions.

## 3. Independent linearized coordinates

Use $\mathbb C$ to test linear independence. We explain passage to
real gauge potentials in §4. The dot product and all contractions in
this calculation are complex **bilinear**. From the
[actual U01 matrices](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean#L76),

$$
 S(p)=\begin{pmatrix}p_3-i p_2&-i p_0-p_1\\
                      -i p_0+p_1&p_3+i p_2\end{pmatrix},\qquad
 \gamma(p)=\begin{pmatrix}0&S(p)\\
                   \operatorname{adj}S(p)&0\end{pmatrix}.
$$

The linear map $S$ is invertible and $\det S(p)=p\cdot p$.
For nonzero $u,v$ take $p=S^{-1}(uv^\top)$. Thus $p\cdot p=0$.
Write $E_{aA}=\sum_\mu S(e_\mu)_{aA}\partial_\mu$. On
$(p\cdot x)^r/r!$, taking $r$ such derivatives at zero produces
$\prod_j u_{a_j}v_{A_j}$. All other orders vanish there.

**Odd generators.** Take a single colour and Grassmann coefficient,
and use the polynomial fields

$$
 \frac{(p\cdot x)^r}{r!}
 \begin{pmatrix}u_0\\ u_1\\0\\0\end{pmatrix},
 \qquad
 \frac{(p\cdot x)^r}{r!}
 \begin{pmatrix}0\\0\\v_1\\-v_0\end{pmatrix}.
$$

They solve the massless Dirac equation since
$\operatorname{adj}(uv^\top)u=0$ and $v^\top(v_1,-v_0)^\top=0$.
The first two components of the first field give $u$ and the
combination $(-\psi_3,\psi_2)$ of the second gives $v$.
Pair the indices in the desired monomial except for its one excess
index. Use $E_{aA}$ on the pairs and the indicated component for
the excess index. Choose an order once for each monomial. The
result on the corresponding family is that monomial, and on the
opposite family it vanishes.

**Even generators.** Choose $w,z$ with
$\det(v,w)=\det(u,z)=1$. Take $S(h)=uw^\top$ for one polarization,
$S(h)=zv^\top$ for the other. In either case $p\cdot h=0$, as
$\det S(p+t h)=0$ for every $t$. The two-form

$$
 f_{\mu\nu}(x)=(p_\mu h_\nu-p_\nu h_\mu)
                 \frac{(p\cdot x)^r}{r!}
$$

is closed and divergence-free. These assertions also hold when $r=0$.
Use the potential

$$
 A_\nu(x)=\frac{1}{r+2}\sum_\mu x_\mu f_{\mu\nu}(x).
$$

Antisymmetry gives radial gauge. Closure and homogeneity give
$\partial_\rho A_\sigma-\partial_\sigma A_\rho=
(2+x\cdot\partial) f_{\rho\sigma}/(r+2)=f_{\rho\sigma}$,
so this is an actual solution of the linear Maxwell equation in
`Smooth.Free`. Transforming both form indices by $S$ gives, with
$\epsilon_{01}=1$,

$$
 \sum_{\mu,\nu} S(e_\mu)_{aA} S(e_\nu)_{bB} f_{\mu\nu}(x)
 =
 \frac{(p\cdot x)^r}{r!}
 \begin{cases}
 u_a u_b\epsilon_{AB},\\
 \epsilon_{ab}v_A v_B .
 \end{cases}
$$

Symmetrize the undotted indices with $A=0,B=1$ for the first
polarization, using the **average** of the two orders. For the other,
symmetrize the dotted indices with $a=0,b=1$. Each projection kills
the unwanted polarization. The two excess indices supply the
quadratic factor. Pair the other indices and take the $r$ derivatives
as above.

For the raw lifts in either construction, replace each derivative by
the corresponding linear combination of **covariant** derivatives
in the chosen order, and the linear two-form by the **actual**
curvature. This gives a linear combination of single raw letters of
the required weight. Its linear part on smooth free solutions is
exactly the coordinate just computed.

At fixed order a linear relation among the coordinates would give
a polynomial vanishing for all nonzero $u,v$. Such polynomials
are zero coefficientwise. The two polarizations, colours, parities
and different orders separate by the constructions above. Thus
at every finite cutoff these coordinates are independent.

## 4. Independence of polynomial readings

All the even coordinates through weight $n$ can be treated at once.
They are independent linear forms on the complex span of the
polynomial radial Maxwell solutions of §3 and their conjugates.
This is a finite-dimensional space because the degrees are bounded.
Its joint evaluation is onto the complex coordinate space. The
space is stable under conjugation and is the complexification of the
**real** span of the real and imaginary parts of these fields. The
Maxwell and radial equations have real coefficients. All real fields
of this form are available through `Jet.Data.even`. A map
$B:\mathbb C\to\mathbb R^3$ can include any linear combination of
real and imaginary parts in each colour.
If a complex polynomial in the even coordinates vanishes on the real
solution space, write it in a real basis of that space. It vanishes
on all real tuples, hence also on the complexification, and is the
zero polynomial by surjectivity.

For the odd coordinates the solutions are complex to begin with.
Use as many Grassmann generators as there are odd coordinates
through this weight, including all colours. For each generator choose
a polynomial solution of Dirac that gives the corresponding unit
coordinate vector. Joint surjectivity again follows from independence.
The resulting linearized odd letters read the individual exterior
generators. All these choices can be made with `Jet.Data.odd`. For
each spinor solution, take its finite list of modes with arbitrary
complex colour coefficients in that slot and zeros in the others.
Concatenate the lists. If a polynomial with exterior coefficients vanished on
all free configurations, each exterior coefficient would vanish on
all real Maxwell solutions, and hence would be zero. This proves
injectivity of the simultaneous **linearized** polynomial readings.
When there are no odd coordinates the same argument uses the
degree-zero exterior component.

## 5. The invariant lift and the nonlinear terms

Extend the letter assignment of §3 linearly to the finite span of
the good generators. For a product of $m$ homogeneous generators use
the following linear lift into `Raw`. If $L_j$ is the raw letter
combination for $x_j$, put

$$
 \mathcal L(x_1\cdots x_m)=
 \frac1{m!}\sum_{\sigma\in S_m}
      (-1)^{\operatorname{inv}_{\rm odd}(\sigma)}
         L_{\sigma(1)}\cdots L_{\sigma(m)} .
$$

The exponent counts reversed pairs in which both letters are odd.
Interchanging two adjacent entries gives exactly the required sign,
so the lift respects the supercommutation relations. In particular a
repeated odd generator lifts to zero. Its image has the original weight
and no constant term. This is a linear lift, with no claim that it
preserves products in the free associative algebra.

Each letter lift acts identically on all colours and the averaging
commutes with colour substitution. On a generator of colour $a$ the
`FreeModel.colour` action has coefficients $R_{ba}$ at colour $b$.
The raw `turn U` action has coefficients $\operatorname{adjColor}(U)_{ab}$.
Use $R=\operatorname{adjColor}(U)^\top$. This belongs to $SO(3)$.
In the [quaternion parametrization](../lattice_gap_statement_20261229/LatticeGap/Checks/Color.lean),
the determinant of `rotR p q r s` equals
$(p^2+q^2+r^2+s^2)^3=1$. Orthogonality is `adj_orthogonal`.
Hence a colour-fixed polynomial lifts into `polyDim n`. Taking its
class gives a label in $D_n$.

Now let $P$ be nonzero in `Low n`, and split it by the **number
of factors**. Let $m$ be its least nonzero length. Scale all
components $(A,\psi)$ of a free configuration by one real $t$.
It is still in `Smooth.Free`. A covariant derivative is
$\partial+tA\times$ and the exact curvature is $t\,dA+t^2 A\times A$.
Thus every lifted letter vanishes to order at least one in $t$,
with first coefficient the linearized coordinate. In the coefficient
of $t^m$ in the evaluation of $\mathcal L(P)$, only length $m$
contributes, with each factor taken at first order. The Koszul sign
of each permuted product cancels the sign used in the lift.
The coefficient is the linearized reading of the nonzero
length-$m$ part of $P$.

By §4 there is a free configuration for which this coefficient is
nonzero. At some real $t$ the full exterior-valued polynomial is then
nonzero. The class of the lift cannot be in $N$. This constructs a
linear injection
$\mathrm{Low}(n)\hookrightarrow D_n/(N\cap D_n)$, with the
intersection understood in $D_n$. This proves the inequality used
in `FreeSamples.bound_iff`. It also shows why it would be incorrect
simply to drop the commutators in the definition of $N$.

## 6. The opposite inequality

Here it suffices to prove that the listed linearized coordinates
exhaust the possible jets. Taylor polynomials at zero suffice. All
equations for the **linearized** fields have constant coefficients,
so each homogeneous piece solves the corresponding equation.

* A degree-$r$ Dirac solution in one colour is determined by its
  restriction to $x_3=0$. The Dirac equation expresses every next
  normal derivative through tangential derivatives since $\gamma_3$
  is invertible. At most $4\binom{r+2}{2}=2(r+1)(r+2)$ coefficients
  are free. These are exactly the odd coordinates of §3.
* For a degree-$r$ Maxwell field strength in one colour split
  $f$ into the two spatial vectors $(f_{i3})$ and
  $(f_{12},f_{20},f_{01})$. Each has zero spatial divergence.
  Closure and the Maxwell equations express all their normal
  derivatives in terms of spatial curls. Their data at $x_3=0$
  determine the jet. For each vector there are at most
  $3\binom{r+2}{2}-\binom{r+1}{2}$ coefficients. Indeed divergence
  onto degree $r-1$ scalar polynomials is surjective by taking a
  primitive in the first coordinate, including the trivial case
  $r=0$. The two vectors give at most $2(r+1)(r+3)$ coefficients.
  Again §3 supplies this many independent ones.
* The radial identity $x^\mu f_{\mu\nu}=(1+x\cdot\partial)A_\nu$
  determines all potential jets. The constant potential is zero.
  Each degree-$j$ term of the potential for $j>0$ uses the
  degree-$(j-1)$ part of the linear field strength.

Consequently every actual derivative at zero occurring in a raw
letter is polynomial in these free coordinates. The weights agree.
A potential with $j$ derivatives has weight $2+2j$, and a gluino
with $j$ derivatives has weight $3+2j$. In Leibniz expansions each
derivative contributes two and each undifferentiated potential
contributes two. Both terms of curvature have weight four.
No constant term is introduced.

The polynomial representation is unique by §4. It respects colour
since the cross product is equivariant for proper rotations and the
jet coordinate choices are the same for each colour. Conjugation by
unit quaternions gives all of $SO(3)$, as follows for example from
the axis and half-angle formula for rotations. Taking transposes
also gives all rotations. It follows that invariant raw polynomials
through weight $n$ read on free configurations as elements of
`Low n`. This proves the other inequality in (1).

## 7. Arithmetic cross-check

For the colour representation use integer torus weights $-1,0,1$.
Even letters contribute symmetric powers and odd letters exterior
powers. At order $r$ the two multiplicities just counted give

$$
 H(t,z)=\prod_{r\ge0}\prod_{a=-1}^1
 \frac{(1+t^{3+2r}z^a)^{2(r+1)(r+2)}}
 {(1-t^{4+2r}z^a)^{2(r+1)(r+3)}}.
$$

The multiplicity of the trivial representation in each finite
coefficient is $[z^0]-[z^1]$, since every nontrivial integral spin
contributes both weights once. Remove weight zero. Then sum
through weight $n$ to get $d_n$.

| $n$ | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Exact weight | 6 | 24 | 69 | 156 | 318 | 636 | 1253 |
| $d_n$ | 6 | 30 | 99 | 255 | 573 | 1209 | 2462 |

`python3 -I -B -W error check_free.py` computes this series with
integer coefficients through weight 32. It checks the first row
against the [earlier evaluation table](../lattice_gap_statement_20261229/check_free_rank.py).
It independently checks the two Weyl blocks, Dirac contractions,
Maxwell and Bianchi contractions, both transformed curvature
polarizations and the quaternion identities over $\mathbb Z[i]$ in
indeterminates. For these tests it doubles $p$ and $h$ to avoid
division. The output for the two-form therefore has a factor four.
Neither a numerical rank at finitely many dimensions nor the series
calculation substitutes for the lifting argument above.
