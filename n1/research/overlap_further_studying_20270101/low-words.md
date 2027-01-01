# A fixed set of types of lattice insertions for arbitrarily high fields

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the massless AP selection and field
hypotheses of [First §§1–2](../overlap_adjoint_20261205/reduced_differential_20261228/First.md),
including zero energy, its common schedule and analytic inputs.
All limits of measurements are first the cutoff at fixed period and
then the period, **at fixed interior level** $l$. Only then let
$M=a_l^{-1}$ increase in units $a_0=1$. Each measurement uses the
original vacuum, all saturations and the same field calibration.

We use centered local fields. Adjoin the unit separately. Write
$U_w$ for the quotient through engineering dimension $w$ of parity
$2w\bmod 2$, including derivatives. The unit is omitted. The cutoff
$w$ will be arbitrary but fixed. The key estimates below concern
**all** the columns of a spanning system at one common radius.
They allow us to measure a very small entry of the charge by a
matrix of appreciable rank in fixed physical units.

## 1. Separated measurements

Take a basis of the physical fields through dimension $9/2$ in
the thin units of [Symmetry, Theorem 3](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md).
More explicitly, take the low fixed free complements of First,
including the quotient by equations, and use $I_l c$ on the
**unnormalized** profile $\varphi(M(\cdot-z))$. Use the actual
centered representatives of the common construction. This uses
the field comparison only through $9/2$ in the insertions. The
reason for including the three-gluino stencil is explained below.
Take words $X_{l,j}(z)$ of these fields with fixed smooth compact
profiles in the shape coordinates, mutually disjoint in each word.
Word length and profiles may depend on $w$. We require no ratios
of distances tending to zero within a word.

For row tests $(g_i,W_i)$ with $W_i$ a fixed separated exterior
away from the support of $g_i$, let
\[
 \begin{split}
 B(V)_i&=\omega(\overline O(V;g_i)W_i),\\
 C_{ij}&=\int g_i(z)\operatorname{cov}_{W_i} X_{l,j}(z)\,dz,\\
 J_{ij}&=\int g_i(z)\omega\left(
      \mathcal J_\mu(\partial_\mu F_{l,z}) X_{l,j}(z)W_i\right)\,dz .
 \end{split}                                                        \tag{1}
\]
Here $\operatorname{cov}_W X=\omega(XW)-\omega(X)\omega(W)$.
The current is the normalized physical current for any one of
the four odd components $q$, with its sign as in
[Reconstruction](reduction.md). Take $F_{l,z}$ to be one near
all the interior supports and zero near the exteriors. One can
use a single fixed shape scaled about $z$ and supported on the
same order of distances as the cluster. One can also put the
transition on a distant fixed annulus. Rows of $C$ and $J$
may use different tests, giving $B$ and $B'$ respectively.
All estimates are for a fixed finite family. Matrix norms are
Euclidean operator norms.

**Theorem.** There are finite choices of the words for which
there is a surjection $D_l$ from the column coordinates to
$U_w$ with
\[
 \begin{array}{ll}
 C=B D_l+E,& J=B' qD_l+E',\\[2pt]
 \|E\|+\|E'\|\le C_* M^{-w-0.97},&
 \|D_l^{\rm right}\|\le C_* M^{w+0.02}.
 \end{array}                                                       \tag{2}
\]
The same $D_l$ works for the four charges. One may choose
injective row tests using only fields of dimension at most $9/2$
in the exteriors. No free pairing on the **output** $U_w$ is
required in the measurements. Constants in (2) need not be
uniform in $w$. Supplying physical estimates for the common
construction remains necessary.

## 2. Why one radius suffices

Here we only use the supplied free spanning lemma and the leading
coefficient assertion of the lattice expansion. There is no
interacting perturbative calculation.

In the free quotient take the complete Taylor coefficients at the
origin of the Wick expansion of separated words of the low fields.
Keep the components through $w$, omitting the number. Include
the graph with **no** lines. These vectors span the whole free
quotient through $w$.

To see this, work first with point configurations. Their coefficient
vectors are in the span for smooth tests by finite dimensional
closure and approximation. The converse follows by integration.
Dilating a configuration by $t>0$ scales the component at dimension
$u$ by $t^{u-\sum w_i}$ for homogeneous inputs. A finite set of
dilations therefore separates all the dimensions by a Vandermonde
matrix. The same argument applies when restricting to any fixed
ball about zero, by choosing the configurations small enough.

The generated homogeneous fields are closed under translations
differentiated any finite number of times and under taking such
coefficients of products of already generated fields. For the
derivative translate all points of a cluster by the same small
vector. In the next Taylor degree the first variation is the
derivative of the previous degree, as all internal contractions
are unchanged. For the product, put a cluster at each of several
distinct points and multiply its internal displacements by its
own positive variable $t_i$. Extract the coefficient with exponent
$u_i-\sum_{j\in i} w_j$ in each variable, where $u_i$ is the desired
intermediate dimension. In the full Wick sum the internal lines
are homogeneous. The other lines are analytic in the $t_i$ near
zero since their endpoints belong to different clusters. Taylor
expansion gives exactly the contractions and open Taylor terms of
the intermediate Wick fields. There are only finitely many graphs,
and each internal Laurent series has finite principal part. This
argument works on any fixed final degree, even when intermediate
derivatives land on other propagators. Equivalently apply a linear
functional vanishing on the span of all separated low configurations.
It vanishes on every extracted coefficient, by the Laurent expansion.
This proves the closure assertion. Numerical factors can be kept
as multiples of the empty word in this argument. The operations
just used concern only the free spanning proof. The measurements
themselves will use finitely many **fixed** separated shapes.

Now use [Generation, Lemmas 4–5](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md).
The starting dimensions through $9/2$ are present. In Lemma 5 at
dimension $u\ge5$, total derivatives have just been accounted for
and the free equations are zero. Every other spanning vector is a
combination of complete Wick coefficients of lower fields. Indeed
the free subtraction in Lemma 4 involves proper subsets of top
strictly below $u$, including the subtractions at four labels for
$u=6$. Apply the preceding closure argument to all those fields,
then induction in half steps. This proves the span. One cannot
use just the free bilinears in this proof, since Wick contraction
preserves the parity of the total number of letters. In particular
the alternating triple of gluinos would be missed.

At $w=11/2$ the word length needed is at most three. The new
degree five uses only two lower fields in the proof of Lemma 5.
The next degree uses at most two fields through five. A singleton
subtraction at those degrees is zero as in Generation (16).
Only one can have dimension five by parity, giving at most three inputs.
Translation and dilation never increase the length.

For each $w$ take a finite list of the low configurations spanning
the free quotient. Use a smooth output profile $\psi$ of integral
one with moments vanishing through an arbitrarily large fixed order.
Finite signed dilations of a bump give such a profile. Thus
$\mu_\psi$ in [Expansion, Theorem 2](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md)
is the identity through the required order. By that theorem the
coefficient matrix $A_l$ in normalized coordinates tends to the
full-row-rank matrix just constructed. In passing from its raw
columns to the quotient use the projection onto the fixed free
complement along the moving equations, convergent by First §2.
Profile derivatives are included in this projection, with the
thin derivative factors of [Curl (7)](../overlap_adjoint_20261205/overlap_curl_identity_dec27.md).
A finite list of interior input directions involving derivatives
can equivalently use differentiated shapes with the corresponding
powers of $M^{-1}$. The near-identity symmetry changes do not
change the limit. Thus $A_l$ has a uniformly bounded right inverse.

## 3. Error after moving the current

The common local column in (2) can be taken to be
\[
                     D_l=M^{-4} I_l A_l .                            \tag{3}
\]
In fact the output profile of Expansion (3) is
$\psi(M(\cdot-z))$, so integration against $g_i$ gives $M^{-4}$
times the unit-mass convolution. By [Ring (5)](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md)
the norm of $M^{-4}I_l$ on this cut is at most $C M^{-3+0.02}$
and the norm of its inverse at most $C M^{w+0.02}$. Taking the
moments through an integer greater than $w+3$, Taylor's formula
in the finitely many profile seminorms replaces the convolution
by $g_i$ within the error in (2). The first line for $C$ is now
Expansion (3), and the inverse bound follows from that for $A_l$.

For a word of parity $p$, the separated Ward identity gives the
exact equality
\[
 \omega(\mathcal J_\mu(\partial_\mu F_{l,z}) X_{l,j}(z)W_i)
          =(-1)^{p+1}\omega(X_{l,j}(z)\,qW_i).
\]
Here $qW_i$ denotes the graded variation of the exterior. Its
expectation is zero. Apply the **ordinary** expansion with this
fixed exterior. Moving the charge back to the single local output
gives the equation for $J$ with the same error as for $C$. No
estimate of a derivative of a shrinking shell against the
expansion remainder is involved. In particular one gains the
same exponent with either shell location. Neither $qW_i$ nor
$qD_l$ is needed to collect the measurements in (1).

To choose separating exteriors start with any finite separating
list from the definition of the quotient. Replace one exterior
field $V$ of higher dimension $u$ by the above ordinary combination
$D_l^{\rm right}V$ of clusters, using its original smearing as
center test and retaining the centering subtraction. In each of
the finitely many readings the error is $O(M^{-0.95})$. All
other fields are fixed away from it. At a sufficiently large
**fixed** level the original nonzero minor remains nonzero.
Repeat for each other high field, now keeping the previously
chosen approximations fixed. The resulting center integrations
may be replaced by finite sums by smoothness at fixed level.
This gives separated low exteriors by multilinearity. The proof
uses the ordinary estimate for arbitrary exteriors before making
this last choice, so the separation argument is not circular.
