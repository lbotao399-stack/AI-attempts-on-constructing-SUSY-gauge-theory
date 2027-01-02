> **Archived draft, 2 January 2027.** Physical conclusions and self-assessments are withdrawn pending verification. See the [scope audit](AUDIT.md) before using this note.

# One physical subtraction before taking charge cohomology

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. In the setting of
[Nested estimates](nested-estimates.md) we construct a common
local product for the four physical charges, including on
nonclosed inputs. We then prove the filtered associator
identity for a chosen component and its two translation
descendants. This supplies the analytic hypotheses in
[Filtered multiplication](filtered.md) and
[Translation square §1](translation-square.md). The local
product of point fields and the extension of smeared
Schwinger distributions to the diagonals are different
operations. We keep the same field units in both.

## 1. A simultaneous prescription on the countable field list

At radius $s$ average $A(x)B(0)$ with unit angular mass
on $|x|=s$, preserving the order. For a basis pair of
weights $a,b$ put $d=a+b$. Take the extraction in Nested
estimates (1) through $d$ and call it $C_s$. For a basis
adapted to weights choose compact invariant complements.
Equivalently choose the splitting first and project the
coefficient family by Nested estimates §4. Use the identity
on a unit factor. Choose one common method of taking finite
parts on the resulting scalar coordinates. We give a
real signed prescription with bounded total variation.
It works simultaneously on all cuts although even a
single component of $C_s$ may be unbounded.

Take a countable sequence of radii tending to zero, for
example $s=2^{-n}$ in reference units. Take the real span
$E$ of the real and imaginary coordinate sequences and
the constant one. This is countably generated. Include
also any desired countable set of angular averages with
larger allowances, other fixed arities and fixed translated
profiles before making the following choice. Write
$E_b$ for its subspace of bounded sequences and choose a
linear complement $E_u$. Every nonzero element of $E_u$
is unbounded on every tail. Pass to a subsequence along
which every basis vector of $E_b$ has a limit, using
successive subsequences and the diagonal. Keep the
original full sequence for the next step.

For a finite list of independent $f_1,\ldots,f_k$ of
$E_u$ and any tail, define $v_n=(f_i(n))_i$. The
absolutely convex hull of the differences $v_n-v_{n'}$
within the tail is all of $\mathbb R^k$. In fact its
polar is zero by unboundedness of every nontrivial
linear combination. Its closure is the whole space
by separation. A dense convex set in finite dimension
is the whole space, by placing a simplex about any
point and approximating the vertices. At step $m$
take evaluation at a member of the chosen subsequence
of index at least $m$, going to infinity along it.
Add a combination of differences in the full tail
of indices $\ge m$ annihilating the values of the
first $m$ basis vectors of $E_u$. The sum of absolute
weights of the correction can be taken at most $1/m$
by the hull property, using the shorter list if finite.
The signed functional $L_m$ has mass one, total
variation at most $1+1/m$, and
\[
                  \operatorname{fp} f=\lim_{m\to\infty}L_m f         \tag{1}
\]
exists on $E$. Extend complex linearly. It agrees with
every ordinary limit, and sends any $O(s^\alpha)$
error, $\alpha>0$, to zero, even if the error was
not included in $E$. More precisely its value before
the last limit has error at most
$2C\,2^{-m\alpha}$ on such a sequence. This is an
existence and subtraction prescription. No rate of
convergence of an arbitrary bounded coordinate to its
selected value is implied.

Put $\mu(A,B)=\operatorname{fp} C_s(A,B)$.
We keep a single $L_m$ for all input pairs and all
four currents. The construction is compatible with
inclusion of cuts. For example if a larger cut
allows an additional weight one higher than required,
its components above the required weight are
$O(s^{1-\epsilon})$ and the embedded smaller answer
agrees to that accuracy by Nested estimates §3.
Hence an adapted basis change, including one mixing in
lower levels, gives the same result with this prescription.
This is not uniqueness of a representative under a new
choice of $E_u$.

## 2. The four charge identities

The averages are equivariant under the actual compact
local spin action and the four characters, to
$O(s^{1-\epsilon})$ before projection. To commute any
charge $q_\alpha$ or $\bar q_{\dot\alpha}$ past the
extraction, use smooth exterior detectors for all
fields through $d+1/2$. Test the **same** expansion
against their variations. By [Common domain §3](common-domain.md)
the separated variation can be moved onto the inputs
with the Koszul signs. Thus for each of the four
components $Q$,
\[
 Q C_s(A,B)- C_s(QA,B)-(-1)^{|A|}C_s(A,QB)
                                     =O(s^{1-\epsilon}).           \tag{2}
\]
The two varied inputs can be resolved into their actual
lower components because of the compatibility just noted.
For an output translation use the same argument with
the common center derivative transferred to the exterior
tests, through $d+1$ on the varied side. It is the sum of
the two translations on the pair. These proofs are
valid before angular projection by the extraction
estimate, and after it by the bound on the change.
No differentiated big-O estimate is used. Therefore
\[
 \begin{split}
 Q\mu(A,B)&=\mu(QA,B)+(-1)^{|A|}\mu(A,QB),\\
 P_\nu\mu(A,B)&=\mu(P_\nu A,B)+\mu(A,P_\nu B).                       \tag{3}
 \end{split}
\]
Here $P_\nu=\partial_\nu$. The common charge rescaling
$\sqrt{2/a_{\rm susy}}$ of Common domain preserves (3).
The identities hold on the local fields including the
unit and hence on the corresponding single-field
insertions on the common domain. The mixed algebra on
a product agrees with the simultaneous translation by
the second row. The first row would not follow from a
product defined only on final cohomology.

The same argument on fixed separated shapes with a
rotational average at one scale gives arity $k$ maps
satisfying the signed sum in all $k$ places. A fixed
countable family, one choice per arity, fits in (1).
We next compare iterated binary contacts up to filtered
homotopy. The operation (1) on a collection of sequences
is linear. We will not use multiplicativity of a finite
part.
## 3. Comparing the two orders of contact

For clarity we verify the hypotheses and estimates of
Filtered multiplication §§2–4 in this implementation.
Use its map differential $\partial$ for the chosen
$q$ and the grading $-2n$. A map of degree $i$ has
weight shift $-i/2$, character shift $-i$, parity
shift $i$ and output dimension through $d+i/2$,
where $d$ is total input dimension. An allowance $m$
increases the last bound by $m$. Denote this space
by $L_m^i$. Throughout these arguments restrict each
input to a finite filtered subcomplex. These exist
by Filtered charge (4) and the bound on $\beta$ there.
The output only needs the indicated finite spaces
at each degree. All group projections use the subgroup
in which $q$ is a weight vector.

Take the same extractions with allowance $m\ge0$ an
integer. Equation (2) has error $O(s^{m+1-\epsilon})$
there. For $s\le R\le2s$, the two sphere averages
differ by the Hom differential of the integrated
antiholomorphic descendant up to this same error.
Indeed $\{q,H_i\}=\partial_{\bar z_i}$ with $H_i$
the opposite charge suitably normalized by the
translation bracket. The normalized closed
Bochner–Martinelli form of Filtered multiplication
§2 has boundary measure the unit sphere average.
Integrate its wedge with $-d\bar z_i$ times the
$H_i$ descendant over the annulus. The integrated
absolute mass is $O(s)$. Nested estimates (1) with
input dimension $d+1/2$ and output order
$d-1/2+m$ gives an error $O(s^{m-\epsilon})$
before that factor. Exterior terms are evaluated
also on their varied tests. This proves the annulus
estimate, including the bound $O(s^{k-\epsilon})$
on each primitive component of excess
$k=u-(d-1/2)$.

By the convergent dyadic sum in Filtered multiplication
(3) the image modulo $\partial L_0^{-1}$ has an ordinary
limit, hence that of (1). The two sums in its §3 give
\[
  C_s^m=\mu+\partial H_s+E_s,\qquad
  |(H_s)_k|\le C s^{k-\epsilon},\qquad
  |E_s|\le C s^{m+1-\epsilon}.                                     \tag{4}
\]
In particular the finite-part choice of $\mu$ works
here. Changing the fixed primitive in the proof by a
bounded map of nonpositive excess preserves the bound.
The positive excess sums are tails and the nonpositive
ones are partial sums, which is essential when $k<0$.

On a triple $A(x)C(y)B(0)$ take radii $r,s=r^{1+\eta}$.
Use Nested estimates (1) for the triple and its first
descendants with scaled separation at least a constant
times $r^\eta$. Fix a sufficiently small positive $\eta$
for these finitely many orders that $r^{-\eta B}$
is absorbed within a loss less than half a power,
including the original slack. The Hom boundary test
of Filtered multiplication §4 now gives the same class
up to $o(1)$ when the two radii are interchanged.
More explicitly, before imposing the compact
projections, test by an annihilator of boundaries,
realized by linear combinations of smooth exterior
readings on each input. Each antiholomorphic derivative
in scaled variables of this actual test is $O(r^{1/2})$.
The derivative is $r$ times the Hom differential on the
descendant through total input dimension minus $1/2$,
plus the remainder just bounded with the same factor
$r$. The local term is killed. The two-variable contour
argument following Filtered multiplication (6) applies
on these configurations, since the selected family of
frames and all larger comparison tori are fixed before
shrinking. It replaces both averages by the value at
zero of the same holomorphic extension up to this error.
Project equivariantly after taking the averages. Nested
estimates §4 gives the required covariance, and projection
takes boundaries to boundaries.

Here is the actual nested comparison. Let $b=w_C+w_B$,
and let $D_*>1$ bound the inner dimension sums plus
three in both orders. Require $\eta D_*<1/4$. Choose
the two-point slack with $(2+\eta)\epsilon<1/4$.
Use Nested estimates (2) with the smooth exterior
detectors and their variations. No rotation of a
reflection plane is necessary. For inner order $b+m$
the error is bounded by
\[
           C r^{-A_0-(1+\eta)(b+\epsilon)+\eta(b+m+1)} .
\]
The exponent is positive for all sufficiently large
$m$ since $A_0$ is independent of $m$. In (4) the
contribution of $E_s$ against $A(x)$ costs at most
\[
       C s^{m+1-\epsilon} r^{-b-m-D'-\epsilon}
\]
by Nested estimates (3), where $D'$ is the dimension
sum of $A$ and the exterior and is again independent
of $m$. This too tends to zero on increasing $m$.
The term with $\partial H_s$ is the Hom differential
of $(-1)^{|A|} A(x)H_s(C,B)(0)$ as a separated map.
Expand this map through total input dimension minus
$1/2$. The error at excess $k$ costs
\[
            C s^{k-\epsilon} r^{1-k-\epsilon}
                      = C r^{1+\eta k-(2+\eta)\epsilon}.
\]
Here $k\ge-D_*$. This estimate applies on the varied
inputs at their own tops, and on the varied testers.
Thus this term is a boundary **with zero allowance**
up to $o(1)$. The remaining term is the product with
$\mu(C,B)$, converging modulo boundaries to
$\mu(A,\mu(C,B))$. Interchanging radii now proves
graded commutation of left multiplications modulo
filtered homotopy. Taking $B=1$ gives graded
commutativity. Composing the two identities using
(3) gives associativity up to filtered homotopy.

In particular these are estimates in the map complex,
not only on its values on cycles. For a global
homotopy one can use the following elementary
observation. The equations for its coordinates in
a countable homogeneous basis form a system of
linear equations each with finite support. Every
finite subsystem is solvable in a sufficiently large
finite input cut. Therefore the assigned right sides
define a functional on the span of the rows, which
extends linearly to the space of finitely supported
coordinate vectors. Reading it on the individual
basis vectors solves the system simultaneously.
Include the homogeneous and equivariance equations
in this argument. No norm assertion on the unbounded
union is needed.
## 4. Descendants and the first lowering

Use the exterior variables and the differential
\[
      \mathcal D=q+\theta_1 p_1+\theta_2 p_2
\]
of Translation square (1), where $\theta_i$ has
dimension $-1/2$, weight $-1$, character $-1$ and
odd parity. Extend the same $\mu$ by exterior
linearity with the graded signs. This is a chain
product by (3). The argument of §3 also gives a
$\mathcal D$-associator homotopy which never decreases
total exterior degree. We spell out two matching
details. In the Hom differential on a separated
map the extra term is the simultaneous translation,
so one transfers it to the fixed exterior tests
before applying the estimates. The opposite charges
commute with that translation and anticommute with
the generators, giving the unchanged annulus
homotopy. For a map increasing exterior degree by
$h\ge0$, a component of total excess $k$ has ordinary
excess $k+h/2$. Use the outer order raised by the
same $h/2$ when estimating its product. The exponent
$1-k-\epsilon$ in the last comparison of §3 is
unchanged. The integrated primitive before splitting
has exterior degree shift zero, so its power bound
is exactly (4). The lower bound on $k$ still suffices
since $h\le2$. This verifies the argument of
Translation square §1 with the extra input and
output cuts through $\beta+3$.

Finally pass through the compatible contraction of
[Filtered charge (4)](filtered-charge.md) with the unit
adjoined separately. On the reduced coordinates write
$D_s$ and $\mu_s$ for components of the charge and
product of drop $s$, so on the product
\[
              N'=N_1+N_2-4s,\qquad r'=r_1+r_2-4s .
\]
The product is projected after inclusion on both inputs.
The first row of (3) at drop one reads
\[
       D_1\mu_0-\mu_0(D_1)_\otimes
                 =\mu_1(D_0)_\otimes-D_0\mu_1.                    \tag{5}
\]
This proves the derivation identity on $H(D_0)$,
with the signed sum on the tensor product. Higher
page products follow by retaining representatives
closed to the specified filtration order. In particular
on the classes of [Two scales (9)](two-scales.md),
if $d_1 Y=\kappa X$, then
\[
                     d_1[Y X]=\kappa [X X] .
\]
This uses $d_1 X=0$ by degree. It establishes the
physical compatibility asked of the two products.
It does not assign a nonzero value to either $\kappa$
or $[X X]$. In particular, transferring the rank
table of the supplied diagonal charges by linear
equivalence does not transfer a multiplication table.
