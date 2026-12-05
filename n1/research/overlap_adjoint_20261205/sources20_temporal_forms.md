# Complete temporal source forms, coincidence contacts and spatial embeddings

Author: ChatGPT GPT-6 Astra Pro `/root/overlap_sources20`.
Human operator: Li Botao (李博滔). Date: 5 December 2026, Asia/Shanghai.
Task: Issue #305, independent `adjoint_overlap` route.
Input: `cb21183508cb783bdaf09cd3ba66e7a25328bf19`.
Proposed unchanged gates for distinct review: B04, B05 and B06.

This is an exact Euclidean temporal source-form construction for the actual
measure in this packet. Its definition includes mass zero and every source
coefficient. Its volume-independent norm estimates hold on every declared
mass interval `m>=mu`, where `0<mu<=1` is fixed. The thermal extent and positive
physical spacing are fixed when spatial boxes are compared. No physical
massless estimate is inferred by sending `mu` to zero.

The reflection form is Hermitian, with an explicit absolute bound. Its
negative part is stated separately and is not proved to vanish. In particular,
this note does not close B02, the B02-dependent clause of B03, B07, or a
continuum/current-contact gate. The construction does not invoke a physical
Hamiltonian or the Hilbert space that a later positivity theorem would supply.

## 1. Original functional and the actual source test norm

Keep the existing `lambda`, `C=spinJ^{-1}chir`, literal `D=overlap`,
`D_m=m+(1-m)D`, `Z_m`, and gauge factor `prod_p W_beta(U_p)`.
The coordinate ordering and positive quadratic exponent are exactly those of
[measure_and_chiral.md](measure_and_chiral.md). For a gauge-invariant source
polynomial `P(U,lambda)`, its normalized functional is

\[
\langle P\rangle_m=Z_m^{-1}\int\prod_e dU_e\,\prod_pW_\beta(U_p)
 \int d\lambda\,P(U,\lambda)e^{\lambda^TCD_m(U)\lambda/2}.
\tag{1}
\]

The inner integral is always defined by raw Pfaffian minors. In particular,
the definition never divides by a background Pfaffian. `Z_m>0` for all real
`m>=0` is the already proved complete gauge-integrated normalization theorem.

The initial source algebra consists of finite sums of words

\[
 P(U,\lambda)=\sum_a B_a(U)
       \prod_{j=1}^{d_a}(f_{aj}(U)\lambda).
\tag{2}
\]

The scalar coefficients and complete spin/color/site rows are bounded
continuous functions on the compact admitted support; bounded measurable
coefficients can also be included in the estimates. Gauge invariance is
imposed on the whole polynomial, not separately on each factor. This includes
all bounded-coefficient local gauge-invariant gluino polynomials, arbitrary
finite time words, both parities, and gauge-dependent covariant rows. The
physical powers of spacing, if present, remain in `B_a` and `f_aj`.

For fixed `0<mu<=1`, use the projective extension of the packet's existing
Euclidean row norm:

\[
 \|P\|_\mu=
 \inf_{(2)}\sum_a\|B_a\|_\infty\,
 \mu^{-d_a/2}\prod_{j=1}^{d_a}\sup_U\|f_{aj}(U)\|_2.
\tag{3}
\]

The infimum is over actual representations of the same polynomial. This is
a source test norm, not a rescaling of the action or the measure. On each
fixed-degree subspace it is a genuine norm: the orthonormal Grassmann
coefficient norm of a decomposable exterior product is
`sqrt(det(FF^dagger))`, at most the product of row norms. Consequently

\[
 \sup_U\|P(U,\cdot)\|_{\mathrm{coeff},2}\le\|P\|_\mu.
\tag{4}
\]

Thus zero norm implies the zero polynomial on the admitted support. The
triangle inequality follows by joining decompositions; homogeneity follows
by scaling a scalar coefficient. Concatenating two decompositions gives

\[
 \|PQ\|_\mu\le\|P\|_\mu\|Q\|_\mu.
\tag{5}
\]

Every fixed local polynomial has a bound independent of the surrounding
spatial volume: expand it in the finitely many local coordinate rows in its
support. Spatially growing sums are bounded by their actual row/coefficient
norms, not by treating their support as fixed.

The existing factorial-free Gram theorem, applied to each even word in (2),
gives, for every `m>=mu` and every `beta>=0`,

\[
\begin{aligned}
 \left|\left\langle B\prod_{j=1}^{2k}(f_j\lambda)\right\rangle_m\right|
 &\le\|B\|_\infty\min(m,1)^{-k}
               \prod_{j=1}^{2k}\sup_U\|f_j(U)\|_2\\
 &\le\|B\|_\infty\mu^{-k}
               \prod_{j=1}^{2k}\sup_U\|f_j(U)\|_2,\\
 |\langle P\rangle_m|&\le\|P\|_\mu.
\end{aligned}
\tag{6}
\]

Odd total degrees have exactly zero functional. Taking the infimum proves
the last line for every mixed-degree source polynomial, and then continuity
extends the functional to its norm completion. There is no volume factor or
vacuum-denominator loss in (6).

Physical-spacing factors are separate from this dimensionless regulator
estimate. With four-dimensional fermion engineering dimension `3/2`, the
comparison of a physical field and the existing lattice coordinate is
`lambda(x)=a^{3/2}lambda_physical(ax)`. This statement records units; it
does not change the integration variables, the fixed `D`, or the measure.
Consequently a degree-`d` coordinate insertion has the exact conversion

\[
 B(U)\prod_{j=1}^d\lambda_{\mathrm{physical}}(a x_j)
 =a^{-3d/2}B(U)\prod_{j=1}^d\lambda(x_j),\qquad
 \left|\left\langle B\prod_{j=1}^d
       \lambda_{\mathrm{physical}}(a x_j)\right\rangle_m\right|
 \le a^{-3d/2}\|B\|_\infty\mu^{-d/2}.
\tag{6a}
\]

Spin/color indices in (6a) are any original coordinate indices; odd degree
still gives zero. For a continuum test row sampled at the lattice points,
the ordinary four-volume Riemann-sum insertion is exactly

\[
\begin{aligned}
 a^4\sum_x f(a x)\lambda_{\mathrm{physical}}(a x)
 &=\sum_x a^{5/2}f(a x)\lambda(x),\\
 \left(\sum_x|a^{5/2}f(a x)|^2\right)^{1/2}
 &=a^{1/2}\left(a^4\sum_x|f(a x)|^2\right)^{1/2}.
\end{aligned}
\tag{6b}
\]

All spin/color components are included in `|f|^2`. Thus the massive bound
for a product of `d` such smeared physical fields is precisely

\[
 \left|\left\langle B\prod_{j=1}^d
       \left[a^4\sum_x f_j(a x)
          \lambda_{\mathrm{physical}}(a x)\right]\right\rangle_m\right|
 \le\|B\|_\infty\mu^{-d/2}a^{d/2}
       \prod_{j=1}^d\left(a^4\sum_x|f_j(a x)|^2\right)^{1/2}.
\tag{6c}
\]

These displayed factors are retained under every norm and chart bound
below. An additional prescribed physical source coefficient stays in the
same `B` or test row. Equations (6a)–(6c) are fixed-positive-spacing
bookkeeping, not a bound after the dimensionless mass interval is allowed
to approach zero or a statement of continuum field-strength normalization.

The algebra and all insertion identities below also exist at `m=0`. At zero
mass, (6) is replaced by the explicit finite-volume bound from
[raw_full_density.md](raw_full_density.md):

\[
 |\langle P\rangle_m|\le
 \exp\!\left\{|\Lambda|\left[
 \left(21-\frac{12}{N_0}\right)\log2+10\log24+18\log960+4
 -12\log\min\left\{\frac1{3840},\frac{\sin(\pi/N_0)}{64}\right\}
 +\frac{3\beta}{960^2}\right]\right\}\|P\|_\mu,
 \quad0\le m\le1.
\tag{7}
\]

The raw-minor coefficient pairing differs from the ordinary coefficient
pairing only by fixed signs, so (4) and the full-density coefficient estimate
prove (7). This extensive bound is recorded explicitly; it is not used to
claim B05 at mass zero.

## 2. Thermal translations and the actual Majorana reflection

Represent the time coordinate by integers and extend gluino rows and fields
antiperiodically with period `N_0`; extend links periodically. A temporal
shift by an integer `s` translates both the actual link configuration and
the source coordinates, with those seam signs. Denote this operation by
`tau_s`. On a homogeneous parity word,

\[
 \tau_s\tau_t=\tau_{s+t},\qquad
 \tau_{N_0}P=(-1)^{\deg P}P,\qquad
 \|\tau_sP\|_\mu=\|P\|_\mu.
\tag{8}
\]

The last equality follows because a signed permutation is unitary on the
complete source rows and the link permutation preserves the scalar supremum.
No temporal gauge fixing or trivial-holonomy condition is imposed.

Reflect time across the link plane between `t=0` and `t=1`:
`theta(x,t)=(x,1-t)`. Its action on links is

\[
 (U^\theta)_j(x,t)=U_j(x,1-t)\quad(j=1,2,3),\qquad
 (U^\theta)_4(x,t)=U_4(x,-t)^{-1}.
\tag{9}
\]

For a field evaluated outside the chosen representatives use the original
antiperiodic lift. Let `r_theta` be this real signed permutation on site
coordinates. It satisfies `r_theta^T=r_theta=r_theta^{-1}`.

Use the physical Majorana reflection as an anti-linear order-reversing map:

\[
 \Theta B(U)=\overline{B(U^\theta)},\qquad
 \Theta\lambda(x,t)=(C\gamma_4)^T\lambda(x,1-t),\qquad
 \Theta(PQ)=(\Theta Q)(\Theta P).
\tag{10}
\]

Here `gamma_4` is exactly the donor matrix from `Lattice/Cliff.lean`.
In that original four-spin basis,

\[
 C\gamma_4=
 \begin{pmatrix}
 0&0&0&-1\\0&0&1&0\\0&1&0&0\\-1&0&0&0
 \end{pmatrix},\qquad
 (C\gamma_4)^T=C\gamma_4,\quad
 (C\gamma_4)^2=1,\quad\det(C\gamma_4)=1.
\tag{11}
\]

It is real orthogonal. Therefore

\[
 \Theta^2P=P,\qquad
 \Theta\tau_sP=\tau_{-s}\Theta P,\qquad
 \|\Theta P\|_\mu=\|P\|_\mu.
\tag{12}
\]

The spin matrix commutes with the real adjoint color transformation, while
(9) transports that transformation to the reflected site. Thus the full
gauge-invariant source algebra is preserved.

We next verify reflection of the actual interacting operator, rather than
postulating an adjoint on an unrelated test algebra. In the literal Wilson
kernel, reflection leaves spatial covariant differences unchanged and
reverses the temporal difference. Hermitian conjugation reverses every
covariant difference; conjugation by `gamma_4` reverses the three spatial
gamma matrices and preserves `gamma_4`. The Wilson term is invariant.
Consequently its complete negative-mass Wilson operator obeys

\[
 D_W(U^\theta)=\gamma_4r_\theta D_W(U)^\dagger r_\theta\gamma_4.
\tag{13}
\]

Write `H=chir D_W`, as in the donor. The product `chir gamma_4 r_theta`
is unitary, squares to `-1`, and gives

\[
 H(U^\theta)=(\mathrm{chir}\,\gamma_4r_\theta)
 H(U)(\mathrm{chir}\,\gamma_4r_\theta).
\tag{14}
\]

This is minus a unitary conjugate of `H(U)`. Since the spectral sign is odd,
its sign transforms by the same displayed formula. Hence the original
half-normalized overlap and its mass deformation satisfy

\[
 D(U^\theta)=\gamma_4r_\theta D(U)^\dagger r_\theta\gamma_4,
 \qquad
 D_m(U^\theta)=\gamma_4r_\theta D_m(U)^\dagger r_\theta\gamma_4.
\tag{15}
\]

Use `C^2=-1`, `{C,gamma_4}=0` and the already proved
`overline(D_m) C=C D_m^dagger`. Expanding the congruence gives

\[
\begin{aligned}
 &-(C\gamma_4r_\theta)^T\overline{CD_m(U)}(C\gamma_4r_\theta)\\
 &\quad=-C\gamma_4r_\theta C\overline{D_m(U)}C\gamma_4r_\theta\\
 &\quad=-\gamma_4r_\theta\overline{D_m(U)}C\gamma_4r_\theta\\
 &\quad=-\gamma_4r_\theta C D_m(U)^\dagger\gamma_4r_\theta\\
 &\quad=C\gamma_4r_\theta D_m(U)^\dagger r_\theta\gamma_4
 =CD_m(U^\theta).
\end{aligned}
\tag{16}
\]

The initial minus sign is exactly the sign from reversing the two odd
variables in the positive quadratic exponent. The full reflection matrix
has determinant one: each spin block has determinant one; every site
permutation or seam sign is repeated on twelve spin/color coordinates.
Reversing all `12|Lambda|` Berezin coordinates also has sign
`(-1)^{6|Lambda|(12|Lambda|-1)}=1`. Thus the actual fixed orientation is
preserved. Haar measure is unchanged by the link permutation/inversions.
Each real central plaquette weight is unchanged by plaquette reflection or
inversion. Equations (9)–(16) therefore prove

\[
 \langle\Theta P\rangle_m=\overline{\langle P\rangle_m},\qquad
 \langle\Theta P\,Q\rangle_m
 =\overline{\langle\Theta Q\,P\rangle_m}.
\tag{17}
\]

The normalized reflected pairing is bounded on the entire algebra:

\[
 |\langle\Theta P\,Q\rangle_m|
 \le\|P\|_\mu\|Q\|_\mu\quad(m\ge\mu).
\tag{18}
\]

Here the second identity in (17) uses the order reversal in (10), including
odd words; no omitted sign or restriction to the even subalgebra is present.

For positive-time words, the actual reflected-form defect is stated without
assuming its sign:

\[
 0\le\sup_{\substack{P\ \mathrm{supported\ at}\ 1\le t\le N_0/2\\
                     \|P\|_\mu\le1}}
       \max\{0,-\langle\Theta P\,P\rangle_m\}\le1.
\tag{19}
\]

Reality follows from (17); the upper bound follows from (18). This bound is
uniform in spatial volume on the fixed massive interval. It is not shown
to vanish with spacing, mass or volume and is not B02 credit.

## 3. Time-smearing representation, before any reconstruction

For fixed local polynomials `P_1,...,P_k`, let the time-smearing test function
be any `h in ell^1(Z^k)`. The actual Euclidean word is the absolutely
convergent norm sum

\[
 \sum_{t_1,\ldots,t_k\in\mathbb Z}h(t_1,\ldots,t_k)
       (\tau_{t_1}P_1)\cdots(\tau_{t_k}P_k).
\tag{20}
\]

Its norm is at most

\[
 \sum_{t_1,\ldots,t_k}|h(t_1,\ldots,t_k)|
                  \prod_{j=1}^k\|P_j\|_\mu.
\tag{21}
\]

Replacing `h` by `h'` gives the same estimate with `|h-h'|`. Each fixed
integer time shift acts isometrically, even if the shift winds around the
thermal circle. Reflection reverses the order of the `P_j`, conjugates `h`,
and sends each translation index to its negative by (12). Equations
(17),(18),(21) provide the exact reflected adjoint and bounded time-smearing
pairing. Products use the original ordered Euclidean, or covariant `T*`,
word convention. A chronological list can be rewritten in any other order
by its actual fermionic permutation sign; equal times use the full rule in
the next section. This is a prelimit source representation, not a claimed
positive-energy representation.

## 4. Whole-word insertion and all coincident-time chart contacts

An explicit reversible normal-order chart makes the contact information
visible. Its reference contraction is the existing mass-one contraction
`-C^{-1}`, extended diagonally in site and color. Although this matrix
numerically equals `C` in the fixed basis, its distinct role is always written
as `-C^{-1}`. It is a chart contact, not the interacting covariance, a CAR
metric, or a supercurrent/Ward counterterm.

Define the whole-word map by the finite nilpotent exponential

\[
 \mathrm{Wick}_{-C^{-1}}P
 =\exp\!\left[-\sum_{a<b}(-C^{-1})_{ab}
         \partial_{\lambda_b}\partial_{\lambda_a}\right]P.
\tag{22}
\]

Derivatives are left Grassmann derivatives, so
`partial_b partial_a(lambda_a lambda_b)=1` for `a<b`. Thus (22) has the
unambiguous degree-two rule

\[
 \mathrm{Wick}_{-C^{-1}}[(f_1\lambda)(f_2\lambda)]
 =(f_1\lambda)(f_2\lambda)-f_1(-C^{-1})f_2^T.
\tag{23}
\]

For a list of four linear rows, write the contraction literally as
`f_i(-C^{-1})f_j^T`. The complete expansion is

\[
\begin{aligned}
 &\mathrm{Wick}_{-C^{-1}}\prod_{j=1}^4(f_j\lambda)\\
 ={}&\prod_{j=1}^4(f_j\lambda)
 -[f_1(-C^{-1})f_2^T](f_3\lambda)(f_4\lambda)
 +[f_1(-C^{-1})f_3^T](f_2\lambda)(f_4\lambda)\\
 &-[f_1(-C^{-1})f_4^T](f_2\lambda)(f_3\lambda)
 -[f_2(-C^{-1})f_3^T](f_1\lambda)(f_4\lambda)\\
 &+[f_2(-C^{-1})f_4^T](f_1\lambda)(f_3\lambda)
 -[f_3(-C^{-1})f_4^T](f_1\lambda)(f_2\lambda)\\
 &+[f_1(-C^{-1})f_2^T][f_3(-C^{-1})f_4^T]
 -[f_1(-C^{-1})f_3^T][f_2(-C^{-1})f_4^T]
 +[f_1(-C^{-1})f_4^T][f_2(-C^{-1})f_3^T].
\end{aligned}
\tag{24}
\]

In every degree the expansion sums over all partial disjoint pairings.
For `j` pairs, the coefficient is `(-1)^j` times the sign of the permutation
that lists the ordered pairs first and then the remaining positions in their
original order. The number of `j`-pair choices in a word of degree `q` is

\[
 \frac{q!}{(q-2j)!\,2^j j!}.
\tag{25}
\]

The inverse map is `Wick_{C^{-1}}`: the two opposite nilpotent exponentials
commute and multiply to the identity. Therefore the faithful insertion of
an original raw polynomial is

\[
 P=\mathrm{Wick}_{-C^{-1}}
                  (\mathrm{Wick}_{C^{-1}}P).
\tag{26}
\]

This equality is an equality of complete polynomials before any integration,
at every background and every mass, including mass zero. It consequently
retains every raw Pfaffian minor, all spin/colors, arbitrary parity and
every zero-mode-saturated coefficient.

The correct product of chart words is the transported whole-word product

\[
 P\star Q=\mathrm{Wick}_{C^{-1}}
   [\mathrm{Wick}_{-C^{-1}}P\ \mathrm{Wick}_{-C^{-1}}Q].
\tag{27}
\]

It is associative because (22) is invertible. For two linear words it gives

\[
 (f\lambda)\star(g\lambda)
 =(f\lambda)(g\lambda)+f(-C^{-1})g^T.
\tag{28}
\]

For arbitrary whole words it contains every cross-pairing between the words,
with the ordinary exterior-order signs, while leaving within-word contractions
to (22). This follows by expanding the exponential with left derivatives
acting on the two factors: its within-factor terms cancel the two opposite
exponentials and the remaining terms contract precisely cross pairs. The
identity (27) remains the definition when coefficients or fields coincide.
Products of individual field images without these terms are incorrect.

For local coordinate rows the contraction in (28) includes
`delta_{t,s} delta_{x,y} delta_{color,color'}`. Thus all chart contacts occur
at coincident spacetime arguments; (24),(25),(27) specify every multiple
coincidence, not only repeated-coordinate zeroes. For general smeared rows,
the exact contact is the full displayed row contraction. The coordinate
identity (26) shows how these contacts cancel or combine to recover the
original raw source convention.

Reflection respects this chart. The contraction transforms by

\[
 (C\gamma_4r_\theta)(-C^{-1})(C\gamma_4r_\theta)^T
 =-(-C^{-1}).
\tag{29}
\]

Reversing each ordered pair supplies the second minus sign. Applying this
to every partial pairing proves

\[
 \Theta\mathrm{Wick}_{-C^{-1}}P
 =\mathrm{Wick}_{-C^{-1}}\Theta P,
 \qquad
 \Theta(P\star Q)=(\Theta Q)\star(\Theta P).
\tag{30}
\]

Translations also commute with both chart maps: their signed permutation
preserves the diagonal contraction, including both seam signs at a contact.

Both chart maps are bounded on fixed degree. Since `||-C^{-1}||=1`, each
contracted pair costs at most the product of its original row norms and
removes two factors `mu^{-1/2}`. Hence, for degree at most `q`,

\[
 \|\mathrm{Wick}_{\mp C^{-1}}P\|_\mu
 \le\left[\sum_{j=0}^{\lfloor q/2\rfloor}
       \frac{q!\mu^j}{(q-2j)!2^j j!}\right]\|P\|_\mu.
\tag{31}
\]

The bracket is finite, independent of all box volumes and `beta`. It is
`1+mu` at degree two and `1+6mu+3mu^2` at degree four. Thus neither the
forward nor inverse map hides an unbounded change of test space at fixed
degree.

Use `||Wick_{-C^{-1}}P||_mu` as the norm of a chart word. Equations (27),(30)
show that multiplication, reflection and time translation have exactly the
same bounds as (5),(12). For every finite time-word product, including its
coincident contacts and its reflected partner,

\[
\begin{aligned}
 &\left|\left\langle
  \Theta[\mathrm{Wick}_{-C^{-1}}P]\,
          \mathrm{Wick}_{-C^{-1}}Q\right\rangle_m\right|\\
 &\qquad\le
 \|\mathrm{Wick}_{-C^{-1}}P\|_\mu
 \|\mathrm{Wick}_{-C^{-1}}Q\|_\mu.
\end{aligned}
\tag{32}
\]

Equations (20),(21) apply to these complete chart words with the same
`ell^1` time-smearing norm. The representation and inverse-to-raw insertion
error are identically zero. The possibly nonzero negative reflected form
in (19) is a different quantity and remains explicit.

## 5. Common spatial embeddings and actual overlap-dressed approximants

First take a fixed local source with support in a finite spatial region and
the fixed thermal circle. Embed its link functions, coordinate rows and
whole-word chart in any larger spatial torus containing that region without
spatial wrapping. The embedded polynomial and every diagonal contact agree
exactly whenever the nearby actual links agree. Its spatial tail and
approximation error are zero. Reflection, finite time shifts and the product
(27) commute with this embedding. This concerns the insertion polynomial;
it does not equate expectations in two different normalized box measures.

There is also a quantitative construction for actual quasilocal
overlap-dressed source rows. It is not an assumption of quasilocality. For a
local row `f(U)` use `f(U)D(U)` as an example; finite products and marked rows
are handled by the same telescoping argument below. The original full
operator remains present, including its cutoff modes. These additional
source rows do not replace or project out the raw coordinate-source algebra.

Use precisely the finite hopping polynomial of
[marked_locality.md, section 2](marked_locality.md):

\[
 D^{[k]}=\frac12\left[1+\mathrm{chir}\frac H{16}
    \sum_{n=0}^{k-1}\frac{\binom{2n}{n}}{4^n}
       \left(1-\frac{H^2}{256}\right)^n\right].
\tag{33}
\]

Every entry depends only on actual links within distance `1+2k`, with the
original thermal seam. The prior uniform proof gives

\[
 \|D-D^{[k]}\|\le512(1023/1024)^k,\quad
 \|D\|\le1,\quad
 \|D^{[k]}\|\le1+512(1023/1024)^k.
\tag{34}
\]

Thus a row whose local support and row norm are fixed has uniform spatial
tails, and its `fD^{[k]}` approximants depend only on nearby actual links.
These polynomials agree across sufficiently large spatial boxes on those
same nearby links. Temporal winding paths retain their seam signs and cause
no mismatch because the thermal circle is fixed.

For the full degree-`d` physical insertion
`B prod_j(f_j D lambda)`, subtract its `D^{[k]}` version by replacing one
factor at a time. This gives, in the actual source-form norm,

\[
\begin{aligned}
 &\left\|B\prod_{j=1}^d(f_jD\lambda)
         -B\prod_{j=1}^d(f_jD^{[k]}\lambda)\right\|_\mu\\
 &\le\|B\|_\infty\mu^{-d/2}
       \prod_{j=1}^d\sup_U\|f_j(U)\|_2\,
       \left[\left(1+512(1023/1024)^k\right)^d-1\right].
\end{aligned}
\tag{35}
\]

Indeed the `j`th replacement has one error factor from (34), at most `j-1`
approximant factors and the remaining exact factors. The sum is the finite
geometric identity `epsilon sum_{j=0}^{d-1}(1+epsilon)^j=(1+epsilon)^d-1`.
All constants in (35) are independent of spatial volume and `beta` on
`m>=mu`. Applying either full chart map multiplies (35) by at most the
explicit bracket in (31), so every contact is included. For example, a
two-row contact changes by at most

\[
 \bigl[2\cdot512(1023/1024)^k+
             512^2(1023/1024)^{2k}\bigr]
     \sup_U\|f(U)\|_2\sup_U\|g(U)\|_2.
\tag{36}
\]

For any same-box approximants `P^{[k]},Q^{[k]}`, the normalized reflected
error is explicitly

\[
\begin{aligned}
 &|\langle\Theta P\,Q\rangle_m
     -\langle\Theta P^{[k]}\,Q^{[k]}\rangle_m|\\
 &\le\|P-P^{[k]}\|_\mu\|Q\|_\mu
       +\|P^{[k]}\|_\mu\|Q-Q^{[k]}\|_\mu.
\end{aligned}
\tag{37}
\]

For a reflected square take `Q=P`. This controls the change of the negative
part in (19) by the same vanishing approximation error, while making no
claim that the original defect itself vanishes. All time-smearing and
whole-word composition bounds persist by (5),(21),(31).

The marked derivative version follows from the already proved actual bound
`r!6144^r 512(1023/1024)^k` and row/word telescoping, with the actual derivative
direction lengths retained. Finite products of `D`, `1-D`, and such fixed
marked rows follow by another finite telescoping product. The finite-range
approximants use the actual path-polynomial link functions, not a replacement
gauge ensemble or a one-background norm estimate.

## 6. What is and is not imported from November

The donor is
`OpenAI-chiral-20261115@986dd35e0c0c930b90b0cd5886fb066ff7126be0`.
Its [`Cliff.lean`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Cliff.lean)
supplies the literal spin matrices used in (11), not a changed convention.
Its [`Marked/Journey/Smokestack.lean`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean)
explicitly distinguishes the `Metered.tally` norm bound from `Metered.fund`
reflected positivity and uses separate reflected-product/cost laws in
`twiceX`, `twiceCash` and `homestead`. The distinction is retained here.

The present result establishes its own complete massive adjoint source norm,
time-word map, reflection and local approximation on the actual SU(2)
Majorana functional. It does not import the donor's `fund`, even-only dyadic
argument, RG histories, physical massless normalization or continuum limits.
It also does not claim that this source test norm equals the donor's `cash`
or that a change of notation instantiates the donor's `Metered` structure.

## 7. Acceptance boundary and verification

- **B04 candidate:** (9)–(32) give the actual reflected Euclidean temporal
  source representation, a source-faithful full-word insertion map, complete
  coincidence contacts, an inverse to every raw minor, and explicit bounded
  test and pairing norms. Every representation/transport error is zero.
- **B05 candidate:** (6),(18),(21),(31),(32) bound every fixed-degree bounded
  local physical word, its adjoint, reflected products and contacts uniformly
  in spatial volume on `m>=mu>0`. Equations (6a)–(6c) retain separately the
  exact physical-spacing factors for point and smeared fields. No massless
  or ultraviolet estimate is inferred.
- **B06 candidate:** section 5 supplies exact common local embeddings and
  actual volume-uniform overlap-dressed approximants, including full contacts
  and reflected-form errors. Separate box expectations need not coincide.
- **Still open:** B02 positivity/vanishing defect, B03's corresponding
  positivity-qualified interface, B07 common positive spatial hierarchy,
  B08/B09 critical trajectory, B10 regulator compatibility and C14 massless
  physical source bounds. Chart contacts here do not close E03.

The separately executed `sources20_temporal_check.py` checks the original
spin/reflection signs, complete thermal Wilson-kernel reflection on an actual
finite adjoint gauge lattice, and full finite exterior-algebra contact,
inverse, translation, reflection and saturated-minor identities. Its finite
models support those algebraic signs; the all-volume estimates are the
analytic proofs above, not an extrapolation of numerical diagnostics.

**Signed:** GPT-6 Astra Pro `/root/overlap_sources20`, under Li Botao.
