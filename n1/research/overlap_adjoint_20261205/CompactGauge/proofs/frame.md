# A single field for the rectangular comparison

## Lift and change of chart

Work at fixed component and correction data of [the face sum](index.md).
An orbit of the four holonomies gives the lattice with periods
$n_s\Lambda_{\mathcal O}$, where $\Lambda_{\mathcal O}\subset\mathbb Z^4$
fixes one chosen copy. There are $|\mathcal O| n_s^4$ sites. An edge
carries one simple link between the indicated copies with residual
diagram transport. This change of labels permutes four spin variables
per color and preserves the Berezin volume. The shortest nonzero
translation has length at least $n_s$. Spin signs are those of the
lifted path, including when a closed path upstairs has positive sign.
Haar variables are independent on distinct edges before weighting.

Use parallel charts and write $b$ for the projection of the actual
closed correction $C$ into this center. Let $R$ be the odd ratio,
$T$ straight subdivision in each direction, $P$ nearest block
projection as a cubical chain map. Put $b'=T^*b$. If $l_x$ is the
actual tree from $TPx$ to $x$, on $e:x\to y$ choose a two-chain in
the lifted rectangle with boundary $l_x+e-l_y-TPe$. Write $c_e$
for $b$ evaluated on that chain. All such fillings agree by
contractibility. Summing the boundaries around a square, on a tree
edge and along one subdivided edge gives respectively

$$
 dc=b/(P^*b'),\qquad c|_{\rm tree}=1,\qquad T^*c=1 .
$$

For any local primitive $dz=b$ the tree-gauge link of $zV$ is

$$
 z(TPe)c_e V(l_x)V_e V(l_y)^{-1}.
$$

Thus the predictor at a coarse edge $E$ is
$Q^b_E(V)=z(TE)^{-1}Q_E(zV)$ with the same site choices in
every occurrence. The root endpoint transformations cancel a change
of primitive. Fine edge relift by $a$ changes the coarse link by
$T^*a$ with the compensating inverse coboundary on the two-cochain.
The correction and tree translations have Haar Jacobian one on all
free links conditional on the trees. There is no global primitive in this argument. Indeed $P$ and $T$
are tensor products of the interval chain maps and $PT=1$. On
a lifted plaquette the oriented sum of the four chosen fillings
minus $p-TPp$ is a cycle. Its evaluation is one by $db=1$.
For a tree edge the filling itself is a cycle, and on a subdivided
edge the sum of fillings is a cycle since the intervening tree
paths cancel. This proves all three identities on the universal
lattice. Deck changes apply the same diagram automorphism to
both sides. In particular the induced coarse two-cochain is
closed with the same periods in the local system. A relift by
$a$ multiplies $c_e$ by
$a(TPe)a(l_y)a(e)^{-1}a(l_x)^{-1}$. Thus both $v_e$ and
the replicated coarse link below gain the single factor $a(TPe)$.
The predictor gains $a(TE)$ by taking the new primitive
$za^{-1}$. With two primitives on overlapping stencils use
one rectangle containing both. Their ratios there are vertex
gradients. The minimizing frame by uniqueness, and each sampled
axial frame by endpoint cancellation, transform by that same
vertex gauge. The shared site instruction and the discrepancy
are unchanged. Thus the tag probabilities and the translated
Haar likelihood still have total mass one. This also treats
a nonsplit component law. Only the flat identifications of
the component system, transported along $T$ and the block
trees, were used to obtain the closed correction. No simple
flat connection in this class was assumed.

## Repair with bounded determination

Use the cubical cell partition and dependence radius of
[repair §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_occupied_repair_dec24.md)
with [signed instructions §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_spin_repair_dec25.md).
On a cover, draw the cyclic deletion colors on the translation
cycles of the actual period group. The short windows in the rule
and on its marked enlargement inject once the period exceeds twice
their diameters. Two determining sets separated by more than twice
the radius plus the comparison range have at least one omitted
letter between runs in every relevant cycle. The cyclic deletion
identity (November (118.3)–(118.4)) gives the product law on these
runs, including for one set against a union. In a short lifted box
the adjacency lists are precisely the lifted ones. Extra frame
variables below are independent by cell. No two sheets are assigned
the same draw at a common projected site.

Use the chord $r(u)=\|1-L(u)\|_{\rm HS}/\sqrt l$ on a simply
connected simple factor $S$. Test the uncorrected long links only
after trivializing $b$ on the **whole** determining rectangle.
Use a Haar frame at every vertex of each possible cell, shared by
all reads of that cell, and an independent uniform finite diagram
and Chevalley frame for the net. Transport back after the test.
This makes a change of primitive a change of the Haar frames,
and a diagram change a permutation of the instructions. The real
trace chord is invariant. For the Chevalley involution this follows
from inversion on a maximal torus. No covariance of a particular
first net point is assumed.

Here is the group-dependent part of the repair. In the cell
construction with scale $C_0$ and bounded aspect ratios, a passing
frame makes link errors at most $1/C_0$. A ratio of two fits with
bounds $K/C_0,K'/C_0$ varies by at most $(K+K')/C_0$ per edge.
On rescaling to the unit cell these boundary data have bounded
Lipschitz norm. Extend matrix entries to the continuous boundary by
real Lipschitz extension and project back in a fixed tube. The
distance to the group before projection is bounded by $C/C_0$.
For a face of dimension $1,2,3$ a boundary map fills because
$S$ is connected and $\pi_1(S)=\pi_2(S)=0$. For the last equality,
in the torus fibration the simple-root spheres of the flag give
a basis of $\pi_2$ by its even cells and simple connectivity. Their
boundaries are the simple coroot basis of the torus lattice, so
the boundary map is injective.

To bound the filling constant take a finite uniform net of this
equi-Lipschitz family. Fill its members, approximate on a fine
triangulation inside the tube and interpolate to the given boundary
by short geodesics on a collar. A nearby boundary map differs by a
small logarithm. Extend this logarithm entrywise in the Lie algebra,
project to the closed chart ball and multiply back into the net
filling. These finitely many bounds are independent of $C_0$.
Gluing in increasing dimension only requires the fits on the
three-faces of a four-cell. Its interior vertex frames are free.
For a failed cell choose the first element of a finite frame net
of mesh $1/C_0$ fitting the processed boundary with slack $2/C_0$.
Use its pure gauge on unassigned edges. A passing test restricts
to every subordinate cell, hence retains the original links.
Thus all corrected plaquettes have chord at most $4K_{\rm last}/C_0$
for a fixed final constant. Choose $C_0$ to put this below the
required cap. On a determination window of width $H$ with chords
at most $t_{\rm rep}$, sorting to axial paths costs at most
$C H^2t_{\rm rep}$. Require this to be at most $1/C_0$. There
is no three-sphere filling assumption. All tests are Borel by
compactness and finite selection. More explicitly, in one higher cell trivialize its entire
boundary in the same primitive. The earlier fits on boundary
cells remain fits there, after multiplying by the vertex
ratio. Begin with the vertex frames and process the boundary
faces in increasing dimension. On each face compare the
already fixed boundary against its stored fit, extend that
ratio by the preceding construction and left multiply the fit
by the extension. On a new edge the correction costs at most
its Lipschitz constant divided by $C_0$. Previously assigned
values are unchanged. There are at most three passes, with
bounded aspect ratios even on the subdivided faces. This
constructs one fit on the **whole** processed boundary. Pick
arbitrary interior frames, round each entry by at most $1/C_0$
in the group net and test the boundary edges with the stated
slack. On the newly assigned edges the pure-gauge differences
then have zero fit error. This gives the claimed constant for
any incident plaquette, whether its edges were assigned on
one or several passes. The proof selects Borel net points,
so no measurable choice of a continuous filling is required.

For clarity about the period lattice, put $h=384$ and take
the separation radius $r=1000H$ in this paragraph. Store the
cyclic words for every displacement of maximum norm between
one and $hr$ on $\mathbb Z^4/(n_s\Lambda_{\mathcal O})$.
Store the independent orientation marks on the lattice with
periods multiplied by $h$. A color reads the first array
within $hr$ at $x$, the other within $h^2r$ at $hx$.
Signed permutations act by simultaneous relabeling and left
action on the marks. If the quotient records agree at distinct
lifts within $r$, an affine identification $T$ maps the first
site to the second. Its first $h$ iterates move by at most
$hr$. A nonzero $T^h x-x$ would force two equal neighboring
letters for that displacement by iteration of the identification.
Otherwise the orbit closes on the lift. Its sum is within
$r h(h-1)/2$ of $hx$ and is fixed in the second array.
The free action on its mark forces the linear and bit actions
to be identity. A translation of finite order on the lift
is zero. This proves properness. Impose a side threshold
above twice all determining diameters including one maximal
displacement. On a short union the runs on every cycle are
then exactly the lifted runs. Cutting at the missing letters
in November (118.3) gives the same restrictions as on the
infinite lattice. For two sets at distance greater than $3hr$
their windows have no adjacent pair across the two sets and
the auxiliary windows are disjoint. Enlarge by twice the
full subsequent read radius for the actual outputs. This
proves the needed product assertion including absence tests.
The count of sites in any radius-$b$ ball is at most $(2b+1)^4$,
also in a winding region.

## Direct use of the actual column field

Let $U_*$ be the independently repaired coarse reference. At the
fine input keep the original incoming reference $X=V_*$, or the
actual $V$ on the bare collar. Use **raw** fine tree products
$h_x=V(l_x)$. In the same parallel frame set

$$
\begin{aligned}
 v_e&=c_e h_x V_e h_y^{-1},&
 u_e&=(U_*)_{Pe}\quad (1\text{ on collapsed edges}),\\
 k_e&=\exp\!\left[\chi\!\left(r(v_eu_e^{-1})^2/d_0^2\right)
                         \log(v_eu_e^{-1})\right]u_e,&
 F_e&=h_x^{-1}c_e^{-1} k_e h_y .
\end{aligned}
$$

Here $\chi$ is smooth between zero and one, one through argument
one and zero from four on. Use zero Lie coordinate outside the chart.
Every eigenangle of the small relative matrix shrinks, hence
$r(k_eu_e^{-1})\le 2d_0$. Tree edges satisfy $k_e=1$ and $F_e=V_e$.
For coarse corrected cap $\eta$,

$$
 r(b_p F_p)\le\eta+8d_0,\qquad
 r\big(F(TE)(U_*)_E^{-1}\big)\le2R d_0 .
$$

Indeed a replica square is degenerate or a full coarse square.
Use $dc$ in the first estimate and $T^*c$ in the second. Fix the
tolerance $\delta$ of [the varying bands, §4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_schedule_bands_dec26.md)
after converting it to faithful chord by the local operator Lipschitz
constant of the adjoint. Take $\eta<\delta/4$ and
$0<d_0<\min(\delta/16,\delta/(2R))$ inside the logarithm chart.
Impose also the smaller adjacent rank and graph caps and, at the
bare step, a ball with $w>0$. These choices concern auxiliary
links only.

Take the literal smooth raw-tree comparison column of
[Integrand §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_occupied_integrand_dec24.md),
including its ordered path average. The three arguments of the
rectangular computation are now

$$
 S=S(F),\qquad P_0=P_{\rm fine}(F),\qquad H=P_{\rm coarse}(U_*).
$$

The graph and scalar on its fine side also use $F$. This selects
a common fine field **before** making any inverse. There is no
need to continue an inverse computed in an incompatible frame.
The fine projection in incoming insertions is still
$P_1=P_{\rm fine}(X)$. On the whole bare measured list there is
no such preprojection. The auxiliary column acts by substitution
in the centered characteristic polynomial. Its empty value is
the original bra, for every choice of column. It does not change
the noisy physical measurement of [the exact block](block.md).

The identity with the relative-frame correction is useful for
checking phases. For a repaired-tree clip $V_f$ based on $h_*$
let $r_x=h_x^{-1}(h_*)_x$. Then $r\cdot V_f$ agrees in frame with
$F$. Their clipped links can differ on nontree edges. If $v(Y)$
denotes the paired dressed occupied state at $Y$, and $\Gamma$
here denotes exterior second quantization, then

$$
 \Gamma(r^{-1})v(r\cdot V_f)=v(V_f).
$$

The gauge acts as identity at roots. On the occupied range it
carries paired basis vectors to paired basis vectors, so there
is no determinant phase. Equivalently on $4d$ local modes expand
$\Gamma(O)$ on the orthogonal color change $O$ repeated on spin as

$$
 \sum_{\substack{I,J,\ |I|=|J|\\\mathrm{occupation\ subsets}}}
 \det O_{I,J}\ a_I^\dagger
 \prod_{\substack{k\\\mathrm{local\ modes}}}(1-a_k^\dagger a_k)\,
 (a_J^\dagger)^* .
$$

The ordered creators make the rows of the matrix units. Minors
have modulus at most one by exterior unitarity. This costs at most
$8^{4d}h^{16d}$ with slot price $h\ge1$, is even and conserves
number. Such a rotation alone cannot fix a different path argument.
In the direct calculation below one comparison takes $v(F)$ all
the way to $v(X)$, so neither that rotation nor a second inverse
expansion is needed.

If all determination windows pass and the sampled coarse discrepancy
is small, repairs are inactive and $F=X=V$. Indeed axial sorting
bounds the internal links and crossing differences by $C_R t$ on
a window of chords $t$. For the minimizing predictor the axial
competitor costs at most $C_R t^2$. Every positive summand obeys
that bound and the connected rooted comparisons give the same
$C'_R t$ by telescoping. Add the actual predictor discrepancy to
get the clip test. Use a strictly smaller protected window so
every ordinary derivative there agrees as well. A nonzero path
difference has a witness among the traversed links, both tree
paths, the replica and their full determination records. A changed
nontree link need not change either tree. This retains the support
correction in [the C16 audit, §§1–2,6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/actual_C16_analytic_revalidation_20261231/C16-corrected-unmarked-analytic-clauses.md).

## Paired states on all strata

Use exterior creation $a^\dagger$ and removal $a$ in the original
orthonormal site, spin and color order. Put $P_\pm=(1\pm\mathrm{chir})/2$,
$\Pi=(1+\operatorname{sign}H_W)/2$. Take the volume $\Psi_P$ of a
quaternionic range in pairs $(u,-J\bar u)$. The pair matrix has
upper entry one, and the paired change has determinant one.
Write $\Omega_+=\Psi_{P_+}$ and $X_{\rm op}=P_+Ja^\dagger+P_-a$.
It annihilates $\Omega_+$, as in the
[ket correction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md).
The adjoints in reverse word order on that ket give an orthonormal
basis. Write $\Phi(v;\eta)$ for the linear polynomial map with
coefficient $\langle\Omega_+,(X_{\rm op})_I v\rangle$ on increasing
left-source words $\eta_I$. Then

$$
 \int d\lambda\,e^{\lambda^T CD\lambda/2+\eta^T\lambda}
             = e^{\eta^TC^{-1}\eta/2}\Phi(\Psi_\Pi;\eta).
$$

In fact $D=P_+\Pi+P_-(1-\Pi)$. On a paired eigenline of
$P_+\Pi P_+$ of eigenvalue $c^2\in(0,1)$ use $s=\sqrt{1-c^2}$
and the matching minus vectors $P_-\Pi u/(cs)$. The block of
$D$ is $\left(\begin{smallmatrix}c^2&cs\\-cs&c^2\end{smallmatrix}\right)$
on these two pairs. The empty, mixed and top coefficients with
the contact removed, in units of that fragment's
$\operatorname{Pf} C=-1$, are $c^2,cs\,i\sigma_2,-s^2$, by the two-pair
Pfaffian. This is the expansion of the wedge
$c^2|12\rangle+cs(|14\rangle-|23\rangle)+s^2|34\rangle$
against the filled plus bra. On unmatched lines the two-source
coefficient is $+1$ on an empty plus pair and $-1$ on a filled
minus pair. Matched lines give one. Pair permutations are even
and the product of the local orientations is $\operatorname{Pf} C=1$.
Thus this calculation of [the original words (1)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
works for every $d$. In field order use $i^k$ and
$a+Ja^\dagger=X_{\rm op}-C^{-1}X_{\rm op}^\dagger$ on $k$ raw slots.
Every surplus and kernel coefficient is retained.

At the bare level the single-lattice kernel has a local extension
on arbitrary argument lists. Use $T=1-H_W^2/49$,
$\|T\|\le q=97/98$ on [the physical collar](finite.md).
In the binomial series of $(1-T)^{-1/2}$ group powers into blocks
of a fixed length $k$ and a remainder shorter than $k$.
Radially cut the site block of $T^k$ between Hilbert–Schmidt radii
$\sqrt{4d}q^k$ and $2\sqrt{4d}q^k$. This is unchanged on support.
The two matrix sums at a small connected length rate $\sigma$
are bounded by $C_d(1+k)^4 e^{C\sigma k}q^k$ if a block read is
charged by its enclosing radius. Choose $k$ large and then the rate
small for a bound below $1/2$. If charging the entire determining
set instead, first choose $k$ at rate zero and use continuity
at that fixed $k$. The remainder and any fixed number of
differentiated blocks cost finite constants times a polynomial
in the block count. This gives the localized extension needed
in products, including all paths inspected in taking a block.

## Ordered changes with the correct charge

For a regional comparison of two projections $P,P'$ define the
quadratic rotation generator

$$
 B^\dagger(T)=\tfrac12(a^\dagger)^T TJ a^\dagger,\qquad
 K(T)=\tfrac\pi2(B^\dagger(T)-B^\dagger(T)^*) .
$$

For a projection the paired rotations commute, each sending the
empty pair to the filled pair with coefficient one at parameter
one. Since $[K(P),K(1)]=0$,

$$
 Q=e^{K(P'-1/2)}e^{-K(P-1/2)},\qquad Q\Psi_P=\Psi_{P'} .
$$

Dress on the left with the new graph and scalar and on the right
with the inverse old ones. The dressing of $P$ is
$e^{-I}\bigwedge(1+C_{\rm gr})$ with
$C_{\rm gr}=(1-P)G_{\rm gr}P$. Here $I,G_{\rm gr}$ are the stationary
scalar and graph coefficients, and $C_{\rm gr}^2=0$. Both dressings
commute with the exterior degree $N_{\rm occ}$.

Replace links from $F$ to $X$ in components joined when they meet
a common plaquette. At every intermediate array each corrected
plaquette belongs to one endpoint in the same correction class.
At the top the full physical cap applies, below it use the common
reference cap. The gap path in
[the projection lemma, §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_occupied_bands_dec24.md)
uses exchanges of adjacent shifts. These cost at most the adjoint
operator chord of a corrected face, also on the diagram cover.
The absolute second Fourier moments of the path are bounded at
the specified filter order. Choose the cap to make the induced
error smaller than half its free gap. The rank is consequently
the Wilson rank there. By [the orbit residue](index.md),
successive ranks on the **same** cover differ by multiples of
$m_{\rm ad}=2h^\vee$. Apply to each dressed change in its actual
order the projection

$$
 \frac1{m_{\rm ad}}\!
 \sum_{\substack{0\le j<m_{\rm ad}\\\mathrm{cyclic\ rotations}}}
 e^{2\pi i jN_{\rm occ}/m_{\rm ad}} Q_{\rm dressed}
 e^{-2\pi i jN_{\rm occ}/m_{\rm ad}} .
$$

Every summand has the same action on its incoming ket by the rank
difference. On words this operation merely deletes nonneutral
charges. Use one such rule per holonomy orbit. The total bra can
still carry nonzero residue. In particular a twisted two-source
amplitude can survive. Since $m_{\rm ad}\ge4$, changes, contractions
and neutral graph dressings cannot generate a same-type quadratic
in the unmarked **local comparison**. An orientation reversal
exchanges the two projections with their complements and exchanges
creation and removal with phases $-i,i$ by the particle-hole lift
of [rotation §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_occupied_rotation_dec24.md).
It preserves the centered generators and reverses the charge.
Use this covariance between the transformed backgrounds.

Let $Q_j$ now include the projection. For any incoming exterior
polynomial $B$, write $E_{P_1}(B)$ for its particle creators on
$1-P_1$ and hole removals on $P_1$. For the actual substitution
$\mathcal C_S$,

$$
 \mathcal C_S E_{P_1}(B)v(X)=
 \mathcal C_S E_{P_1}(B) Q_k\cdots Q_1 v(F).
$$

This identity holds also with a complete raw list inserted to the
left in its specified order. Each hybrid read records both endpoint
determinations, membership, priority, missing changes, and all
shared choices. A test returning false is a read. Decide the
union before splitting contributions into connected components.

For a region of $p$ sites the difference of the two centered
quadratic generators has weighted sum at most $C p h^2$. Indeed
subtract equal path terms first and use the site-hit estimate
where a read meets the region. The derivative of
$e^{tD_1}e^{-tD_0}$ is its left product by
$e^{tD_1}(D_1-D_0)e^{-tD_1}$, for the two generators $D_i$.
Conjugation acts linearly on each letter by the canonical
anticommutators. The two weighted matrix sums of this action are
at most $e^C$ by the series for $0\le t\le1$. The ordered simplex
divisor at $j$ hits is $j!$, hence the cost is at most
$\exp(C' p h^2)$. The number-preserving graph generators obey
the same calculation, the scalar difference the diagonal hit
bound. Fixed derivatives cost polynomials in $j$ and in path
length at a smaller rate. No estimate uses a nonzero overlap
between the two states.

## Rectangular contraction and the three lists

Use the fine and coarse spaces $\mathcal F,\mathcal G$, with
their chiral subspaces indicated by signs. In
$\mathcal F_+\oplus\mathcal G_-$ use $A_F u=(u_+,S u_-)$ and
$A_G w=(S^* w_+,w_-)$. If the column is multiplied by $e^{z/2}$,
multiply both occurrences by that factor under holomorphic
continuation. In paired volumes the exterior substitution satisfies

$$
 [(\mathcal C_S v)\wedge w]=
 [(\bigwedge A_F)v\wedge(\bigwedge A_G)w],\qquad
 \Phi(\mathcal C_S v;\eta)=\Phi(v;S^T\eta).
$$

Testing by all minus slots leaves the plus bra unchanged. A plus
creator passes through by equality of the two columns, a minus
removal by contraction of the product of degree one above the
top. Both signs agree since the degree shift is
$2d(V_c-V_f)$ with the actual coarse and fine site counts.
This proves the two formulas even on singular columns.

The auxiliary map from $\operatorname{ran}P_0\oplus\ker H$ is
$A(u,w)=A_F(1+C_{\rm gr})u+A_G w$ in the **same** $F$.
The two Gram gaps proved in [the scale calculation](history.md)
give its inverse with component rows $K,T$. Thus the scalar is
$\det_{\mathbb C}A$, with logarithm $\tfrac12\operatorname{Tr}\log(AA^*)$
for the real paired matrix, and the output graph is $-TA_G H$.
A perturbation uses the series of $\operatorname{Tr}\log(1+A^{-1}\delta A)$.
The ordered contraction for creator followed by removal is
$y^*M x$, $M=(1+C_{\rm gr})K A_F$, for removal followed by
creator it is $y^*(1-M)x$. Like types do not contract.
These follow by eliminating the input columns and splitting
letters with the oblique projector $M$ as in
[the rectangular identities (3)–(7)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_occupied_determinant_dec24.md).
Incoming ends still have $1-P_1,P_1$ respectively.
A measured slot is kept raw with its original contact rule.
Invertibility of the physical $D$ plays no role.

First remove repeated signed slots on the incoming exterior list.
Reduce the **entire** ordered list of changes at each coordinate
by the canonical algebra before estimating matchings. Its basis
is $1,a^\dagger,a,a^\dagger a-1/2$. Products of $q$ occurrences
cost at most $2^q$ with at most two surviving symbols. Keep the
first origins and join all coincident supports even on deletion.
Use the antisymmetric contraction inside this list. Treat measured
words as a separate ordered list, reducing repeated bare canonical
slots within their specified products with their contact terms and
keeping every origin. Thus at most three copies of each signed
coordinate are needed. For an arbitrary **fixed** external list
one may equally leave those finitely many slots distinguished.
No multiplicity factor growing with the number of changes enters.

Include copy, spin and color in each directed target. If the open
sum is at most $s_R$ and both contraction sums at most $b_R\ge1$,
order the slots, send from the smaller label and require exactly
one receipt at the indicated full target. The three costs relative
to $h$ per input slot are $s_R,b_R/(u h^2),u$ for open, send and
receive. Taking $u=\sqrt{b_R}/h$ gives
$s_R+2\sqrt{b_R}/h$. The artificial powers cancel on every match.
With $s_R\le C_jR^{-3/2}$ choose $h$ after $R$ so the total is
at most $(C_j+1)R^{-3/2}$. A comparison letter costs at most
$2(1+h s_R+2\sqrt{b_R})$ including deletions, a fixed cost
absorbed by the region estimate. This is the
[ordered bound (1)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_occupied_regions_dec24.md)
with the correct projection and a full raw roster.
