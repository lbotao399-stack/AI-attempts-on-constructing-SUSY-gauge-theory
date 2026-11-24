# Exact overlap assembly and the full compact first-step logarithm

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
compact-complement agent. Parent: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This note matches the actual finite-volume compact Wilson–Majorana
integral to the all-order Gaussian activity theorem. It proves the
exact overlap representation and a quantitative smallness condition
for its physical activities. The statement is uniform in volume and
at every fixed real coarse field in the previously proved intrinsic
curved domain. All compact configurations, holonomies, Majorana
coordinates and original source coefficients remain.

The conclusion is a full first-step connected logarithm at fixed
real coarse field. Analytic dependence on the varying coarse field
and an induction on interacting renormalization steps are separate
obligations; the fixed-background support labels here do not settle
them.

The inputs are:

* [exact_gaussian_rough_identity.md](exact_gaussian_rough_identity.md);
* [rough_support_summation.md](rough_support_summation.md);
* [global_compact_majorana_atoms.md](../extraction/global_compact_majorana_atoms.md);
* [positive_cut_gaussian_stability.md](../curved/positive_cut_gaussian_stability.md);
* [gaussian_activity_convergence.md](../quartic/gaussian_activity_convergence.md).

Every coefficient envelope below is taken coefficient by coefficient
before its sum, as required by these inputs.

## 1. Support reserves and the reference factors

Use the complete gauge Gaussian \(H\) and the actual compact reference
factors in the exact identity. For uniform displayed constants take
\[
 h=\frac1{6816},\qquad H\le25\mathbf1,\qquad
 R=g^{-1/8},\qquad r=gR=g^{7/8}.
 \tag{1}
\]
The identity-coarse case has a stronger on-site gap and obeys these
same sufficient estimates.
Here \(h=1/6816\) is used only as a common lower bound in inequalities.
The exact identity and \(Z_{\rm site}\) keep the actual flat on-site
coefficient \(1/3408\) when the coarse field is identity. Its Gaussian
normalizer is never replaced by the curved one. In the compact ratio
the exact on-site coefficients cancel from the one-link Gaussian
ratio, and its remaining suppression with the larger actual gap
is bounded by the weaker displayed suppression.

Choose \(a>0\) with a reserve large enough that the global Majorana
atom theorem holds at fine support exponent \(16a\). In terms of
that theorem's exact \(N,V_N\), sufficient restrictions are
\[
 16a\le
 \min\{1/64,\log(4/3)/V_N,\log2/18\},\qquad
 a\le\frac1{324},\qquad
 a/81<\frac1{3489792000}.
 \tag{2}
\]
The atom theorem's component radius is \(s>0\); impose \(r\le s\).
All its matrix constants, and hence the coefficientwise bound \(B\),
are fixed before choosing the complete lattice volume.

In this note \(\mathcal Z\) denotes the relative compact integral
after the central original-source factor has been restored inside
the forest-Haar integral of the exact identity. Only the scalar
and retained Gaussian reference factors stated next are kept outside.

The oriented retained Gaussian and the exact scalar fine Pfaffian at
the reference field are kept as the explicit prefactor in equation
(22) of the global atom theorem. The two central original-source
terms in that equation stay inside the independent forest-Haar
integration. They have a connected atom decomposition; write its
entire logarithm as a sum of those atoms, without removing a source
coefficient. Their complete fine-rooted norm at exponent \(16a\) is
at most
\[
 S_0=(2\Lambda_{\rm row}+\Lambda_{\rm root})
       \left(432\sqrt3\,N_\eta+\frac12N_\eta^2\right).
 \tag{3}
\]
The original source map has the exact coefficientwise forest-orbit
bound \(N_\eta\) specified by that theorem.

## 2. Primitive GOOD factors with their exact exclusion tags

For every primitive factor distinguish its full declared cell support
from its exclusion tag. The tag records precisely whether the factor
is present when a compact bad core is chosen. A source or background
path in the declared support is retained even when no Gaussian
coordinate on that path is active.

For a good cell \(x\), let \(\mathbf1_x\) denote its actual indicator
that all 244 link vectors have norm at most \(R\). Its cutoff factor
is
\[
 \mathbf1_x=1-(1-\mathbf1_x).
 \tag{4}
\]
The nonconstant activity in (4) has support and exclusion tag
\(\{x\}\). There is exactly one such cutoff label per cell.

For each link \(e\) belonging to \(x\), take the Haar activity
\[
 \mathbf1_x\,[j(g\phi_e)-1],
 \tag{5}
\]
with tag \(\{x\}\). For every positive scalar action atom, including
the on-site atoms, subtract its complete quadratic polynomial and
write the remainder divided by \(g^2\) as
\[
 N_A(\phi_A)=S_A(g\phi_A)/g^2-\phi^TH_A\phi/2 .
 \tag{6}
\]
For the on-site terms this uses their exact on-site Hessian.
Use the activity
\[
 \left(\prod_{x\in A}\mathbf1_x\right)[e^{-N_A}-1],
 \tag{7}
\]
whose tag is its entire declared cell support \(A\).

For every global nonconstant fine-density atom \(\mathcal F_Y\),
use
\[
 \left(\prod_{x\in\mathrm{cell}(Y)}\mathbf1_x\right)
                        [e^{\mathcal F_Y(g\phi)}-1].
 \tag{8}
\]
Its declared support and tag are the full cell image of \(Y\).
In particular its tag is not reduced to the subset on which its
current scalar coefficient has active Gaussian dependence.

Finally each connected central original-source atom contributes its
entire exponential minus one. Its exclusion tag is empty. Such an
atom is present for every choice of compact bad core and retains all
its forest variables and source endpoints. The large retained
reference Gaussian is kept as its exact separate reference factor,
not treated as a small activity.

For a fixed compact bad core \(D\), multiply \(1+\)activity over
exactly the labels whose tags avoid \(D\). The product of the factors
(4) for cells outside \(D\) makes every other exterior field good.
On that domain (5), (7), and (8) equal their original exact Haar,
scalar and fine-density factors. Outside that domain the product
vanishes. Thus these bounded measurable extensions give the exact
GOOD factor in the compact identity. In particular a fine atom
whose full declared path meets \(D\) is excluded from (8) and was
already assigned to the rough insertion. It is not lost or counted
twice.

The infinite product over fine and central source labels converges
absolutely in each finite volume by their complete rooted coefficient
bounds. It can first be treated with a finite label cutoff and then
passed to the limit. No fermion-degree cutoff is introduced.

## 3. Exact overlap grouping, including every tag constraint

Use the rough activities already constructed in the exact identity
by joining all their assigned full source supports. They have disjoint
declared supports in any compatible rough family. Each rough label
retains its actual bad core, its original positive matrix \(V\), and
its complete compact integral.

Expand the permitted \(1+\)GOOD factors of Section 2. The resulting
term consists of a rough family and a set of distinct primitive GOOD
or central labels. It is allowed exactly when:

1. the original rough family obeys its exact disjoint-support rule;
2. every selected nonempty exclusion tag avoids the union of its
   compact bad cores;
3. each original GOOD factor is selected at most once.

Build the overlap graph of the full declared supports of all selected
labels, rough and GOOD together. Join its connected components.
Every rule just listed is now internal to one joined component:
if a tag meets a rough core, their declared supports intersect; if
two copies of a primitive label were selected, their identical
support intersects; and two overlapping rough supports intersect
by definition. There is therefore no remaining constraint between
distinct joined components other than disjointness of their original
declared supports.

Multiply all factors of one joined component on their common
Gaussian variables. Its normalized Haar integral uses every forest
variable in that component. Forest variables of distinct components
are independent because the declared supports include their
locations. Perform this Haar integration at this stage, before any
connected logarithm.

Keep the original rough-core data as part of the joined activity's
label. In particular its positive matrix \(V\) is fixed by its actual
rough members. Do not replace all such matrices by a larger form
on the entire declared support: that would charge a cut determinant
to unintegrated source paths without justification.

This constructs an exact compatible gas
\[
 \boxed{\displaystyle
 \frac{\mathcal Z}{Z_H}
   =\mathbb E_{\gamma_H}
      \sum_{\{i_1,\ldots,i_n\}\ {\rm compatible}}
                     F_{i_1}(\phi)\cdots F_{i_n}(\phi),}
 \tag{9}
\]
including the empty-family term one. The original scalar and retained
Gaussian reference factors remain outside this displayed relative
quantity, exactly as specified in Section 1. Here compatibility is
disjointness of the **original joined declared supports**. It implies
disjoint Gaussian and forest integration blocks. An overlap of paths
added later solely by the Gaussian forest expansion does not introduce
a new exclusion.

Conversely, any compatible family of joined labels reconstructs one
allowed original term by unpacking its labels. The tag conditions are
internal and unchanged. The overlap components are unique, so this
operation and the grouping operation are inverse. This proves the
exact identity (9), rather than only an upper bound on a proposed gas.

All rearrangements are justified first in finite volume. The compact
coefficient envelopes sum absolutely; the fine-label products do also.
For every simultaneous rough selection,
\(H-\sum_iV_i\ge h\mathbf1\). The remaining Gaussian absolute majorant
therefore has an integrable positive quadratic form. These facts
permit Fubini and the finite-volume label limits. The uniform
smallness needed for a connected logarithm is proved next.

## 4. The hard cutoff's simultaneous tilted Gaussian cost

Use the exact exponents of the positive-cut theorem:
\[
 p=\frac{340800}{340799},\qquad
 \delta=\frac1{340799}.
 \tag{10}
\]
For every Gaussian forest interpolation, the precision after the
positive rough tilt is at least \(h\delta\mathbf1\). If a selected
cutoff label occurs in a cell, its original event implies
\(\sum_{e\in x}|\phi_e|^2>R^2\). For \(k\) distinct such cells, use
the exponential Markov bound with \(t=h\delta/4\) on their \(732k\)
coordinates. The tilted covariance has norm at most
\((h\delta)^{-1}\), so its complete exponential moment is at most
\(2^{366k}\). Hence
\[
 \mathbb P_{\rm tilted}(\text{all these cutoff events})
       \le 2^{366k}e^{-h\delta R^2k/4}.
 \tag{11}
\]
The test cells need not be independent. They are distinct by the
exact original-label rule. They may lie in a rough collar; the
simultaneous positive precision bound already includes its matrix.

After the \(1/p\) power in the same single Hölder estimate as the
Gaussian theorem, the charge per cutoff cell is exactly
\[
 q_{\rm cut}(g)
   =2^{366/p}e^{-h\delta R^2/(4p)}
   =2^{366/p}\exp[-g^{-1/4}/9291571200].
 \tag{12}
\]
Here \(4\cdot6816\cdot340800=9291571200\).
Equation (12) is a proved joint Gaussian moment charge, not a
pointwise bound less than one on the indicator.

## 5. Explicit weights of all primitive families

All estimates in this section use coarse-cell support exponent
\(4a\).

The complete scalar positive-atom coefficient budget is \(10^7\)
at component radius \(1/1920\), by the curved GOOD theorem. Every
such scalar budget is already rooted at a coarse cell: that proof
counts \(32224\) per anchor cell and at most 81 neighboring anchor
cells before giving \(10^7\). It therefore needs no additional
factor 81 here. The fine-rooted Majorana and source budgets below
have their separate explicit factor 81. Every
atom has zero constant and linear term, and (6) removes its entire
quadratic term. Consequently its remaining coefficient norm has
total degree at least three. Since its support has at most 81
cells and \(e^{324a}\le e<3\), its full rooted remainder bound is
\[
 G(g)=3\cdot10^7\cdot1920^3\,g^{5/8}.
 \tag{13}
\]
This is the exact inequality obtained by multiplying each Taylor
coefficient of degree \(n\ge3\) by
\((1920g^{7/8})^n/g^2\) and bounding it by
\(1920^3g^{5/8}\) times its input coefficient weight.
If \(G(g)\le1\), the exponential-minus-one activities (7) have
rooted weight at most
\[
                    3G(g)=9\cdot10^7\cdot1920^3g^{5/8}.
 \tag{14}
\]

For the Haar factor,
\[
 \|j(u)-1\|_{r}\le e^{3r^2/2}-1\le3r^2
 \tag{15}
\]
when \(3r^2/2\le1\). The first bound follows from the absolute series
for \(\sin(\sqrt{u\cdot u}/2)/(\sqrt{u\cdot u}/2)\), bounded by
\(\exp(3r^2/4)\), and then squaring it. There are 244 link factors
per cell. The coarse support weight is at most \(e^{4a}<3\).
Thus (5) has total rooted weight at most
\[
                         2196g^{7/4}.
 \tag{16}
\]

The GOOD fine-density logarithm has bound \(3rB\) per fine root
at the reserved input exponent. There are 81 fine sites per cell,
so its coarse rooted logarithm bound is \(243rB\). If this is at
most one, (8) has rooted activity bound
\[
                         729B\,g^{7/8}.
 \tag{17}
\]
Likewise the central original-source logarithm (3) gives a coarse
rooted activity bound \(243S_0\) when \(S_0\le1\).
The cutoff family (4), charged only through the proved moment
(12), has coarse rooted weight at most \(3q_{\rm cut}(g)\).

For rough activities, apply the rough-support theorem with its
parameter equal to \(4a\). Its input fine exponent is then exactly
\(16a\), and its output coarse exponent is \(4a\). Charge the actual
cut determinant once using its rank bound. Define
\[
\begin{split}
 q_{\rm rough}(g)
 =\left(\frac{\pi^3}{2\sqrt2}\right)^{244}
 \exp\left[
 -\frac{g^{-1/4}}{6816\pi^2}
 +1296a+729B
 +\frac{29646}{p}\log(340799)\right],\\
 \epsilon_{\rm rough}(g)
 =\left(\frac{1+e^{-8a}}{1-e^{-8a}}\right)^4
       \frac{q_{\rm rough}(g)}
                  {1-389376q_{\rm rough}(g)} .
\end{split}
\tag{18}
\]
The rough theorem gives that rooted output whenever its denominator
is positive and \(\epsilon_{\rm rough}(g)\le4a\).

Combining all six families gives the actual primitive majorant
\[
\boxed{\begin{split}
 \epsilon_{\rm primitive}\le{}&
 \epsilon_{\rm rough}(g)
 +9\cdot10^7\cdot1920^3g^{5/8}
 +2196g^{7/4}
 +729Bg^{7/8}\\
 &+3\cdot2^{366/p}e^{-g^{-1/4}/9291571200}
 +243S_0 .
\end{split}}
\tag{19}
\]
Every term has its stated physical origin. In particular the rare
Gaussian cutoff is distinct from the actual compact rough integral.

## 6. The overlap-grouped activities meet the Gaussian norm

Apply the same nonnegative overlap-tree recursion as in Section 5
of the rough-support theorem to all primitive families together.
The weights used here include the proved rank charge and the
proved cutoff charge. They are precisely the weights required by
the Gaussian theorem, not asserted pointwise bounds for the
unbounded or indicator factors.

A joined activity's coefficient envelope is at most the product of
the primitive envelopes. Its rank charge is no larger than the
product of the rough rank charges, because its positive matrix is
their sum. Its cutoff labels are distinct, so its exact cutoff
charge is the product of (12). The tag constraints and uniqueness
restrictions only reduce the absolute majorant. Retaining the
rough-matrix and cutoff labels through the grouping makes these
statements apply to each individual Gaussian activity.

If \(\epsilon_{\rm primitive}\le2a\), the elementary rooted-tree
induction, using input exponent \(4a\), gives
\[
 \sup_x\sum_{i:x\in Y_i}
       w_i e^{2a|Y_i|}
             \le\epsilon_{\rm primitive}
 \tag{20}
\]
on coarse supports. To check the exponent, a root with support \(Y\)
has children whose total incoming weight is at most
\(|Y|\epsilon_{\rm primitive}\le2a|Y|\); this consumes the
difference between the two displayed support exponents.

Lift a coarse support to its complete fine cells, at most 81 fine
sites per cell. Set
\[
                         a_{\rm Gaussian}=a/81.
 \tag{21}
\]
Then (20) is exactly the Gaussian theorem's input bound at fine
support exponent \(2a_{\rm Gaussian}\). Every Gaussian coordinate
and forest variable is included in that lift. The actual 732
coordinates per cell obey the theorem's upper count of twelve
per fine site.

Let \(\mathcal B,\mathcal B_{\rm root}\) be the explicit covariance
budgets (11)–(13) of the Gaussian theorem, evaluated with
\(a_{\rm Gaussian}\). Choose a fixed positive target
\[
 \epsilon_0=
 \min\left\{
 a,\frac12,\frac{a_{\rm Gaussian}}{96\mathcal B},
 \frac{a_{\rm Gaussian}}4,
 \sqrt{\frac{a_{\rm Gaussian}}{4\mathcal B_{\rm root}}}
 \right\}.
 \tag{22}
\]
If \(\epsilon_{\rm primitive}\le\epsilon_0\), all its explicit
conditions follow:
\[
 48\mathcal B\epsilon_{\rm primitive}
        \le a_{\rm Gaussian}/2,\qquad
 \epsilon_{\rm primitive}
       +\mathcal B_{\rm root}\epsilon_{\rm primitive}^2
        \le a_{\rm Gaussian}/2 .
 \tag{23}
\]
The exact compatibility relation of (9) has the required properties:
compatible activities have disjoint Gaussian/Haar blocks, and every
incompatible pair shares a vertex of its original declared support.
New covariance connector paths carry norm support and do not change
that original relation.

## 7. One explicit nonempty physical parameter domain

To make the conditions quantitative without a circular choice of
source radius, first evaluate the constant \(B\) with \(N_\eta=1\);
use that larger value in every displayed bound. It is finite and
independent of volume. Choose a strictly positive original-source
bound satisfying
\[
 0<N_\eta\le
 \min\left\{1,
 \frac{\epsilon_0}{
 1458(2\Lambda_{\rm row}+\Lambda_{\rm root})
                      (432\sqrt3+1/2)}\right\}.
 \tag{24}
\]
Then \(243S_0\le\epsilon_0/6\). The universal original source map
retains the full forest path in each coefficient support. Its
coefficientwise rooted bound is
\(2916e^{36a_{\rm atom}}\) times the common source radius, where
the global atom theorem uses input exponent \(4a_{\rm atom}\).
Here \(a_{\rm atom}=4a\), so a common original-source radius at most
\[
                       \frac{N_\eta e^{-144a}}{2916}
 \tag{24a}
\]
satisfies the required bound. The factor 2916 is \(36\cdot81\)
and includes the full forest-path root count. Every original
coefficient is kept; only its positive norm radius has been specified.

Impose all original saddle, curvature, mass and scalar-kernel
restrictions, together with \(g\le1/81\), \(g^{7/8}\le s\), and
\(g^{7/8}\le1/1920\). The following five additional positive bounds
make each remaining term of (19) at most \(\epsilon_0/6\):
\[
\begin{split}
 g&\le
 \left[\frac{\epsilon_0}
                   {54\cdot10^7\cdot1920^3}\right]^{8/5},
 \qquad
 g\le\left(\frac{\epsilon_0}{13176}\right)^{4/7},\\
 g&\le\left(\frac{\epsilon_0}{4374B}\right)^{8/7},\\
 g&\le
 \left[
 9291571200\log\!\left(\frac{18\cdot2^{366/p}}{\epsilon_0}\right)
 \right]^{-4}.
\end{split}
\tag{25}
\]
For the rough term, put
\[
 S_{8a}=\left(\frac{1+e^{-8a}}{1-e^{-8a}}\right)^4
 \tag{26}
\]
and use
\[
\boxed{\displaystyle
 g\le
 \left[
 \frac{1}{
 6816\pi^2\left[
 244\log\!\left(\frac{\pi^3}{2\sqrt2}\right)
 +1296a+729B+\frac{29646}{p}\log(340799)
 +\log\!\left(
    \frac{S_{8a}+389376\epsilon_0/6}{\epsilon_0/6}\right)
 \right]}
 \right]^4.}
\tag{27}
\]
Equation (27) is exactly the sufficient condition of the rough
support theorem with target \(\epsilon_0/6\). It also makes its
denominator positive. The assumptions \(G(g)\le1\),
\(243rB\le1\), and \(S_0\le1\) used above follow from these stronger
smallness bounds and \(\epsilon_0\le1/2\).

All right sides are positive fixed numbers. Thus their common
intersection is a nonempty coupling interval, uniform in the
complete lattice volume and on the stated real coarse domain.
These bounds are sufficient bounds; their numerical smallness
does not justify replacing any physical integral by its quadratic
Taylor polynomial.

## 8. Actual first-step conclusion and its exact scope

By the Gaussian activity theorem, (9) has an absolutely convergent
connected logarithm in the complete even coefficient algebra.
The final connected fine support weight is
\[
                         a_{\rm Gaussian}/2=a/162>0,
 \tag{28}
\]
and its rooted complete coefficient norm is at most
\[
 \epsilon_{\rm primitive}
       +\mathcal B_{\rm root}\epsilon_{\rm primitive}^2
                         \le a_{\rm Gaussian}/2.
 \tag{29}
\]
This includes every order and every original source contact. The
reference Gaussian and scalar prefactors specified in Section 1
remain exact. A source-free normalization is the actual scalar
body of this same convergent integral; its inverse is obtained
from the negative of its actual connected logarithm. A retained
physical Pfaffian is never used as a denominator.

Every compact bad cell is integrated in (15) of the exact identity;
the GOOD indicators and their Gaussian complements appear through
their exact algebraic expansion. The complete original compact
configuration space has therefore been included. The result is
uniform in finite volume and retains arbitrary holonomies within
the actual real curvature domain.

The present theorem does **not** identify support labels at a fixed
real saddle with the analytic functional dependence of that saddle
on varying coarse arguments. It also does not prove the same
hypotheses for every interacting input at later scales. Those two
remaining applications, and the precise extraction required by
the frozen milestones, must be established before completion
credit is assigned.
