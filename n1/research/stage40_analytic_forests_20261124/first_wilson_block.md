# First Wilson block: intrinsic analytic compact logarithm on a coupled domain

24 November 2026. Human operator Li Botao. AI author ChatGPT (GPT-6.2).
Issue 27, C12/C13, Wilson–Majorana. Input and scope as in
[analytic_covariance_forests.md](analytic_covariance_forests.md).
This is a first-block proof at a coupling-dependent coarse radius;
it is not a repeated interacting-step theorem. It requires a separate
review before milestone credit. The original mass interval is
|m|<=1/2592. No physical field or source degree is removed.

## 1. The exact local center and a different positive reference Hessian

Use the exact staircase and forest Haar coordinate change from
[staircase_reconstruction.md](../../stage35_followup_20261124/compact/staircase_reconstruction.md).
For every one of the 244 nonforest links per cell, write

\[
 U_e=E_e(\bar U)\exp(iu_e\cdot\sigma/2),\qquad |u_e|\le2\pi .
\tag{1}
\]

The entire principal compact domain is fixed in these coordinates.
All 80 forest orbit Haar variables per cell, all fine/retained
Majorana coordinates and original source rows stay present. Coarse
holonomies, winding paths and the original temporal spin sign are
unchanged. Use the original 81-path normalized kernel. Write delta
for the maximum fundamental coarse plaquette distance from identity.
In addition to the published coupling and mass restrictions take

\[
                         0\le\delta\le g^2 .
\tag{2}
\]

This coupled domain is deliberately smaller than the C11 fixed
positive-curvature rectangle. Fine links are not constrained by (2).

Instead of the Hessian at the nonlocal actual stationary field,
choose the positive relative-comparison action of
[the curved compact proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b43e1d592b5721c401579274741b8564e5778a1b/n1/research/stage40_connected_20261124/curved/shifted_compact_coercivity.md),
section 1:

\[
 S_{\rm rel}(u)=2\sum_p\|1-E_p^{-1}U_p\|^2+\sum_a V_{g,a}(\bar U,U).
\tag{3}
\]

The exact nonnegative decomposition of
[positive_cut_decomposition.md](../../stage40_20261124/compact/positive_cut_decomposition.md),
equation (5), holds for (3): all plaquettes used in its certified
fillings have E_p=1. Replace the other squared plaquette distances
by the relative ones in (3). Each resulting atom is nonnegative
for every real compact fine field; it and its first fine derivative
vanish at u=0. Its on-site term is
2h sum_e ||1-exp(iu_e dot sigma/2)||^2, h=1/3408.
Write the remaining finite local atoms as S_A. Their sum and the
on-site term are exactly (3), not an estimate of (3). The complete
Hessian H=S_rel''(0) therefore satisfies

\[
             h\mathbf1\le H\le (217/9)\mathbf1<25\mathbf1 .
\tag{4}
\]

The upper inequality is the Hessian consequence of the full upper
bound 217 sum_e |u_e|^2/18 in the cited proof. All finite cuts
removing non-on-site atoms preserve h. The crucial difference
from the previous real-background proof is that H is finite
range in the *actual coarse links*, not just in its fluctuation
arguments. Use the coarse-cell neighborhood radius R_0=40
as a conservative bound for all scalar supports, including the
coarse links and their endpoints, as in
[zero_centered_compact_support.md](../stage40_locality_20261124/background/zero_centered_compact_support.md),
section 3.

The original action relative to its value at E is exactly (3)
plus the curvature insertion

\[
 \Delta_p=-2\operatorname{Tr}[(E_p-1)(E_p^{-1}U_p-1)] .
\tag{5}
\]

Indeed on SU(2) the squared chord equals 2-Tr U; expansion of
the right side gives the actual Wilson difference. Each Delta_p
is retained, including its linear force. Thus no assertion
that E is stationary for the actual Wilson action is required.

## 2. Uniform local analytic estimates, and the radius on rough fields

For clarity all complex continuations here use group words and
their inverses, not complex conjugates of holomorphic coordinates.
On real SU(2), the squared distance between two matrices equals
2-Tr(A^{-1}B). That expression is its analytic continuation.
The relative-coordinate Haar factor is independent of coarse
increments and stays in the original fixed domain.

We record explicit finite constant choices; their extremely
conservative values are not intended as usable simulation
parameters. Fix a radius s_0=10^(-6) for the mixed coarse and
fine small chart. Every word in (3), its positive decomposition
and (5), including two paths in a squared distance, has at most
100 coarse/fine matrix factors, so take L_0=100. Partial products
of coarse links at a real center are unitary; after complex
increments of component size s_0, their norm and inverse norm
are <=exp(3 L_0 s_0/2). Each relative path, after removing its
coarse transport, is the identity at zero fine field even for
complex coarse links. The conjugated fine generators have norm
<=exp(3L_0 s_0)/2. Consequently the relative path perturbation
has norm at most exp(30 exp(3L_0 s_0)s_0)-1 <1/16.
The determinant square root of its arithmetic average lies in
the disk |a-1|<1/4, by the determinant estimate (11)-(12) of
[exact_normalization.md](../../stage35_followup_20261124/kernel_normalization/exact_normalization.md).
For g<=1/4 the exact normalizer has t=4/g^2>=64. The expression
(8) there yields, after multiplication by g^2,

\[
 g^2\log\{Z(ta)/Z(t)\}
 =4(a-1)-\tfrac32 g^2\log a
       +g^2\log\{(1+\varepsilon(ta))/(1+\varepsilon(t))\}.
\tag{6}
\]

Its complete holomorphic bound is uniform in g on this mixed
small chart. The bound (7) in that source makes the logarithm
zero-free. Together with the exact numerator this bounds each
normalized potential V_g by 16 on this chart. All squared word
distances there are also bounded by 16. Take L_s to be 16 times
the maximum sum of absolute scalar prefactors of a single
positive atom in equation (5) of positive_cut_decomposition.md,
including the on-site label. This finite explicitly specified
number bounds each S_A on the entire mixed chart.

Let n_0=(2R_0+1)^4 and D_0=744 n_0, which bound the number of
coarse cells and the number of combined real/complex coordinates
in one such support. Cauchy's coefficient formula with outer
radius s_0 proves coefficientwise envelopes for all local
atoms and their Hessians, uniform over real coarse centers.
For example the weighted-free full coefficient sum of a single
atom at half radii is at most L_s 2^D_0; that for a specified
second fine derivative at quarter radii is at most
16 L_s 2^D_0/s_0^2. To obtain a uniform Hessian row and column
bound multiply the latter by 732 n_0 times the maximum
finite scalar label incidence at one cell. This incidence is
bounded by the number of local labels anchored in its R_0
neighborhood (one on-site per link, two residual brackets per
nonforest link, one bracket per averaged path, one per
plaquette, and at most two per coarse edge). In particular
4096 n_0 is a sufficient bound. These conservative counts
cover every original scalar label including winding occurrences
on small tori. Shrinking the coarse radius again by the
required norm margin h/2 gives precisely the uniform
finite-range H hypothesis in the analytic forest theorem.

The complete fine series of S_A has no constant or linear
fine degree. This is an analytic identity, because the
corresponding derivatives vanish at every real coarse field.
On the GOOD balls |u_e|<=r=g^(7/8), require r<=s_0/2.
After subtracting the entire actual Hessian term, Cauchy's
complete series gives the bound

\[
 \|S_A(u)-u^TH_Au/2\|_{\rm env}/g^2
     \le L_s\,2^{D_0}(2/s_0)^3\,g^{5/8}.
\tag{7}
\]

The same bound can be used for the on-site term. This is a
coefficientwise coarse envelope after the real fine coordinates
have been substituted; no fine Taylor degree is omitted.
The original Haar j(u) differs from one by a bounded multiple
of r^2 on these balls and is identically independent of coarse
increments. For instance its entire Taylor series gives
|j(u)-1|<=2r^2 for r<=1.

For arbitrary real fine relative links in (1), the global
normalized kernel requires a different analytic argument.
For any word with <=L_0 factors the absolute change under a
coarse component perturbation of modulus <=sigma is bounded
by exp(3 L_0 sigma/2)-1. On sigma<=1/(3L_0) this is <=3L_0 sigma.
In the original Haar integral defining the normalization, keep
the real fine variables and the integrated group element fixed.
Its exponent changes by at most

\[
                    12 L_0 \sigma/g^2 .
\tag{8}
\]

If sigma<=g^2/(48L_0), the ratio of the complex denominator
to the real positive one differs from one by at most
exp(1/4)-1<1/2: expand the exponential ratio inside the
*real normalized Haar law*. This estimate does not assume
that the arithmetic path average is invertible. Its logarithm
is bounded by four times the exponent change, by the
convergent logarithm series. The numerator potential changes
by at most 12 L_0 sigma. Thus V_g changes by at most
60 L_0 sigma. The corresponding trace word changes obey
the bound 6 L_0 sigma. Hence the change of any nonnegative
scalar atom S_A at this radius is bounded by J_s sigma,
with J_s=60 L_0 L_s (a deliberately larger choice than needed).

This establishes holomorphy of the actual normalized kernel
on the full rough domain, including cancellation points of M.
The radius is proportional to g^2, not a g-independent
rough-domain radius.

For (5), E_p is identity or one coarse plaquette. At an allowed
real center ||E_p-1||<=g^2, and its complex change is <=3L_0
sigma. The relative fine product E_p^{-1}U_p is a product of
at most four conjugated relative increments. Its difference
from one is bounded by a fixed multiple of sum_{e in p}|u_e|
on the small GOOD balls, and by a fixed constant globally
on (1), by telescoping the full ordered word. At sigma<=
g^2/(48L_0), the trace bound in (5), followed by Cauchy's
formula at half radius on the finite support, gives complete
envelopes

\[
 \|\Delta_p/g^2\|_{\rm env,\,GOOD}\le J_\Delta g^{7/8},
 \qquad
 \|\Delta_p/g^2\|_{\rm env,\,compact}\le J_\Delta .
\tag{9}
\]

One sufficient J_Delta is 10^4 2^{D_0}: the first factor
||E_p-1||/g^2<=2, every conjugation costs at most
exp(3L_0 sigma), every relative increment on GOOD is bounded
by r/2, there are four such increments, and the trace factor
in (5) is at most four. On the full compact domain use
||relative increment-1||<=2 and the same exponential
majorants. These bounds include every nonconstant coarse
coefficient, not just the value of the linear force at a center.

## 3. The complete fine source atom family at the local staircase

Use equations (15)-(23) of the pinned
[global_compact_majorana_atoms.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b43e1d592b5721c401579274741b8564e5778a1b/n1/research/stage40_connected_20261124/extraction/global_compact_majorana_atoms.md).
The proof there constructs actual finite-support inverse
polynomial atoms, then composes them with the entire path
U_e(t)=E_e exp(i t u_e dot sigma/2), and inserts the differentiated
hopping. Keep those same functions and paths, now with the local
E(\bar U). The positive all-compact lifted fine gap in that proof
holds for arbitrary real fine links and the stated signed mass
interval. Hence it applies throughout the original compact domain,
not just when the coarse field satisfies (2).

Here is the analytic support check that was missing for varying
coarse arguments. At a real center, on a staircase boundary edge,

\[
 U_e(t;\bar U_0 e^{iz\cdot\sigma/2})
 =U_e(t;\bar U_0)
  \exp\{i(\operatorname{Ad}(\exp(-it u_e\cdot\sigma/2))z)
                       \cdot\sigma/2\}.
\tag{10}
\]

On an internal edge there is no z dependence. The linear
adjoint coefficient matrix in (10) has all entries bounded
by one on the real integration domain, and each row has
absolute sum <=3. The complete fine inverse coefficient
envelopes in the source therefore compose at at most one
third of their radius. Identifying copied coarse link variables
can only decrease the resulting absolute sums. Its true
background support enlarges only by replacing each fine
boundary link by its corresponding coarse link with endpoints.
Passing to whole cell supports and reserving a fixed smaller
support exponent pays this bounded enlargement.

The differentiated hopping in the source's equations (15)-(16)
contains one factor of u_e and complete compact matrices.
Equation (10), also applied to inverse words, bounds its
full coarse coefficients by a fixed multiple of |u_e|,
uniformly in real u_e and t. Thus the same multiplication
and root placements as the source's (18)-(20) give finite
constants J_F and a_F>0, independent of volume, g and allowed
coarse center, for the full marked log-density variation:

\[
 \sup_x\sum_{Y\ni x}e^{a_F|Y|}
    \|b_Y\|_{\rm env,\,compact}\le J_F,\qquad
 \sup_x\sum_{Y\ni x}e^{a_F|Y|}
    \|b_Y\|_{\rm env,\,GOOD}\le J_F r .
\tag{11}
\]

For an explicit choice one can take the larger of the complete
rooted bounds obtained by substituting (10) in the source's
equations (12)-(19), using 2pi as the bound on the differentiated
u_e in the compact case and one in the GOOD case after
factoring r. All coefficients of the original two-form and
its scalar Pfaffian trace remain. This derivation uses the
source's sum of individual coefficient suprema; it does not
infer such envelopes from the fixed-background pointwise
norm of a summed polynomial.

In the universal original site-source family the central
original-source terms at E have the bound (23) of that source,
with the same substitution (10) in the undifferentiated
inverse. The explicit site-source radius in (1a) can be
decreased once, independently of g, to make their full rooted
norm as small as required. Other complete physical source
families require the same stated uniform map bound. These
central terms remain inside the forest Haar integral.
The scalar fine Pfaffian logarithm and the retained-only
quadratic at E are exact connected supported external terms
from the compact inverse/logarithm theorem; they are not
deleted or replaced by a mean Dirac matrix.

## 4. Actual analytic rough activities: a fixed hard domain

Put x=u/g, R=g^(-1/8). A bad cell is one with at least one of
its 244 link norms |x_e|>R. This and the full compact condition
|u_e|<=2pi are fixed, background-independent sets.

Use the exact identity (15)-(17) of the pinned
[Gaussian rough identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b43e1d592b5721c401579274741b8564e5778a1b/n1/research/stage40_connected_20261124/compact/exact_gaussian_rough_identity.md)
with H from (4), positive atoms (3), and the combined incidence
family consisting of all b_Y and the actual scalar -Delta_p/g^2.
No change to that algebraic identity is necessary: the inserted
curvature potentials are simply additional complete logarithm
atoms, assigned to rough versus GOOD by exactly the same
full-support incidence rule. Their entire exponential remains
inside the actual compact integral.

Enlarge the scalar collar radius to R_0 to include actual
background arguments, and join bad centers when their collars
intersect. For each bad component D, Gamma_D is its collar,
|Gamma_D|<=n_0 |D|. The original removed quadratic V_D is
the sum of precisely the non-on-site positive Hessians whose
declared support meets D. Enlarging the removal convention
to include a background-only intersection is harmless:
the same complete atom is restored inside the rough term and
omitted from the good term. Every actual non-on-site atom
touching a bad fluctuation coordinate is removed. Consequently
the dummy Gaussian coordinates in D have precisely the
on-site h identity, and all cut Hessians satisfy (3) of the
analytic forest theorem.

The exact one-site Gaussian normalizer in the rough ratio
has the actual h. Equation (19) of the pinned rough identity
gives the complete original compact on-site ratio

\[
 q_0(g)^{|D|},\qquad
 q_0(g)=\left({\pi^3\over2\sqrt2}\right)^{244}
                         e^{-h g^{-1/4}/\pi^2}.
\tag{12}
\]

This is a bound after retaining all original compact link
integrals and their Haar Jacobians, not an indicator
probability in the source-free physical marginal.

We now prove the full analytic coefficient envelope of the
cut factor. Use an *outer* coarse radius sigma<=g^2/(48L_0)
also smaller than the uniform small-chart radii above.
The complete nonconstant Hessian row/column envelope of
all finite scalar atoms, and hence any selected cut
subfamily, tends to zero uniformly as sigma tends to zero:
it is at most sigma divided by the original radius times
the full coefficient bound from section 2. Take sigma small
enough that this change is at most h^2/(4M), M=25.
The cut exponent for any real dummy fluctuation x is therefore
bounded on the complex polydisc by

\[
 \left|\exp(x^TV_D(z)x/2)\right|
 \le\exp\{x^T[V_D(0)+(h^2/(4M))1_{\Gamma_D}]x/2\}.
\tag{13}
\]

Use real positivity of every restored S_A before taking
the complex change estimate (8). The product of restored
compact factors has complex modulus at most
exp(C_{\rm rest}|D|), where one sufficient
C_rest=4096 n_0 J_s/(48L_0): the number of labels meeting a
bad core is at most 4096 n_0 per cell, and J_s sigma/g^2
bounds the change of each one. Cauchy's formula at sigma/2
on the complete scalar collar (at most 12 n_0 |D| coarse
coordinates) multiplies this estimate by at most
2^{12 n_0 |D|}. It gives a separate scalar bound for every
coarse Taylor coefficient, with the common positive
quadratic factor in (13). This use of Cauchy costs only
the actual scalar collar; it is *not* applied to a long
source support. Its estimate holds before the bad compact
integrals and after multiplication by their exact on-site
positive weight (12).

Expand the exponential of the complete incident curvature
and Majorana logarithm atoms into ordered lists with the
exact 1/k! coefficients. Each atom retains its entire
support and its complete coefficient envelope (9),(11).
The weighted incident sum is at most J_inc |D| for a fixed
finite J_inc (the sum of their weighted rooted bounds at
the smaller common exponent, including the bounded
coarse/fine support conversion). Assign every selected
label to the first bad component it meets. As in section 7
of the pinned identity, join all overlaps of the resulting
decorated supports before their bad integrations; never
integrate two touching source factors independently.
By submultiplicativity and coefficient convolution the
sum of complete support-weighted envelopes acquires at
most exp(J_inc |D|), with every original and retained
Majorana coefficient still present. The uniform bound
(13) then gives exactly the coefficientwise hypothesis
(2) of the analytic forest theorem for the final overlap
activities. For example when several rough components
are joined, the actual V is their sum and the added
diagonal is supported on the union of their original
disjoint scalar collars. It does not charge the length
of an unintegrated covariance or source path.

Every GOOD primitive is the same exact tagged factor as
in [the overlap assembly](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b43e1d592b5721c401579274741b8564e5778a1b/n1/research/stage40_connected_20261124/compact/complete_overlap_and_first_step.md):
one cutoff factor 1-1_bad per good cell, the original
Haar and quadratic-subtracted scalar Mayer factors,
and the fine log-density and curvature Mayer factors.
They are extended by their fixed good indicators as
specified there. Original source-only central atoms have
empty exclusion tags and remain inside the normalized
forest Haar integration. Products expand with every
original exclusion tag retained. Overlap grouping makes
compatible original integrated supports disjoint.
We have thus supplied the exact gas, not just a bound
on a candidate activity.

## 5. Noncircular selection and the complete connected bound

Choose A>0 below one sixteenth of the available support
exponents in (11) and the other original compact source
atoms. Keep enough of those exponents to take their
rooted bounds at 4A, with all scalar supports expressed
on coarse cells. Let n_0 as above and let
Delta_0=(4R_0+1)^4. A rooted bad set of n cells connected
by collar overlap has at most Delta_0^{2(n-1)} choices:
encode a deterministic depth-first walk of a spanning
tree. Every resulting decorated support is connected.
Allocate the Gaussian determinant cost (9) of the
analytic forest theorem to its actual scalar collar.
Using (12)-(13), a sufficient per-bad-cell envelope is

\[
 Q(g)=q_0(g)\exp\left[
 C_{\rm rest}+12n_0\log2+4A n_0+J_{\rm inc}
       +{732n_0\over2p}\log(2/\kappa)\right],
 \qquad \kappa=h/25 .
\tag{14}
\]

All constants here are fixed before g is decreased.
The sum of the 4A-weighted decorated labels at a
specified bad anchor is at most Q/(1-Delta_0^2 Q) if
Delta_0^2 Q<1. Convert this to all-support rooting
at exponent 2A by the connected distance estimate,
giving

\[
 E_{\rm bad}(g)
 \le S_{2A}{Q(g)\over1-\Delta_0^2 Q(g)} .
\tag{15}
\]

This is exactly the elementary decorated-component
count, now for coefficientwise analytic bounds. The
large unbounded quadratic is not counted as bounded;
its full rank cost is included in (14).
GOOD cutoffs, including ones on the exterior of
a rough collar, have the simultaneous tilted moment
cost (9) of the analytic forest theorem; their distinct
test cells need not be independent. By (7),(9),(11)
and the fixed Haar estimate, the rooted sum at 2A of
the remaining GOOD primitive weights is bounded by

\[
 E_{\rm good}(g)\le
 C_1 g^{5/8}+C_2 g^{7/8}+C_3 g^{7/4}
       +C_4 e^{-h\kappa g^{-1/4}/(8p)}+E_\eta .
\tag{16}
\]

Here C_1 through C_4 are the finite rooted sums of the
displayed local/compact majorants including the
Mayer-factor bound ||e^V-1||<=2||V|| for ||V||<=1/2;
C_4 includes 2^(732/(2p)). Their finite values follow
by the finite label incidence from section 2 and the
actual supported sum (11); they are independent of g.
E_eta is the exact central original-source atom norm,
made small at fixed positive original-source radii
as described in section 3. No smallness of the
retained-only reference Gaussian is asserted.

The exact overlap grouping of all primitive factors
has a rooted majorant at exponent A no larger than
E_good+E_bad whenever this sum is <=A: the rooted
overlap-tree induction assigns exp(A|Y|) to a
primitive and bounds its child sum by exp(A|Y|),
using the input rooted bound at 2A. This is the same
induction as (13)-(15) of the pinned
[rough support summation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b43e1d592b5721c401579274741b8564e5778a1b/n1/research/stage40_connected_20261124/compact/rough_support_summation.md).
The determinant weights and simultaneous cutoff
weights multiply in that majorant: the rank is
bounded by the sum over original scalar collars,
and the selected cutoff test cells are distinct.
The group product envelope is thus bounded by
the product of the primitive weights in (14)-(16).

Apply the proved analytic covariance forest lemma.
Choose its fixed N from (6),(7),(16), and the fixed
positive exponent b before the coupling choice.
Fix a strict allowed epsilon_* >0 no larger than
A, 1/(2B_f), A/(8d_0 B_f), and b/(2S_{2b}).
First reduce the original source radii so E_eta<=
epsilon_*/8. Then choose g_0>0 small enough that
r<=s_0/2, E_good<=epsilon_*/2 and
E_bad<=epsilon_*/2 for every 0<g<=g_0, using the
explicit monotone right sides of (14)-(16).
There is a nonempty such interval because all
g-dependent terms tend to zero and all earlier
constants are fixed. Choose the positive coarse
analytic radius in the theorem to be exactly c_s g^2:
a fixed c_s>0 sufficiently small to satisfy the
half-radius restrictions of sections 2-4 and the
covariance radius from (16) for every g<=g_0.
The cutoff exponent b and all original/retained
source radii are fixed independently of g.

The exact connected theorem yields, for the complete
relative density Xi of the block,

\[
 \boxed{\log\Xi=\sum_P W_P(\bar U,\chi,\eta),\qquad
 \sup_x\sum_{P\ni x}e^{b|P|}
       \|W_P\|_{2,c_sg^2,\rho_l}\le S_{2b}\epsilon_* .}
\tag{17}
\]

Each coefficient assigned P depends only on coarse
links in P. This includes its zero-mark coefficients:
the local staircase and finite covariance core are
actual local functions, and every long covariance
tail and all source atoms have their actual
attached supports. There is no hidden global real
stationary center. Analyticity is in the original
coarse variables, not just response marks of a
frozen real-background law. Every hard fine cutoff
and the full compact Haar domain remain fixed in
(1); every rough configuration is integrated.

Mark every primitive compact bad component before
overlap grouping. At mark radius
epsilon_*/(2 E_bad(g))>=1, (15) becomes <=
epsilon_*/2 and all other bounds remain unchanged.
Setting the mark to zero gives the actual all-good
partial integral with the same source content; all
auxiliary GOOD cutoff factors stay present.
Subtracting its connected logarithm leaves only
terms of positive mark degree. Thus

\[
 \boxed{\displaystyle
 \|\log\Xi-\log\Xi_{\rm GOOD}\|_{b,2,c_sg^2,\rho_l}
                  \le 2 S_{2b}E_{\rm bad}(g).}
\tag{18}
\]

The right side has fixed positive spatial and source
radii and exponential suppression in g^(-1/4).
It is a complete normalized connected coefficient
estimate, not a scalar rare-event probability.
No retained physical Pfaffian has been inverted.

## 6. Restore every reference factor and apply the extraction interface

The exact external factors, in the conventions of the
pinned rough and fine-density identities, are
K_0^(4V_c) exp[-9 S_W(bar U)/g^2], the full Gaussian
normalizer Z_H, the oriented scalar fine Pfaffian
at E, 3^(-6V_c), and the entire retained reference
Gaussian at E. The original orbit Haar-dependent
source cross/contact factors have already been
included inside (17). Here K_0=exp(4/g^2)/Z(4/g^2).
The scalar Gaussian normalization, including all
real coordinates, is

\[
 Z_H=\left({g^3\over16\pi^2}\right)^{244V_c}
             (2\pi)^{366V_c}(\det H)^{-1/2}.
\tag{19}
\]

For log det H the finite-support inverse/logarithm
lemma in
[finite_support_inverse_logarithm.md](../../stage35_followup_20261124/sources/finite_support_inverse_logarithm.md)
applies directly to the uniform finite-range
analytic H of section 2. Its hypotheses use the
full positive gap (4); no stationary mean
substitution is needed. The compact fine inverse
and logarithm atoms at E were checked in section 3.
These supply actual connected supported logs of
every external reference. Constants in (19) and
K_0 are sums of on-site constants. Since
1<=Z(t)<=exp(t) for real t>=0, log K_0 is between
zero and 4/g^2. The scalar classical reference has
fixed plaquette support and explicit coefficient
norm bounded by a fixed number times g^(-2).
The combined entire logarithm therefore has a
volume-independent norm on a possibly smaller
fixed exponent and the same c_s g^2 radius,

\[
 \epsilon_{\rm full}(g)\le
 L_{\rm full}[1+g^{-2}+|\log g|],
\tag{20}
\]

where L_full is the sum of the exact local reference
bounds, their fixed support weights and the bound
in (17). No reference is silently absorbed into
a small interaction. The full physical retained
Majorana integral is still required to normalize
physical Schwinger functions.

For covariance of the support representation,
group all complete coordinate indices at each
geometric endpoint before assigning each final
coefficient. The cut construction, H and its
finite polynomials transform by complete
orthogonal adjoint endpoint rotations; Gaussian
normalization, the original Euclidean balls, and
Haar integrals are invariant. The source tensors
transform with every endpoint spin/color factor.
Grouping scalar coefficient labels at fixed
geometric endpoints only reduces the absolute
majorant, and gives a covariant supported
representation. If the chosen ordering of the
bad-component assignments is not translation
covariant, average the decomposition over all
coarse translations with the original fermionic
seam lift. Its sum is unchanged because the
physical density and the connected logarithm
are covariant; the uniform rooted norm does not
increase. No spatial permutation symmetry of
the asymmetric forest is imposed.

These facts supply the first-step premise (1) of
[the 68-channel extraction theorem](../stage40_locality_20261124/extraction/covariant_complete_extraction.md)
on the actual coupled domain. Take epsilon there
to be epsilon_full(g), not the much smaller
relative bound (17). That theorem consequently
bounds at every allowed fixed g the sum of six
mass tensor coefficients by 3 epsilon_full(g),
the forty derivative tensor coefficients by
20 epsilon_full(g)/b' and the twenty-one gauge
quadratic coefficients by
epsilon_full(g)/(3 b'^2(c_sg^2)^2), where b'>0
is the smaller common exponent just specified.
The vacuum and exact complete remainder obey
its equations (14)-(18) at the indicated smaller
radii. All higher retained fermion degrees and
source/contact coefficients remain in that
remainder. In particular the classical
curvature coefficient can separately be
extracted from the exact 9 S_W/bar coupling
term; it is not a bound on a quantum running
coupling.

The result is a first-step bounded extraction
with explicit radius loss. It is not a proof
that the resulting remainder is small in the
next interacting-step input norm.

## 7. Scale consequence and the remaining acceptance gaps

Equations (14)-(18) imply a fixed C>0 and alpha=h/pi^2
such that the rough logarithmic difference is bounded by
C exp(-alpha g^(-1/4)) on the stated interval.
For any fixed total coarse derivative order m, the
corresponding coefficient norm at zero perturbation
is bounded by
C c_s^(-m) g^(-2m) exp(-alpha g^(-1/4)).
For the prescribed numerical inverse-coupling sequence
g_j=(G+j)^(-1/2) the sum is finite, explicitly

\[
 \begin{split}
 \sum_{j\ge0}(G+j)^m e^{-\alpha(G+j)^{1/8}}
 &\le G^m e^{-\alpha G^{1/8}}\\
 &+8 e^{-\alpha G^{1/8}}
   \sum_{k=0}^{8m+7}
     {(8m+7)!\over k!}\,
           {\displaystyle G^{k/8}\over
                    \displaystyle\alpha^{8m+8-k}} ,
 \end{split}
\tag{21}
\]

provided G^{1/8}>=8m/alpha so the summand is decreasing.
This follows by substitution z=(G+t)^{1/8} and repeated
integration by parts of z^{8m+7} exp(-alpha z).
It is a bound at each *fixed* derivative order, not
a common fixed-radius bound for the entire all-order
coarse analytic norm: c_s g_j^2 tends to zero.

The frozen C12 acceptance additionally needs the
global compact scalar stability and compensator bounds
for the later-depth interacting reference family,
and a scale-compatible joint norm. The present first
block has a smaller coupled coarse domain and shrinking
coarse analytic radius. It does not prove that arbitrary
later coarse configurations in the physical ensemble
satisfy (2), that the later interacting scalar action
has the positive local decomposition (3), or that
the scalar compensation for the corrected later-depth
fermion reference stays controlled. A numerical
inverse-coupling sequence is not the physical
renormalization trajectory.

C13 requires the running coefficients and all
interaction remainders in the joint norm after gauge
integration for the actual intended family. The
one-block extraction above supplies its mechanism
and a quantitative first-step bound, but (20) is not
a running-coefficient induction and its analytic
radius is not the previously fixed C11 radius.
Do not conflate this result with the full criterion
or change the 36-point ledger. No independent reviewer
has accepted the packet yet.

**Next task:** extend the analytic compact expansion
to the full fixed-curvature family with a scale-stable
coarse coefficient norm, and prove the later interacting
scalar/cut stability in the same family, then iterate
the actual extraction with the complete source and
reference factors. This also requires checking the
physical renormalization trajectory, not just
summing (21) on a chosen sequence.
