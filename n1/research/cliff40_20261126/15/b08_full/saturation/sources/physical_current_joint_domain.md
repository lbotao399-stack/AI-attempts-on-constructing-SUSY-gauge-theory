# Complete physical-current sources and the actual bare-coupling response

26 November 2026, America/Los_Angeles. Human operator: Li Botao
(`lbotao399-stack`). Author: ChatGPT, GPT-6 Astra Pro,
`b08_connected_transfer` agent. Task: Issue149 / `cliff40-15`, B08.
Main inspected: `96ed5dd0ef900f1f511f68ef41460427bc97c39f`.
Prior PR166 packet: `ccb6a64cf2389a91575fad98a52d820d5fbf77ad`.
The source registry pins every imported proof. A separate AI review
is required for acceptance of this new component.

**Result.** The actual first canonical Wilson law admits the entire
original physical current family, simultaneously with the complete
colored source family, at an explicit positive radius in its one-copy
connected logarithm. A further explicit bare-coupling radius controls
the complete normalized gauge kernels, including their fine-field
dependent denominators. The physical-current, bare-mass, bare-coupling
and coarse-response series have one common connected bound `b/2`,
retained radius two, and positive radii independent of volume.

The complete fine compact domain is integrated. The real coarse
background remains in the previously admitted intrinsic family.
This is not a bound after the integral over every coarse background,
nor a lower bound for the original current determinant. B08 remains
open; the accepted Wilson score remains 40.

## 1. Exact current family and compact source-map prices

The current conventions are those of
[the original Ward identity](sources/current_and_ward.md):

\[
 F_{\mu\nu}=\frac18\sum_{p\in\operatorname{clover}_{\mu\nu}}
                         (U_p-U_p^{-1}),\qquad
 T_a=-i\sigma_a/2,\qquad \beta=4/g^2,
\]
\[
 \chi=\sum_a\gamma(F^a)\lambda^a,\qquad
 S_\mu=\sum_a\gamma(F^a)\gamma_\mu\lambda^a,\qquad
 T_0=\sum_{i=1}^3\sum_a\gamma_iF_{0i}^a\lambda^a,
 \quad
 \gamma(F^a)=\sum_{\mu<\nu}\gamma_\mu\gamma_\nu F_{\mu\nu}^a.
 \tag{1}
\]

There are six four-spinor source families in (1): `chi`, the four
`S_mu`, and `T_0`. The `chi` in (1) is the physical composite; the
retained integration coordinate called `chi` in the following Gaussian
formula keeps its original, distinct meaning. No coupling is divided
out of (1).

The exact forest identities in
[the physical-source theorem](sources/physical_ward_sources.md),
equations (5)--(10), cancel every orbit rotation from these physical
currents. The twelve canonical colored source components at each fine
site retain their original endpoint Haar rotation. Stack those twelve
rows and all twenty-four physical rows into the existing source map
`F`. Thus its site block is thirty-six by twelve. All original
independent forest Haar variables remain in the integral.

Use the inherited positive support exponent `a`, compact component
radius `s`, and complete matrix-atom `row` and `root` norms of
[the compact inverse theorem](sources/global_compact_inverse_logarithm.md),
Section2. The rectangular source blocks use the same full operator
norm; matrix products have the same row/root inequalities.

For a fundamental link, the complete coefficient majorant of its
Pauli exponential at radius `s` is `exp(3s/2)`. A four-link word,
including its algebraic inverse continuation, therefore costs at most
`exp(6s)`. Since `F^a=i Tr(sigma_a F)`, one word has complete color
coefficient norm at most `2 sqrt(3)` times its matrix coefficient norm.
The four clover leaves and both orientations have total absolute
coefficient `8/8=1`. A single plane consequently costs
`2 sqrt(3) exp(6s)`.

Every Clifford product in (1) is unitary on the full four-spinor.
The current maps `chi,S_mu` each have six plane terms and price
`12 sqrt(3) exp(6s)`; `T_0` has three terms and price
`6 sqrt(3) exp(6s)`. The stacked physical map is bounded by their sum,

\[
 5\cdot12\sqrt3 e^{6s}+6\sqrt3 e^{6s}=66\sqrt3 e^{6s}.
 \tag{2}
\]

Their complete six-plane support has thirty-three fine vertices;
all of them are within distance two of the insertion. Declare this
whole connected support also for the electric subfamily. At most
thirty-three translates of this declared set contain a given fine
root. The canonical colored map has a singleton endpoint and price
`exp(3s)`. Hence the following fixed majorants apply at every compact
fine field, with every Taylor coefficient included:

\[
 \boxed{\begin{aligned}
 \operatorname{row}(F)&\le e^{a+3s}+66\sqrt3 e^{33a+6s},\\
 \operatorname{root}(F)&\le e^{a+3s}+2178\sqrt3 e^{33a+6s}.
 \end{aligned}}                                             \tag{3}
\]

Use the right sides of (3) whenever these norms appear below. They
bound row and column sums: each source block maps to its actual fine
site, and its transpose has the same full operator norm. Periodic
identifications reduce the support counts; winding paths and thermal
seam signs are retained. These are local analytic prices for the
actual physical source functions, before gauge integration.

## 2. Every source coefficient and its actual mass displacement

Keep the complete lifted inverse, forest average and retained operator,

\[
 G=(D_W(m)+Q^\dagger Q)^{-1},\qquad
 D_{\rm out}=3I-3QGQ^\dagger,\qquad |m|\le1/2592.
\]

The source-inclusive fine Gaussian identity is still exactly

\[
 \rho_U=3^{-6V_c}\mathcal W_f\exp(q_2),\qquad
 q_2=-\frac12\chi^TCD_{\rm out}\chi
       +\sqrt3\eta^TFGQ^\dagger\chi
       -\frac12\eta^TFGC^{-1}F^T\eta .                       \tag{4}
\]

Here `eta` contains all thirty-six sources per fine site, on the left.
All mixed colored/physical contacts are in the last term. Formula (4)
follows by substituting the actual field-dependent rows before the fine
Majorana integration; it is not a substitution made after averaging.
The source map is independent of the bare mass and bare coupling at
fixed original fine links. Every exponential degree is retained.

The source proofs give `row(Q),root(Q),row(Q^dagger),root(Q^dagger)
<=9 exp(81a)`. Use the fixed uniform majorants
`row(G)<=(32/11) B_16` and `root(G)<=(384/121) V_N B_16` from the
compact inverse theorem; its `V_N` is not the whitening volume `v_N`.
At retained radius `h=2` and common source radius `r_eta<=1`, the
source-containing part of (4) has rooted norm at most `r_eta J_eta`,
where the now-admitted complete source price is

\[
\begin{aligned}
 J_\eta={}&432\sqrt3\,h\,9e^{81a}
  \left[\operatorname{root}(F)\operatorname{row}(G)
       +\operatorname{row}(F)\operatorname{root}(G)
       +\operatorname{row}(F)\operatorname{row}(G)\right]\\
 &+648\left[
       2\operatorname{root}(F)\operatorname{row}(F)
                                 \operatorname{row}(G)
       +\operatorname{row}(F)^2\operatorname{root}(G)\right].
                                                               \tag{5}
\end{aligned}
\]

The factors are `36*12=432` and `36*36/2=648`. Counting all entries
before exterior antisymmetrization enlarges the norm. In the contact
term both rooted `F` placements are included. No source degree or
coincident contact is removed.

All mass identities in
[the complete mass-atom theorem](sources/complete_source_mass_jets.md)
apply to this mass-independent map. In particular, the full first
mass price is

\[
\begin{aligned}
 J_{\partial_mq_2}={}&72h^2\,243e^{162a}
       [2\operatorname{root}(G)\operatorname{row}(G)
                         +2\operatorname{row}(G)^2]\\
 &+432\sqrt3\,h r_\eta\,9e^{81a}
       [\operatorname{root}(F)\operatorname{row}(G)^2
       +2\operatorname{row}(F)\operatorname{root}(G)
                                      \operatorname{row}(G)
       +\operatorname{row}(F)\operatorname{row}(G)^2]\\
 &+648r_\eta^2
       [2\operatorname{root}(F)\operatorname{row}(F)
                                      \operatorname{row}(G)^2
       +2\operatorname{row}(F)^2\operatorname{root}(G)
                                      \operatorname{row}(G)].
                                                               \tag{6}
\end{aligned}
\]

The scalar price is the inherited `J_s=6 root(G)`. For a complete
complex mass series at radius `r_m row(G)<=1/2`, the exact inverse
series gives

\[
 \operatorname{row}(G(m+\delta)-G(m))_{r_m}
       \le2r_m\operatorname{row}(G)^2,
\]
\[
 \operatorname{root}(G(m+\delta)-G(m))_{r_m}
       \le6r_m\operatorname{root}(G)\operatorname{row}(G).
                                                               \tag{7}
\]

Apply the product inequalities to all three source kernels in (4).
The mixed coefficients in (7) are respectively `2,6,2`, bounded by
three times `1,2,1` in (6). The contact coefficients are `4,6`, bounded
by three times `2,2`. Thus the complete logarithmic density ratio has
rooted norm at most

\[
 r_m(2J_s+3J_{\partial_mq_2}).                              \tag{8}
\]

This is the same exact ratio as in the pinned
[joint mass/coarse theorem](sources/joint_mass_coarse_domain.md),
with the new source prices (3)--(6). The fine lifted Pfaffian, its
trace score and the full original-original contact remain. The
external retained Gaussian is frozen at the real center; every
part of its physical mass displacement is in (8).

## 3. An actual bare-coupling radius with the kernel denominator

Hold all original compact fine links fixed. The normalized kernel
is determined by its actual numerator and normalized Haar measure:

\[
 K_\beta(\bar U_e\mid U)=
 \frac{\exp[\beta\operatorname{Tr}(\bar U_e^{-1}M_e(U))/2]}
 {\displaystyle\int_{SU(2)}
       \exp[\beta\operatorname{Tr}(V^{-1}M_e(U))/2]dH(V)}.
                                                               \tag{9}
\]

Here `M_e` is the unchanged average of all eighty-one prescribed
fine transports. Its norm is at most one on every real compact fine
configuration. In (9) the trace divided by two lies in `[-1,1]`.
The positive real normalizer defines a probability measure on `V`.
Consequently its ratio at `beta+delta_beta` to its value at `beta`
is the expectation of the entire exponential of `delta_beta` times
that bounded real trace.

At radius `r_beta`, the full absolute coefficient norm of this
normalizer ratio minus one is at most `exp(r_beta)-1`. For
`0<r_beta<=1/4`, the logarithm series therefore has complete norm

\[
 -\log(2-e^{r_\beta})\le2r_\beta.                         \tag{10}
\]

Indeed `e^r<=1/(1-r)<=4/3` on `0<=r<=1/4`, and the derivative of
`-log(2-e^r)` is `e^r/(2-e^r)<=2`; its value at zero is zero.
The exact normalized-kernel logarithmic ratio thus has norm at most

\[
             r_\beta-\log(2-e^{r_\beta})\le3r_\beta.
                                                               \tag{11}
\]

This includes the denominator as a function of every fine link in
the original kernel support. That support has at most 162 fine
vertices; at most eight such supports meet a fine root. The ratio
and its logarithm are nonzero/analytic on this disk by their actual
convergent series. No positivity of a complex measure is assumed.

The original Wilson gauge action is
`S_W=2 sum_p(2-Tr U_p)`. Since `g^(-2)=beta/4`, one plaquette in its
bare-coupling logarithmic ratio has norm at most `2 r_beta`, support
size four, and at most twenty-four translates through a fine root.

Use the same fixed finite whitening as the actual one-copy proof.
An original support of size `|Y|` expands to at most `v_N |Y|` cells,
and a transformed root costs at most `81 v_N` fine roots. The whole
bare-coupling potential family therefore has rooted norm, with
the required weight `exp(3b|X|)`, at most `B_beta r_beta`, where

\[
 \boxed{B_\beta=81v_N
           [48e^{12bv_N}+24e^{486bv_N}].}                  \tag{12}
\]

Every fine field, including values outside a good indicator, is
included: the exponential coordinates still represent compact links.
No inverse coupling was lost in (12), because the differentiated
variable is the original bare `beta=4/g^2`.

For these new beta-ratio weak factors the norm is the supremum over
real compact integrated fine links of the complete external beta
series, and later the complete external beta/coarse series. This is
exactly the globally bounded weak-factor norm used by the one-copy
theorem. A uniform complex fine-link disk for the normalized kernel
denominator at large beta is neither assumed nor proved here.

## 4. One simultaneous domain and the exact mixed budget

Fix the real center and the volume-independent one-copy parameters
of [the actual parameter theorem](sources/one_copy_parameter_selection.md).
Its base bad-block, scalar and retained-source families have total
elementary norm at most `b/4`. Treat all thirty-six original sources
here as the new weak family (4); the complete density is unchanged.
The bare input has no additional generated correction.

Use the following strictly positive radii, in this order:

\[
 \boxed{r_\eta=\min\left\{1,
     \frac1{162v_N(J_\eta+1)},
     \frac{b}{2592v_N(J_\eta+1)}\right\}.}                 \tag{13}
\]

In (5), `J_eta` uses `h=2` and does not depend on `r_eta`.
Then compute (6) at that radius and choose

\[
 \boxed{r_m=\min\left\{
 \frac1{2\operatorname{row}(G)},
 \frac1{162v_N(2J_s+3J_{\partial_mq_2})},
 \frac{b}{2592v_N(2J_s+3J_{\partial_mq_2})}\right\}.}       \tag{14}
\]
\[
 \boxed{r_\beta=\min\left\{
        \frac14,\frac1{2B_\beta},\frac{b}{32B_\beta}
                         \right\}.}                       \tag{15}
\]

The complete source and mass potential sums after whitening are at
most one half; their Mayer sums are bounded by twice their potential
sums. Equations (13)--(15) give `b/16` for each of the complete
source, mass, and bare-coupling Mayer families.

For simultaneous coarse changes, retain every cross coefficient.
At the real coarse center `bar U_0`, the exact additional exponent is

\[
 (\beta+\delta_\beta)
 \frac{\operatorname{Tr}\{[e^{-ia_e\cdot\sigma/2}-I]
                         \bar U_{0,e}^{-1}M_e(U)\}}2 .       \tag{16}
\]

The denominator in (9) is independent of the coarse argument and
cancels only in this last ratio; it already occurs in (11). Let the
inherited geometry constant be `B_response=648 v_N exp(486 b v_N)`.
The common coarse-component radius is

\[
 \boxed{\sigma_{\rm coarse}
   =\frac23\log\left[
       1+\frac1{\beta+r_\beta}
            \min\left\{\frac12,\frac{b}{32B_{\rm response}}\right\}
                      \right].}                           \tag{17}
\]

The complete joint norm of (16) is at most
`(beta+r_beta)(exp(3 sigma_coarse/2)-1)`. With the actual support
count in [the coarse-response proof](sources/original_variable_coarse_response.md),
the whole joint coarse Mayer family costs at most `b/16`.
The `r_beta` in (17) explicitly pays the mixed bare-coupling/coarse
term; using the old radius with only `beta` would omit it.

All added factors are even and belong to the same complete coefficient
algebra. The exact elementary budget is

\[
 \boxed{\varepsilon_{\rm joint}
       \le\frac b4+\frac b{16}+\frac b{16}
                      +\frac b{16}+\frac b{16}=\frac b2.}  \tag{18}
\]

The two tree inductions in
[the one-copy logarithm proof](sources/one_copy_connected_logarithm.md),
equations (9)--(10), require only `epsilon<=b`. Thus (18) is within
their proved domain. The hard domain, decorated bad-block measures,
entire source polynomial, fine Pfaffian, normalized kernel
denominators, and every scalar change-of-variable factor are kept.
All reference variables and their normalizations remain frozen at
the real center. Complex marks are inserted into that actual law,
not into an assumed new complex probability measure.

## 5. The connected physical-source theorem and all mixed responses

Let `Xi` be precisely the exact integrated factor in the one-copy
identity. Use its original connected supports `P`, retained monomial
index `I`, and full original-source multi-index `alpha`, now including
all thirty-six source components. Write `n,k` for the powers of the
bare-mass and bare-coupling increments, and `ell` for the full coarse
Pauli-coordinate multi-index. These are Taylor coefficient indices,
so their factorials are included in the coefficients. Then

\[
 \boxed{\displaystyle
 \sup_x\sum_{P\ni x}e^{b|P|}
 \sum_{I,\alpha,n,k,\ell}
   |[(\log\Xi)_P]_{I,\alpha,n,k,\ell}|
   2^{|I|}r_\eta^{|\alpha|}r_m^n r_\beta^k
                            \sigma_{\rm coarse}^{|\ell|}
                       \le\frac b2 .}                     \tag{19}
\]

This is a connected bound for the actual physical-source functions,
not an inference from a two-replica connected indicator. The proof
uses their complete compact prices (3), the genuine one-copy product
reference and disjoint decorated measures, and the two convergent
connected regroupings of the cited theorem.

The body-normalized complete source logarithm is exactly the frozen
retained quadratic plus `log Xi(chi,eta)-log Xi(0,0)`. This subtracts
only coefficients empty in retained and original sources; every
nonempty coefficient retains (19). Its mixed derivative at the
real center has the rooted bound

\[
 \boxed{\displaystyle
 \frac{n!\,k!\,\ell!\,b}
      {2r_m^n r_\beta^k\sigma_{\rm coarse}^{|\ell|}}.}       \tag{20}
\]

Every source coefficient is still summed at radius `r_eta` and
retained radius two. The physical bare-coupling derivative in (20)
includes the original gauge action and the actual normalized-kernel
score; it is not a derivative at fixed scaled fluctuation coordinates.

The sixteen original time-slice Ward tags are obtained by their
unchanged linear substitutions into the physical sources in (1).
The centered differences have coefficients `+1/2,-1/2`; the spatial
sums retain every site. At `t=N/3`, `3|N` and `N>=6`, the probe at
slice zero and the `chi` insertion at slice `t` are distinct. Each
local physical source is replaced by at most one such tag, with
coefficient of absolute value at most one. Hence all sixteen tags
may have radius `rho_W=r_eta` without enlarging the complete
coefficient norm. Identifying several local source generators with
one common time-slice tag is an exact exterior-algebra substitution;
coincident source powers vanish by their original exterior identity.
The assigned integration supports remain the full original supports.

## 6. B08 scope and remaining estimates

Equation (19) closes the physical-current source-map admission left
explicitly open in PR166's preceding relative-Gaussian packet. It
also supplies actual mixed bare-coupling responses of that admitted
family, with a positive radius independent of volume. It does not
by itself make the root sum an estimate for the separated physical
current determinant after retained integration and all coarse fields.

The source family proved here contains all currents in (1), every
canonical colored source, and all their products and mixed contacts.
The full Ward variation of a current and the point-split cubic
action-defect source are different, nonlinear fine-fermion insertions.
Their separate absolute bounds do not automatically admit them into
(19); no such extension is claimed in this component.

The real centers still obey the admitted intrinsic coarse-curvature
domain. Coefficients of its fixed-center expansion can depend on the
entire center through the stationary coordinate and whitening matrix.
The theorem does not claim intrinsic local dependence on that base
field, inclusion of the coarse complement, or a generated-history
intake. Complex mass/coarse/coupling disks do not enlarge the stated
real-history intake.

The common physical partition cancels from the original Ward ratio.
No separate quantitative physical-partition lower-bound prerequisite
is added here. The interacting raw-current determinant margin,
relative response at its signal scale, endpoint signs and physical
slope remain unproved. Original RC prescribes bare
`g_N^2=K_0/log N`; the fixed-output condition RC' is distinct and
additionally needs its actual output-coupling derivative.

## 7. Exact verification

`python3 -I -B verify_physical_current_joint_domain.py --check`
checks all source pins, all four clover words in every plane and their
complete thirty-three-vertex support, full Pauli/Clifford/current
matrix identities, the thirty-six-source block dimensions and
contact coefficients, exact mass-mark product multiplicities,
the beta-normalizer power-series identity with exact finite measures,
joint beta/coarse cross terms, and every rational budget inequality.
The written analytic arguments prove the uniform bounds; finite
fixtures certify only the identities they execute.
