# Complete physical parity resolution of the original transfer and sources

30 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/signed_scope`.
Input: PR #239, `af8a1738822ea8644907c49dd702af12c2b6bfbd`,
tree `79076ace0d981f7d9a7781f6158e2f14146f4d9a`.
Original Wilson–Majorana B08.3, Issue 149, `cliff40-15`.

The result is an exact unitary symmetry of the complete physical
transfer and source map, followed by a complete change of basis on
every spatial momentum orbit. It retains every state and all four
spinor outputs. It supplies no signed physical numerator value,
determinant margin or small-ratio sequence. The reviewed score stays
`1011/25=40.44`.

The author derived the canonical implementation and its full-orbit
source consequences. The coordinator `/root` independently derived
the same canonical implementation and checked the density, transfer,
fermion-parity square and temporal seams. That contribution is
disclosed; a distinct component review is recorded separately.

## 1. Complete original family and canonical implementation

Keep the original family
\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad\beta_N=4\log N,\quad J=\lceil64\log N\rceil-2.
\tag{1}
\]
The [inherited spatial-parity proof](inputs/spatial_parity_nonelimination.md)
establishes the exact change of variables
\[
\begin{aligned}
\lambda(x_0,\mathbf x)&\longmapsto i\gamma_0\lambda(x_0,-\mathbf x),\\
U_0(x_0,\mathbf x)&\longmapsto U_0(x_0,-\mathbf x),\\
U_i(x_0,\mathbf x)&\longmapsto U_i(x_0,-\mathbf x-\hat i)^{-1}.
\end{aligned}
\tag{2}
\]
It preserves the original oriented Berezin measure: the spin
determinant is \(\det(i\gamma_0)^3=1\), and every transposition of
two complete site blocks has sign \((-1)^{12\cdot12}=1\).
The entire Pfaffian source polynomial is transported, including all
coefficients at singular background matrices. No coefficient is
defined by dividing by that Pfaffian.

Here “spatial inversion” on the one-particle canonical space means
the permutation sending the spatial argument to its negative and
acting identically on both coherent spinor labels and all three
adjoint colors. Its square is the identity on all \(6N^3\) modes.
The original exterior-power action \(\Gamma\) includes every
occupation, including the empty and fully occupied states. The
canonical unitary used below is
\[
\Gamma(i\,\text{spatial inversion}).
\tag{3}
\]
It acts on the complete annihilation column and creation column by
\[
\begin{aligned}
c&\longmapsto-i\,(\text{spatial inversion})c,\\
(c^\dagger)^T&\longmapsto
i\,(\text{spatial inversion})(c^\dagger)^T.
\end{aligned}
\tag{4}
\]
The original canonical convention is
\(\lambda=(\epsilon\bar\psi^T,\psi)^T\), with
\(\gamma_0=\operatorname{diag}(I_2,-I_2)\), as fixed by the
[complete Clifford check](inputs/original_clifford_check.py).
Consequently (4) implements exactly \(i\gamma_0\) on the full
Majorana spinor. It does not replace the spinor by one of its outputs.

Combine (3) with gauge pullback by (2). In the following formulas,
“spatial parity” means this full unitary on the gauge and Fock
Hilbert space, not the pointwise spin matrix alone. Its action on a
wavefunction is to evaluate it at all reflected gauge links and
then apply (3).

For every reflected gauge configuration the complete adjoint
covariant shifts obey
\[
T_i(U^{\rm reflected})
=(\text{spatial inversion})T_i(U)^\dagger
 (\text{spatial inversion})^{-1}.
\tag{5}
\]
This is the forward shift followed by reflected parallel transport;
the inverse link in (2) gives precisely the backward shift. The
one-particle matrices in the
[full canonical density](inputs/full_density_propagated_commutators.md)
therefore obey
\[
\begin{aligned}
B_m(U^{\rm reflected})
&=(\text{spatial inversion})B_m(U)
 (\text{spatial inversion})^{-1},\\
A_{\rm can}(U^{\rm reflected})
&=-(\text{spatial inversion})A_{\rm can}(U)
 (\text{spatial inversion})^{-1},\\
B_m&=(m+4)I-\tfrac12\sum_{i=1}^3(T_i+T_i^\dagger),\\
A_{\rm can}&=\tfrac i2\sum_{i=1}^3
 (\epsilon\sigma_i)(T_i-T_i^\dagger).
\end{aligned}
\tag{6}
\]
The permutation is real orthogonal. In the complete canonical
factorization
\[
F_m^{\rm can}
=e^{-c^TA_{\rm can}c/2}\det B_m\,
\Gamma(B_m^{-1})
e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2},
\tag{7}
\]
the two factors \(-i\) in the annihilation pairing cancel the
minus sign of \(A_{\rm can}\) in (6). The two factors \(+i\)
in the creation pairing cancel the same sign in its adjoint. The
middle factor transforms by conjugacy on every exterior power,
and its determinant is unchanged. Thus the full equality is
\[
\boxed{
\Gamma(i\,\text{spatial inversion})
F_m^{\rm can}(U^{\rm reflected})
\Gamma(i\,\text{spatial inversion})^{-1}
=F_m^{\rm can}(U).}
\tag{8}
\]
All modes and all three Gaussian factors occur in (8).

## 2. Original transfer, physical Gauss space and both temporal seams

The spatial plaquette multiplication \(v\) is invariant. The
original temporal Wilson kernel is
\[
K(U,V)=\prod_{\ell\ {
m spatial}}
\exp\!\left[-\beta_N+\frac{\beta_N}{2}
               \operatorname{tr}_{\mathbf2}(U_\ell^{-1}V_\ell)\right].
\tag{9}
\]
After simultaneous reflection and inversion of its two link
arguments, each trace becomes
\(\operatorname{tr}_{\mathbf2}(U_\ell V_\ell^{-1})\).
For SU(2), invariance of trace under inversion and cyclicity gives
\[
\operatorname{tr}_{\mathbf2}(U_\ell V_\ell^{-1})
=\operatorname{tr}_{\mathbf2}(V_\ell U_\ell^{-1})
=\operatorname{tr}_{\mathbf2}(U_\ell^{-1}V_\ell).
\tag{10}
\]
The whole link permutation preserves product Haar measure. Equations
(8)–(10) and functional calculus for the positive full density give
\[
\boxed{[\text{spatial parity},T]=0,\qquad
T=(vF_m^{\rm can})^{1/2}K(vF_m^{\rm can})^{1/2}.}
\tag{11}
\]
This is a symmetry of the original integral operator. No inverse of
its pointwise kernel or replacement transfer is used.

A local gauge transformation is conjugated by spatial parity to the
same local gauge transformation at the reflected sites. The canonical
phase commutes with the adjoint color action. Therefore spatial
parity maps every vector invariant under all local gauge
transformations to another such vector. It is a unitary of the
entire original physical Gauss space. The temporal holonomy is
reflected site by site, with its complete product Haar integration
unchanged; it is not set to the identity.

Exterior multiplication is functorial on the whole Fock space, so
\[
\boxed{
(\text{spatial parity})^2
=\Gamma(-I)=(-1)^{\text{fermion number}},\qquad
(\text{spatial parity})^4=I.}
\tag{12}
\]
It commutes with fermion parity. Conjugation of an entire ordered
thermal word thus leaves its ordinary trace invariant and also leaves
its trace with \((-1)^{\text{fermion number}}\) inserted invariant.
By the [exact coherent source theorem](inputs/source_transfer_theorem.md),
these are respectively the antiperiodic and periodic Majorana
temporal seams. The two seams are each preserved. Time, all original
arc lengths, the order of the insertions and the holonomy twist stay
the same. The physical partition in the present task remains the
original positive antiperiodic \(Z_N\).

## 3. Full source equivariance and contacts

For any original source monomial, retain its exact order while
putting all \(\psi\)'s before all \(\bar\psi\)'s, including the
Grassmann permutation sign. In the original canonical normalization,
the complete source map is
\[
F_m^{\rm can}[
\psi_{i_1}\cdots\psi_{i_r}\bar\psi_{j_1}\cdots\bar\psi_{j_s}]
=c_{i_1}\cdots c_{i_r}F_m^{\rm can}
 c_{j_1}^\dagger\cdots c_{j_s}^\dagger.
\tag{13}
\]
The source theorem's hopping convention has an additional common
factor \((2\kappa)^{-(r+s)/2}\) and the corresponding canonical
field conversion; both are scalar and unchanged by (4). Equation
(13) is the canonical convention of the full density input.

Conjugating every factor in (13) proves equivariance for every
monomial, even or odd. In particular the right creation factors are
not moved through the density. Linear combination gives equivariance
of the entire source polynomial with all original gauge coefficients.
A coincident source is mapped as the whole polynomial in (13).
The source map is not an algebra homomorphism, so this argument keeps
the canonical contact terms instead of multiplying separately mapped
fields. It also applies to sources on different slices in their
original order.

The complete four-leaf clovers obey
\[
F_{0i}\longmapsto-F_{0i},\qquad F_{ij}\longmapsto F_{ij}
\tag{14}
\]
at the reflected spatial argument. The inherited full-spinor
calculation therefore transports \(\chi,\chi^E,\chi^B\),
\(T_0=\gamma_0\chi^E\),
\(S_0=\gamma_0(\chi^B-\chi^E)\) and the complete \(B_0\)
by \(i\gamma_0\). The complete point-split cubic term, both
endpoint derivatives, the Wilson Laplacian, product and Bianchi
terms are those in the
[full original defect](inputs/full_ward_defect_adjoint.md).
They transform together by the inherited polynomial identity, not
by an equation-of-motion deletion.

In particular, the exact electric middle remains
\[
T_{\chi^E_a}
=T\left[\frac1{\beta_N}\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
(F_m^{\rm can})^{-1/2}
\{D_i^j,F_m^{\rm can}[\lambda_b^j(x)]\}
(F_m^{\rm can})^{-1/2}\right]T.
\tag{15}
\]
Both terms in the anticommutator remain. Spatial inversion exchanges
the outgoing and incoming spatial derivatives and contributes their
vector minus sign. This sign combines with
\((\gamma_0\gamma_i)(-i\gamma_0)=i\gamma_i\), exactly the
left action of \(i\gamma_0\) on the original spin factor. The
Wilson kernels and all differentiated density/source factors are
carried by (8)–(13). Equivalently, one can apply (14) to every
temporal clover leaf before the exact middle-slice integration.
This keeps both electric boundary legs and their mixed terms.
Every surviving ordered transfer commutator is transported by the
same unitary; neither is dropped.

Consequently, for the three complete spatially summed marks,
\[
\boxed{
(\text{spatial parity})T_{\Phi_a}
(\text{spatial parity})^{-1}
=i(\gamma_0)_{ab}T_{\Phi_b},\qquad
\Phi=\chi,\chi^E,\chi^B.}
\tag{16}
\]
The free output \(a\) remains a full spinor index. The coherent
adjoint remains compatible because
\((i\gamma_0)^*(-C\gamma_0)=(-C\gamma_0)(i\gamma_0)\).
The mass insertion
\(\Sigma=\frac12\sum_x\lambda_x^TC\lambda_x\) is invariant.
Thus mass differentiation and all connected normalization/source
contacts commute with this transport. It does not remove the scalar
contact responsible for the inherited bare-mass slope cancellation.

## 4. Complete momentum orbits and the transition identity

Spatial parity conjugates each spatial translation to its inverse.
It sends momentum \(p\) to \(-p\); it does not in general
commute with a fixed nonzero translation. The complete basis below
therefore uses every orbit \(\{p,-p\}\), not a simultaneous
parity basis at a generic single momentum.

The original positive injective compact transfer has finite
dimensional nonzero eigenspaces. By (11) and (12), diagonalize its
unitary spatial parity on each complete momentum orbit and retain
every resulting state. At a self-inverse momentum, do the same on
that entire momentum space. The number of self-inverse momenta is
\(8\) for even \(N\) and \(1\) for odd \(N\); every remaining
momentum belongs to an orbit with two distinct elements.

For a state \(r\) in this complete basis, equation (12) says \((\text{parity eigenvalue of }r)\in\{1,-1,i,-i\}\),
with \((\text{parity eigenvalue of }r)^2\) equal to that state's fermion parity. Each
original mark in (16) is odd. A nonzero transition therefore joins
states of opposite fermion parity and has
\((\text{parity eigenvalue of }r)/(\text{parity eigenvalue of }s)\in\{i,-i\}\). Taking a full-spinor matrix
element of (16) gives
\[
\boxed{
\gamma_0\langle r|T_\Phi|s\rangle
=-i\frac{(\text{parity eigenvalue of }r)}{(\text{parity eigenvalue of }s)}\langle r|T_\Phi|s\rangle,
\qquad\Phi=\chi,\chi^E,\chi^B.}
\tag{17}
\]
All four spinor outputs occur on both sides. Every symmetry
eigenvalue and every transition remains. In particular, in this
complete basis only, the original same-transition covariance obeys
\[
\begin{aligned}
&\|\langle r|T_\chi|s\rangle\|^2
 \operatorname{Re}\!\left[
 \langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_{\chi^E}|s\rangle\right]\\
&\quad-
 \left[\langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_\chi|s\rangle\right]
 \operatorname{Re}\!\left[
 \langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle\right]=0.
\end{aligned}
\tag{18}
\]
Equation (18) is not an identity for an arbitrary transition in
the original fixed-momentum basis. Its exact redistribution is
given next.

## 5. All matrix elements of the orbit change of basis

For a generic momentum orbit, choose the complete transfer and
fermion-parity eigenbasis at \(p\) and use its full spatial-parity
image as the basis at \(-p\). For each state choose either square
root \((\text{parity eigenvalue of }r)\) of its fermion parity and include both states
\[
|r,(\text{parity eigenvalue of }r)\rangle
=\frac{|r,p\rangle+(\text{parity eigenvalue of }r)^{-1}
 (\text{spatial parity})|r,p\rangle}{\sqrt2},\qquad
|r,-(\text{parity eigenvalue of }r)\rangle
=\frac{|r,p\rangle-(\text{parity eigenvalue of }r)^{-1}
 (\text{spatial parity})|r,p\rangle}{\sqrt2}.
\tag{19}
\]
This is a unitary change of the full pair of state spaces. A
spatially summed source has no matrix element between the distinct
momenta \(p\) and \(-p\). Its reflected same-momentum matrix
element is
\[
\langle(\text{spatial parity})r|
 T_\Phi|(\text{spatial parity})s\rangle
=-i\gamma_0\langle r,p|T_\Phi|s,p\rangle.
\tag{20}
\]
For **each of the four** choices of the two phases in (19), the
complete transformed spinor is consequently
\[
\boxed{
\langle r,(\text{parity eigenvalue of }r)|T_\Phi|s,(\text{parity eigenvalue of }s)\rangle
=\frac12\left[
\langle r,p|T_\Phi|s,p\rangle
-i\frac{(\text{parity eigenvalue of }r)}{(\text{parity eigenvalue of }s)}\gamma_0
 \langle r,p|T_\Phi|s,p\rangle\right].}
\tag{21}
\]
Equation (21) is the displayed full state-space basis change. No
phase choice or source output is removed. Among the four phase
pairs, the value of \(-i(\text{parity eigenvalue of }r)/(\text{parity eigenvalue of }s)\) is \(+1\) twice and
\(-1\) twice.

Summing all four matrix elements gives the complete original
two-momentum contraction, separately for each readout:
\[
\begin{aligned}
\sum_{\text{all four phase pairs}}
 \|\langle r,(\text{parity eigenvalue of }r)|T_\chi|s,(\text{parity eigenvalue of }s)\rangle\|^2
&=2\|\langle r,p|T_\chi|s,p\rangle\|^2,\\
\sum_{\text{all four phase pairs}}
 \langle r,(\text{parity eigenvalue of }r)|T_\chi|s,(\text{parity eigenvalue of }s)\rangle^\dagger\gamma_0
 \langle r,(\text{parity eigenvalue of }r)|T_\chi|s,(\text{parity eigenvalue of }s)\rangle
&=2\langle r,p|T_\chi|s,p\rangle^\dagger\gamma_0
 \langle r,p|T_\chi|s,p\rangle,\\
\sum_{\text{all four phase pairs}}\operatorname{Re}\!\left[
 \langle r,(\text{parity eigenvalue of }r)|T_\chi|s,(\text{parity eigenvalue of }s)\rangle^\dagger
 \langle r,(\text{parity eigenvalue of }r)|T_{\chi^E}|s,(\text{parity eigenvalue of }s)\rangle\right]
&=2\operatorname{Re}\!\left[
 \langle r,p|T_\chi|s,p\rangle^\dagger
 \langle r,p|T_{\chi^E}|s,p\rangle\right],\\
\sum_{\text{all four phase pairs}}\operatorname{Re}\!\left[
 \langle r,(\text{parity eigenvalue of }r)|T_\chi|s,(\text{parity eigenvalue of }s)\rangle^\dagger\gamma_0
 \langle r,(\text{parity eigenvalue of }r)|T_{\chi^E}|s,(\text{parity eigenvalue of }s)\rangle\right]
&=2\operatorname{Re}\!\left[
 \langle r,p|T_\chi|s,p\rangle^\dagger\gamma_0
 \langle r,p|T_{\chi^E}|s,p\rangle\right].
\end{aligned}
\tag{22}
\]
The transfer eigenvalues are identical within the orbit, so every
original thermal weight multiplies (22) unchanged. Equal-eigenvalue
contributions to \(c_2\) are included, even though their centered
derivatives vanish. Applying (22) independently to both histories
preserves each full two-history numerator and determinant.

More explicitly, the two complete phase classes have total current
weights
\[
\|\langle r,p|T_\chi|s,p\rangle\|^2
\ \mathord{\pm}\ 
\langle r,p|T_\chi|s,p\rangle^\dagger\gamma_0
\langle r,p|T_\chi|s,p\rangle,
\tag{23}
\]
and total ordinary mixed contractions
\[
\operatorname{Re}\!\left[
\langle r,p|T_\chi|s,p\rangle^\dagger
\langle r,p|T_{\chi^E}|s,p\rangle\right]
\ \mathord{\pm}\ 
\operatorname{Re}\!\left[
\langle r,p|T_\chi|s,p\rangle^\dagger\gamma_0
\langle r,p|T_{\chi^E}|s,p\rangle\right].
\tag{24}
\]
Dividing these two nonnegative current weights by their sum, when
that sum is nonzero, gives the conditional probabilities of the
two retained phase classes. The conditional covariance of their
gamma-zero signs and their complete electric-to-current ratios is
exactly
\[
\boxed{
\frac{\operatorname{Re}[\langle r,p|T_\chi|s,p\rangle^\dagger
 \gamma_0\langle r,p|T_{\chi^E}|s,p\rangle]}
 {\|\langle r,p|T_\chi|s,p\rangle\|^2}
-\frac{\langle r,p|T_\chi|s,p\rangle^\dagger\gamma_0
 \langle r,p|T_\chi|s,p\rangle}
 {\|\langle r,p|T_\chi|s,p\rangle\|^2}
 \frac{\operatorname{Re}[\langle r,p|T_\chi|s,p\rangle^\dagger
 \langle r,p|T_{\chi^E}|s,p\rangle]}
 {\|\langle r,p|T_\chi|s,p\rangle\|^2}.}
\tag{25}
\]
The covariance here means the conditional mean of the product minus
the product of the conditional means, with the two probabilities
just specified. Thus (25) is exactly the original fixed-momentum
same-transition covariance. It has moved into the covariance
between the two retained phase classes. If a weight in (23) vanishes,
its complete current spinor in (21) vanishes and its mixed
contraction in (24) is zero; that zero-weight class contributes
zero without assigning a ratio. If the total current weight
vanishes, all contractions in (22)–(25) vanish after multiplication
by that weight. No division by a source zero is required by the
no-division identities (21)–(24).

## 6. Signed longitudinal consequence and precise limit

The complete two-history antisymmetrization and the nonsingular
actual-\(c_2\) covariance are derived in the companion longitudinal
component. Equation (17) permits its gamma-zero ratio to be replaced
by its exact value \(-i(\text{parity eigenvalue of }r)/(\text{parity eigenvalue of }s)\), while all symmetry phases
and both histories remain. Same-sign transition pairs have the
thermal divided difference \(\sinh[t(E_{r_1s_1}-E_{r_2s_2})/2]\)
with their sign; opposite-sign transition pairs have the sum kernel
\(\sinh[t(E_{r_1s_1}+E_{r_2s_2})/2]\) with their sign. Both
multiply the complete signed electric/current wedge. Neither the
phase theorem nor positivity of the transfer signs that wedge.

Any factor \((\lambda_r-\lambda_s)^2\) is unchanged within the
full orbit. Therefore the original polynomial history mismatch
\[
(\lambda_{r_2}-\lambda_{s_2})^2
-(\lambda_{r_1}-\lambda_{s_1})^2
\tag{26}
\]
and its actual gamma-zero contraction remain in the transformed
two-history sum. The unweighted relation \(P=0\) does not cancel
this factor. Equations (18) and (25) neither cancel the physical
mixed electric–magnetic center nor provide its sign.

The normalization throughout is the original \(N^3Z_Nc_2(t)\),
with the same mass and \(\beta_N\), the complete Pfaffian source
polynomials, both thermal arcs, both independent histories and
all momenta. Direct Ward and the canonical ledger are unchanged.

## Verification scope

`verify_complete_physical_parity_resolution.py` checks the complete
canonical conjugacy in exact arithmetic, all ordered source
monomials of its full Fock fixture, both temporal trace seams and
the exact full-spinor orbit redistribution. It also checks every
momentum of admitted even and odd lattice sizes. These joined
algebraic checks accompany the general proof above and constitute
one primary symmetry method group. The fixture assigns no
physical source coefficient, partition, current norm or endpoint
value and supplies no numerical bound on a physical integral.
The six complete inherited inputs are pinned byte for byte in
`source_registry.json`. The distinct reviewer and the internal AI
nature of the review are recorded separately.
