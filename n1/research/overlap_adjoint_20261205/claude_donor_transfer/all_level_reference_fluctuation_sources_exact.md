# Complete reference fluctuation inverse and undivided source transport

Issue #305; route `adjoint_overlap`; task `overlap-adjoint-20261205`.
Human operator: Li Botao / `lbotao399-stack`.
Author: ChatGPT / OpenAI. Draft for independent review; no score or gate
change is asserted. Base main: `154e3f550b563977d207c7684456a7356dab35a7`.
The fourteen analytic inputs are unchanged from the prior main
`64c71169bc8e64d511c79e6a0814c296cbf57b78`.

## 1. Scope and pinned inputs

At every finite reference level \(b=1,3,9,\ldots\), use the original
\(D_b=(1+\mathrm{chir}\,\varepsilon_b)/2\), with the unchanged original
sign branch. At \(b=1\) this is the physical massless overlap operator.
At higher levels this is the donor reference operator constructed from
the current gauge field. It is not the recursively Schur-blocked
physical operator, and it is not the complete interacting output
density. The distinction is required by donor_coarse_gap_domain.md.

Use the unchanged full center-anchored normalized block \(Q=Q''\),
its complete 81-site cells, its original shortest-path average, and
the actual coarse triple-link map. Both spin and adjoint color spaces
remain complete. Thermal signs and wrapped paths remain in the
original operators. The fine and coarse index sets \(I,I'\) each
include all four spinor and all three color indices at every site.

The real domain is the original gauge field space with
\(\max_p\|1-V_p\|\le2^{-7001}\). The ambient domain \(N_\rho\) is its
open independent-forward-and-backward matrix tube of radius
\(\rho=2^{-8500}\), exactly as in all_level_complex_link_tube_exact.md.
Every adjoint matrix varies independently in \(M_3(\mathbb C)\).

The first fourteen files below are under
`n1/research/overlap_adjoint_20261205/claude_donor_transfer/` at the
stated base main. Hashes are Git blob hashes, not document checksums.

| Input | Exact Git blob | Used statement |
|---|---|---|
| all_level_complex_link_tube_exact.md | 39b8b77a3fb4b2320bfddb5720c1f2ca22af16e1 | Original holomorphic branches, real interface inverse, complete perturbation budget |
| all_level_restricted_polymer_exact.md | d864c50b17513bffbb069c867f52168bb0f0a515 | Complete covariant sign and normalized-block pieces |
| all_level_evaluated_constants_exact.md | 816210cdf16e5e9bb1e5354a81910ccc835db410 | Evaluated all-level real guard |
| shop_inputs.md | 702c4a357e063353c57ee7f4bc1b8eb57e514b17 | Original Definition E and Lemmas A, B, C |
| fine_coarse_overlap.md | 1b539a40a85d8d5bb454d374f0840f19e37bf96d | Original complete interface \(X_K\) |
| centre_anchored_block.md | 598dca75ef51013c556072d94912ce19cb919814 | Original center paths and complete cells |
| blocked_art_centre_block.md | a3712087c7557a6b353ded95e2d135195222bd24 | Original plain-transpose Gram branch |
| one_step_identity.md | c2e17af8bd3b2284177695b129b1459fd23ef189 | Positive Gaussian, normalized blocking kernel, complete density identity |
| majorana_all_levels.md | 65f19865286d064b5d2ef8ba1728ebda56f2ac5b | Majorana skewness on physical profiles and its complex-domain limitation |
| majorana_fock_and_projector.md | 13c579979e12afd9eb6472f57a436f09211756f9 | Complete exterior space, charge matrix, source/Berezin ordering |
| fine_block_gap.md | 73d06672baafdad338bfe05f4a2302e2d52f570b | Earlier first-step physical gap; not claimed as new |
| fine_block_gap_sharp.md | 72945afd65242c277ef37cbbc7fb2d919e50a7dc | Earlier sharper first-step gap; not claimed as new |
| coarse_level_gap.md | 809cf47e3624f9965981b93e904d4060a2ea5bb5 | Earlier recursively Schur-blocked problem |
| donor_coarse_gap_domain.md | 77f2ec0ccde1871a2cc85dcf1c0c8c87aa382a90 | Reference domain versus actual generated output |
| ../b085_local_mass_insertion.md | cf87a5ca8f4c0271ce23ba1b0eaa12414444ee57 | Already merged normalized physical Schur density and complete undivided insertion identity |

The earlier first-step real gaps and the algebraic Gaussian identity
are not new results of this note. The new supplier is the evaluated
all-reference-level ambient holomorphic, connected-support inverse
of the entire fluctuation operator, followed by the complete external
source and full coarse-polynomial bounds below.

The concurrently merged b085_local_mass_insertion.md already retains
the exact factor \(3^{-6|\Lambda'|}=3^{-|I'|/2}\), the fixed-field
Schur density, its full mass derivative, and the undivided complete
source identity through the physical kernel. Those identities and
their normalization are used unchanged here. The current result
does not close that note's actual interacting-trajectory locality,
coarse-body lower bound, or physical mass-response obligations.

The original Definition E norm \(\|\cdot\|_{a,\rho}\) uses holomorphic
pieces depending only on links with both endpoints in their finite
support. Each support is connected in infinity-distance adjacency,
contains both matrix endpoints, and carries complete matrix-entry
majorants whose row and column sums, weighted by \(e^{a|S|}\), are
bounded by the displayed constant. Rectangular endpoints are the
original coarse cell centers. All its row counts include all 12
spin/color coordinates.

## 2. Complete accretivity from the original interface

Write the complete fluctuation operator as
\[
L_b=D_b+Q^TQ.
\tag{1}
\]
At real profiles \(Q^T=Q^*\), \(QQ^*=1\), and \(Q\) intertwines
the fine and coarse chirality and charge matrices. With the original
interface
\[
\varepsilon_W=Q^*\varepsilon_cQ+
 \mathrm{chir}(1-Q^*Q),\qquad
X_K=\frac{1+\varepsilon_W\varepsilon_b}{2},
\]
the exact identities are
\[
X_K=\varepsilon_W\mathrm{chir}D_b+
 \frac{1-\varepsilon_W\mathrm{chir}}2,
\qquad
\frac{1-\varepsilon_W\mathrm{chir}}2
 =Q^*\frac{1-\varepsilon_c\mathrm{chir}}2Q.
\tag{2}
\]
Both \(\varepsilon_W\mathrm{chir}\) and
\(\varepsilon_c\mathrm{chir}\) are unitary there. The evaluated
interface inverse \(\|X_K^{-1}\|\le2^{3585}\) therefore gives, for
every complete fine vector \(v\),
\[
2^{-3585}\|v\|\le\|X_Kv\|
 \le\|D_bv\|+\|Qv\|.
\tag{3}
\]
Since \(D_b=(1+\mathrm{chir}\varepsilon_b)/2\) is the midpoint
of the identity and a unitary operator,
\[
\operatorname{Re}D_b=D_b^*D_b,\qquad \|D_b\|\le1.
\]
Squaring (3), using \((s+t)^2\le2(s^2+t^2)\), proves
\[
\operatorname{Re}L_b
 =D_b^*D_b+Q^*Q\ge2^{-7171}1,
\qquad \|L_b\|\le2.
\tag{4}
\]
No invertibility of the original \(D_b\) was used.

For \(x\in N_\rho\), choose its real center \(V\). The pinned tube
budgets give
\[
\|D_b(x)-D_b(V)\|\le2^{1300}\rho,\quad
\|Q(x)-Q(V)\|\le210\rho,\quad
\|Q(x)\|\le2,\quad\|Q(V)\|=1.
\]
Plain transpose preserves the operator norm. Thus
\[
\begin{aligned}
\|Q(x)^TQ(x)-Q(V)^TQ(V)\|
 &\le(2+1)210\rho=630\rho,\\
\|L_b(x)-L_b(V)\|
 &\le(2^{1300}+630)\rho\le2^{1301}\rho=2^{-7199}.
\end{aligned}
\tag{5}
\]
Consequently, everywhere on the full independent matrix tube,
\[
\boxed{\quad
\operatorname{Re}L_b(x)\ge2^{-7172}1,\qquad
\|L_b(x)\|\le3,\qquad
\|L_b(x)^{-1}\|\le2^{7172}.
\quad}
\tag{6}
\]
On the infinite lattice, the accretivity bounds for \(L_b\) and
\(L_b^*\) imply closed range and zero orthogonal complement of the
range, so the inverse is onto as well as bounded below. This proves
(6) there without a finite-dimensional argument. Local norm-convergent
resolvent series give one global holomorphic inverse on \(N_\rho\).
No adjoint is analytically continued.

## 3. Original connected-support inverse with evaluated constants

At the original rate \(a=2^{-1127}\), the pinned polymer proof gives
\[
\|\varepsilon_b\|_{a,\rho}\le2^{2300},\qquad
\|Q\|_{a,\rho},\ \|Q^T\|_{a,\rho}\le2^{12}.
\]
The fixed chirality matrix has complete spinor row and column sums
at most two. It changes neither endpoints nor supports. Hence
\[
\|D_b\|_{a,\rho}\le\frac{e^a+2\cdot2^{2300}}2
 \le2^{2301},\qquad
\|L_b\|_{a,\rho}\le2^{2301}+2^{24}\le2^{2302}.
\tag{7}
\]
Take \(t=2^{-7176}\) and the complete operator \(f=1-tL_b\).
By (6), using the weaker convenient upper bound \(\|L_b\|\le4\),
\[
\begin{aligned}
\|f(x)\|^2
 &\le1-2t\,2^{-7172}+16t^2
  =1-2^{-14348},\\
\|f(x)\|&\le1-2^{-14349}.
\end{aligned}
\tag{8}
\]
The last inequality follows by squaring its nonnegative right side.
Since \(a\le1/4\), the exponential series gives
\(e^a\le1+2a\le3/2\). Therefore
\[
\|f\|_{a,\rho}\le e^a+t2^{2302}
 \le\frac32+2^{-4874}<2.
\tag{9}
\]
Apply the original Lemma B of shop_inputs.md, with its own cutoff
letter \(L\) distinct from the matrix \(L_b\), using
\[
\kappa=2,\qquad w=2^{14380},\qquad L=2^{15520},\qquad
d=2^{-120000}.
\tag{10}
\]
The lemma's radius and complete site-count bounds are
\[
R=w(L-1)<2^{29900},\qquad
|B|=(2R+1)^4\le2^{119608},\qquad
d|B|\le2^{-392},\qquad d\le a/2.
\tag{11}
\]
The deliberately loose site bound leaves the following integer
exponent comparisons transparent. Since \(e^{-s}\le2^{-s}\) for
\(s\ge0\),
\[
\begin{aligned}
\kappa e^{-a(L+1)}
 &\le2^{1-2^{14393}}\le2^{-14350},\\
u&\le1-2^{-14350},\\
u^w&\le e^{-2^{30}}\le2^{-2^{30}},\\
12|B|e^{d|B|}&\le2^{119613},\\
12|B|e^{d|B|}u^w
 &\le2^{119613-2^{30}}\le\frac18.
\end{aligned}
\tag{12}
\]
For the complete long-support remainder,
\[
w\kappa^w e^{-(a-d)(L+1)}
 \le2^{14380+2^{14380}-2^{14392}}\le\frac18.
\tag{13}
\]
The lemma's original constants therefore satisfy
\[
q\le\frac14,\qquad Q\le2^{119614},\qquad
\Sigma=e^d+\frac{q+(w-1)Q}{1-q}
 \le2+\frac43\left(\frac14+2^{133994}\right)\le2^{134000}.
\tag{14}
\]
The entire geometric series, with no removed powers, now proves
\[
\boxed{\quad
\|L_b^{-1}\|_{d,\rho}
 =\left\|t\sum_{n\ge0}(1-tL_b)^n\right\|_{d,\rho}
 \le2^{126824}.
\quad}
\tag{15}
\]
The support cutoff in Lemma B is an intermediate decomposition; (13)
keeps its full complement. Its regrouping takes complete site rows,
including all 12 coordinates. Each resulting support is connected,
has both endpoints, and contains every link on which its piece
depends. Products join at their common endpoint. Gauge covariance
commutes with whole-site row regrouping. Periodic ball identifications
can only lower the site count. This is exactly Definition E on both
finite tori and the infinite lattice.

The original unitary charge matrix \(C\) is site local and has spinor
row and column sums at most two. The source covariance, source mean,
and coarse quadratic kernel therefore have the explicit budgets
\[
\begin{aligned}
\|L_b^{-1}C^{-1}\|_{d,\rho}&\le2^{126825},\\
\|\sqrt3 L_b^{-1}Q^T\|_{d,\rho}&\le2^{126838},\\
\|3C'(1-QL_b^{-1}Q^T)\|_{d,\rho}&\le2^{126852}.
\end{aligned}
\tag{16}
\]
Here \(C'\) is the same original charge matrix on the full coarse
space. On the ambient tube, antisymmetrizing either quadratic kernel
does not increase its budget: transpose interchanges the complete row
and column bounds and preserves support. This operation is precisely
what Grassmann multiplication already does to a quadratic form.

## 4. Exact undivided source identity on physical profiles

The Grassmann integrals and full vacuum factors in this and the
following two sections are on each allowed finite thermal torus.
The operator and polymer bounds (6)--(16) also hold on the infinite
lattice; no infinite-volume Berezin determinant is asserted.

The original positive Gaussian convention is
\(\int d\lambda\,\lambda_1\cdots\lambda_{|I|}=1\) and
\(\operatorname{Pf}C=1\). Fine variables are \(\lambda\); coarse
variables are \(\chi\). The symbol \(\mathrm{chir}\), rather than
\(\chi\), has denoted the chirality matrix above. Let \(F\) consist
of any finite ordered collection of full fine-space source rows.
Its source tags \(\eta\) anticommute with each other and with both
sets of fermion variables. Rows may coincide or overlap.

On physical profiles, \(CD_b\) and \(CL_b\) are skew and
\(C'Q=QC\). The unchanged normalized blocking kernel is
\[
K_j(\chi,\lambda)=3^{-|I'|/2}
 \exp\!\left(\frac32
 (\chi-3^{-1/2}Q\lambda)^TC'
 (\chi-3^{-1/2}Q\lambda)\right).
\tag{17}
\]
With \(D'_b=1-QL_b^{-1}Q^T\) denoting only the one-step reference
Schur expression, the complete identity is
\[
\boxed{\begin{aligned}
&\int d\lambda\ K_j(\chi,\lambda)
 e^{\lambda^TCD_b\lambda/2+\eta^TF\lambda}\\
&\quad=3^{-|I'|/2}\operatorname{Pf}(CL_b)
 \exp\!\left[
 \frac32\chi^TC'D'_b\chi
 +\sqrt3\,\eta^TF L_b^{-1}Q^T\chi
 +\frac12\eta^TF L_b^{-1}C^{-1}F^T\eta
 \right].
\end{aligned}}
\tag{18}
\]
Expanding (17), its fine quadratic form is \(CL_b\), and its
combined external linear row is
\(\eta^TF-\sqrt3\chi^TC'Q\). The complete Gaussian integral for
this row is \(\operatorname{Pf}(CL_b)\) times the exponential of
one half its contraction with \(L_b^{-1}C^{-1}\). Its two cross
terms have the same sign after restoring the displayed source order;
they give the positive mean term in (18). Its pure coarse term
subtracts \(3\chi^TC'QL_b^{-1}Q^T\chi/2\) from the kernel's coarse
quadratic form. Its pure source term is positive as displayed.
For the exact two-generator sign control,
\[
\int d\lambda\,
 e^{a\lambda_1\lambda_2+\eta_1\lambda_1+\eta_2\lambda_2}
 =a-\eta_1\eta_2
 =\operatorname{Pf}\!\begin{pmatrix}0&a\\-a&0\end{pmatrix}
 e^{\eta^T\left(\begin{smallmatrix}0&a\\-a&0\end{smallmatrix}\right)^{-1}\eta/2}.
\tag{19}
\]
There is no division by \(\operatorname{Pf}(CD_b)\) in (18).
Every coefficient in \(\eta\) and every coarse monomial is retained.
In particular, the fully saturated source coefficient remains the
integral of the complete kernel against the complete fine top form,
whether the original vacuum Pfaffian vanishes or not.

The exact identity (18) is a physical-profile identity. The same
algebra applies to profiles of original \(SL(2,\mathbb C)\) links
with their prescribed inverse backward transports, inside the
same tube, wherever the same Majorana identities hold. Independent
orthogonal forward and backward matrices alone do not impose that
path-reversal relation. Equation (18) is not asserted for arbitrary independent
ambient matrices. As majorana_all_levels.md, section 7, specifies,
general independent matrices need not preserve Majorana skewness.
Accretivity of \(L_b\) does not by itself make the antisymmetric
part of \(CL_b\) invertible.

The explicitly displayed source factor
\[
W(\eta,\chi)=\exp\!\left[
 \sqrt3\,\eta^TF L_b^{-1}Q^T\chi
 +\frac12\eta^TF L_b^{-1}C^{-1}F^T\eta\right]
\tag{20}
\]
is a holomorphic extension of its physical values to the full
ambient tube. Its quadratic part automatically uses the
antisymmetric part of \(L_b^{-1}C^{-1}\). No off-slice Berezin
identity or nonzero off-slice Pfaffian is needed for this extension.

## 5. Every source coefficient on the complete coarse exterior space

Use the original complete exterior Hilbert space
\(\mathcal F'=\ell^2(2^{I'})\), with its ordered monomials
orthonormal. For a full coarse polynomial \(p(\chi)\), write
\(M_p\) for exterior multiplication by \(p\) on this entire space.
In particular, multiplication by a complete linear form has norm
equal to the Euclidean norm of its full row. This defines the norm
below without assigning independent weights to every coarse
coordinate. No coarse coefficient or source degree is discarded.

For any selected even set of source rows, the elementary full-row
Pfaffian estimate is
\[
\left|\operatorname{Pf}(F_J G F_J^T)\right|
 \le\|G\|^{|J|/2}\sqrt{\det(F_JF_J^*)}
 \le\|G\|^{|J|/2}\prod_{j\in J}\|F_j\|_2,
\tag{21}
\]
where \(G\) is any skew matrix on the complete fine space. Indeed,
the norm of the top exterior power of \(F_J\) is
\(\sqrt{\det(F_JF_J^*)}\), while that of the corresponding exterior
power of \(G\) is at most \(\|G\|^{|J|}\). Applying this to
\(\det(F_JGF_J^T)\) and taking a square root proves the first
inequality. The second follows from the full-row Gram determinant
bound. It includes linearly dependent rows, in which case the Gram
determinant vanishes. No assumption on source rank is imposed.

Write \(\operatorname{skew}(A)=(A-A^T)/2\) for the quadratic-form
coefficient already present in Grassmann multiplication. On the
full tube, (6) and \(\|Q\|\le2\) imply
\[
\|\operatorname{skew}(L_b^{-1}C^{-1})\|\le2^{7172},\qquad
\|\sqrt3 L_b^{-1}Q^T\|<2^{7174}.
\tag{22}
\]
Expand (20) as its covariance exponential times its mean
exponential; these are even and commute. For each coefficient
\([\eta_J]W\), sum over all even subsets of its rows assigned to
the covariance factor. Bound that Pfaffian by (21), and bound
exterior multiplication by each remaining full mean row using
(22). Thus
\[
\left\|M_{[\eta_J]W}\right\|
 \le\left(2^{3586}+2^{7174}\right)^{|J|}
       \prod_{j\in J}\|F_j\|_2
 \le2^{7175|J|}\prod_{j\in J}\|F_j\|_2.
\tag{23}
\]
For arbitrary nonnegative source weights \(\rho_j\), every source
sector is therefore bounded simultaneously by
\[
\boxed{\quad
\sum_{J\subset\{1,\ldots,\#F\}}
 \left(\prod_{j\in J}\rho_j\right)
 \left\|M_{[\eta_J]W}\right\|
 \le\prod_{j=1}^{\#F}
       \left(1+2^{7175}\rho_j\|F_j\|_2\right).
\quad}
\tag{24}
\]
All rows remain in the right side. Coincident sources, zero modes,
and full top-degree saturation are included in (23)--(24).
For gauge-dependent holomorphic rows replace each row norm by its
supremum on the tube. Covariant local rows can also be composed
with the complete kernel pieces in (16), using the unchanged
Definition E product rule. This statement does not assign an
unproved activity norm to a general physical source family.

## 6. Norm of the entire undivided coarse polynomial

The bound (24) also gives an explicit bound for the full right side
of (18), not only its source factor. On physical profiles, for a
complete coarse vector \(u\), put \(v=L_b^{-1}Q^*u\). Then
\[
D_bv=Q^*(u-Qv)=Q^*D'_bu,
\]
and using \(QQ^*=1\) and \(\operatorname{Re}D_b=D_b^*D_b\),
\[
\begin{aligned}
\|D'_bu\|^2
 &=\operatorname{Re}\langle v,D_bv\rangle
  =\operatorname{Re}\langle Qv,D'_bu\rangle\\
 &=\operatorname{Re}\langle u,D'_bu\rangle-\|D'_bu\|^2.
\end{aligned}
\]
Therefore
\[
\operatorname{Re}D'_b=2D_b'^*D'_b,\qquad
\|D'_b\|\le\frac12,\qquad
\|3C'D'_b\|\le\frac32.
\tag{25}
\]
This derivation permits zero modes of \(D_b\) and of \(D'_b\).

For completeness, a complex skew matrix on an even-dimensional
Hilbert space admits a unitary-congruence form consisting of full
two-coordinate blocks with entries \(0,s;-s,0\), \(s\ge0\),
including zero blocks. The induced unitary transformation acts on
the entire exterior space. In one pair, the multiplier of
\(1+s\chi_1\chi_2\) has norm
\[
\frac{\sqrt{4+s^2}+s}{2}.
\]
To verify it, its only nontrivial matrix is
\(\left(\begin{smallmatrix}1&0\\s&1\end{smallmatrix}\right)\)
on the empty and full pair states; its largest squared singular
value is \((2+s^2+s\sqrt{4+s^2})/2\). The one-particle pair
states are retained and have multiplier norm one. Even pair
multipliers commute, and their complete exterior tensor product
norm is the product. By (25), every \(s\le3/2\), giving
\[
\left\|M_{\exp(3\chi^TC'D'_b\chi/2)}\right\|
 \le\left(\frac{\sqrt{4+9/4}+3/2}{2}\right)^{|I'|/2}
 =2^{|I'|/2}.
\tag{26}
\]
Let \(\rho_{b+1}^{\mathrm{ref}}(\eta,\chi)\) denote exactly the
complete integral on the left of (18), without gauge integration.
Submultiplicativity of exterior multiplication, (24), and (26)
give the full-polynomial estimate
\[
\boxed{\begin{aligned}
&\sum_J\left(\prod_{j\in J}\rho_j\right)
 \left\|M_{[\eta_J]\rho_{b+1}^{\mathrm{ref}}}\right\|\\
&\quad\le
 3^{-|I'|/2}|\operatorname{Pf}(CL_b)|\,2^{|I'|/2}
 \prod_j\left(1+2^{7175}\rho_j\|F_j\|_2\right)\\
&\quad\le
 2^{|I|/2}\left(\frac23\right)^{|I'|/2}
 \prod_j\left(1+2^{7175}\rho_j\|F_j\|_2\right).
\end{aligned}}
\tag{27}
\]
The last line uses \(\|L_b\|\le2\) on real fields and
\(|\operatorname{Pf}(CL_b)|^2=|\det(CL_b)|\le2^{|I|}\).
The extensive factor is explicit. Neither it nor the coarse
Gaussian is replaced by a vacuum coefficient.

One may extend this entire finite-volume polynomial holomorphically
to \(N_\rho\) by taking the right side of (18) with its prefactor
defined as \(\operatorname{Pf}(\operatorname{skew}(CL_b))\).
This agrees with the physical polynomial on the real slice. It is
only a specified extension; it is not an assertion of the ambient
Berezin formula. Its prefactor may vanish. Directly,
\[
|\operatorname{Pf}(\operatorname{skew}(CL_b))|\le3^{|I|/2},
\quad\|3C'(1-QL_b^{-1}Q^T)\|<2^{7176}.
\]
The same pair argument, with
\((\sqrt{4+s^2}+s)/2\le1+s\), gives its complete ambient bound
\[
3^{(|I|-|I'|)/2}\,2^{7177|I'|/2}
 \prod_j(1+2^{7175}\rho_j\|F_j\|_2).
\tag{28}
\]
This supplies a finite-volume full-polynomial holomorphic extension
and a quantitative bound, without claiming a volume-independent
normalization.

## 7. Exact reach and remaining step

Equations (6), (15), and (16) supply the complete reference
fluctuation inverse and its kernels on the evaluated tube at every
reference level. Equations (18), (24), and (27) retain all physical
source coefficients and the entire coarse polynomial through that
one reference Gaussian integration. Equation (28) records the
specified ambient extension separately from the physical identity.

The reference density in (27) is not identified with the complete
interacting density after an earlier step. Integrating it against
the actual gauge conditional measure remains an undivided operation.
These estimates do not yet bound the resulting covariant physical
activities in the original donor class, supply the physical H3
family, bound a gauge-integrated normalization, or prove admission
of the complete generated output at the next scale. Source radii
are not claimed uniform after arbitrarily many successive steps.
Those are the next continuation obligations for C14/C15/C18.

The original vacuum Pfaffian can vanish while the fully saturated
source coefficient is nonzero. Every formula here remains
undivided with respect to that vacuum. The nonzero fluctuation
Pfaffian on the physical slice follows from (4); it supplies the
legitimate Gaussian integration in (18), not a replacement for the
original or the gauge-integrated physical normalization.
