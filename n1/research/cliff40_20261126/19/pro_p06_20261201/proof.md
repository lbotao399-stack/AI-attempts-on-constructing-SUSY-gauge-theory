# An actual two-time analytic source bound

## 1. Exact inputs and domain

This is a bounded continuation of #153 / PR #244, not a completion of C14.
All main inputs below are read at
e071c72aa4c73ff5faa50a160e38365ca1f70cc9.

| Input | Imported statement |
|---|---|
| n1/research/stage25_20261124/source_transfer_theorem.md, (4), (8)–(10), (20)–(24) | Exact coincident map, original physical thermal trace, and Schatten bounds |
| n1/research/team_20261124/c14/canonical_source_metric_20261125/proof.md, (2), (6)–(8), (14) | Original field normalization, complete row bounds, and local scalar norm loss |
| n1/research/intrinsic_covariance_20261125/local_mass_sources.md, (4)–(8), (18)–(19) | Full scalar mass coefficients and mixed contacts |
| n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/spatial_kernel_sources.md, (6), (6a), (12)–(18) | Prior same-slice scalar-kernel determinant and physical spatial smearing |
| n1/research/stage30_20261124/wilson/ward/current_and_ward.md, (1)–(4) | Original action, charge convention, and clover normalization |
| PR #244, d5487df77d2434604d7d8a68dbdada8283f0f48d, n1/research/cliff40_20261126/19/proof.md | Prior slice-source Banach algebra and normalized quotient |

PR #244 is an open input, not merged evidence. The new trace estimate below
is proved directly from the main source map; the algebraic reciprocal argument
is also written out. Source hashes are recorded in the receipt.
The frozen C14 acceptance at b1ad828db63243a62941cc7416fe970710ffc654
still requires the physical-resolution hierarchy needed by the actual
blocking norm, near-zero/saturated sectors, and a valid physical normalization.
The smaller source class proved here does not meet that entire acceptance.

Keep the original compact SU(2) Wilson action, one complete adjoint Majorana
field, periodic space, antiperiodic time, integrated temporal holonomy, and
Gauss projection. No background is removed. Fix
\[
 \mu=1/2592,\qquad |m|\le\mu,\qquad x_m=1+m>0,\qquad g>0 .
\tag{1}
\]
The finite lattices are those admitted by the imported thermal transfer.
There are two distinct source times, so \(N_t\ge2\).
The proof in fact applies for \(m>-1\), with the displayed mass constants,
but all uniform statements here use (1).

Write \(E_m\) for the original signed Berezin/gauge integral divided by
its actual zero-source partition. In the inherited canonical normalization
\(\lambda=\sqrt{2\kappa}\chi\), \(\kappa=[2(m+4)]^{-1}\), the positive
physical transfer \(T\) satisfies \(Z_m=\operatorname{Tr}_{\rm phys}T^{N_t}>0\),
after the same source-independent scalar has canceled from numerator and
denominator. The exact map at a slice is
\[
 {\cal S}(Q)=F_m^{-1/2}F_m[Q]F_m^{-1/2}.
\tag{2}
\]
It is linear and \({\cal S}(hQ)=M_h{\cal S}(Q)\) for a scalar spatial-link
function \(h\). It is not multiplicative for coincident Grassmann factors.

For definiteness the following literal complete-contact budget is available:
\[
 Q=\sum_Aq_A(U)\lambda_A,\quad
 b(Q)=\sum_A\sup_U|q_A(U)|
                 \left(\frac2{x_m}\right)^{|A|/2}.
\tag{3}
\]
It includes scalar coefficients and every spin/color coordinate.
The main row theorem proves \(\|{\cal S}(Q)\|\le b(Q)\).
The Grassmann coefficient norm is submultiplicative,
\(b(QR)\le b(Q)b(R)\), because one first multiplies the original polynomials,
with all signs and vanishing repeated generators.
This statement does NOT assert \({\cal S}(QR)={\cal S}(Q){\cal S}(R)\).
Sharper inherited kernel budgets will be used in Section 5.

## 2. A sum over endpoint labels inside the physical trace

**Lemma.** On one Hilbert space, suppose finite families \(A_i,B_i\) obey
\[
 \sum_iA_iA_i^\dagger,\ \sum_iA_i^\dagger A_i\preceq u^2 I,\qquad
 \sum_iB_iB_i^\dagger,\ \sum_iB_i^\dagger B_i\preceq v^2 I.
\tag{4}
\]
Then \(\Phi(X)=\sum_iA_iXB_i\) has
\[
 \|\Phi(X)\|_{S_p}\le uv\|X\|_{S_p},\qquad 1\le p\le\infty.
\tag{5}
\]

For the operator-norm endpoint, regard the \(A_i\) as a block row and the
\(B_i\) as a block column. Their norms are at most \(u,v\), while the diagonal
amplification of \(X\) has norm \(\|X\|\). For the trace-norm endpoint, pair
against a bounded \(Y\) and cycle the trace:
\(\operatorname{Tr}Y\Phi(X)=\operatorname{Tr}(\sum_iB_iYA_i)X\).
The opposite two inequalities in (4) bound the latter elementary map
on operator norm by \(uv\). Trace duality proves the \(S_1\) endpoint.
Complex interpolation of the Schatten ideals proves (5); finite-rank
approximations extend it to trace ideals on the physical Hilbert space.
This is why both orders in (4) are required.

Now let \(X,Y\) be two ordered arcs of a thermal word. They contain arbitrary
bounded physical spectator insertions and respectively total transfer
powers \(n,N_t-n\), with \(0<n<N_t\). Repeated Schatten Hölder gives
\[
 \|X\|_{S_{N_t/n}}\le B_X Z_m^{n/N_t},\quad
 \|Y\|_{S_{N_t/(N_t-n)}}\le B_Y Z_m^{(N_t-n)/N_t},
\]
where \(B_X,B_Y\) are products of the spectator norms. Inserting (5) yields
\[
 \boxed{\left|\sum_i\operatorname{Tr}_{\rm phys}(A_iXB_iY)\right|
          \le uv\,B_XB_Y\,Z_m.}
\tag{6}
\]
All operators act on the same physical space. No trace over a charged
space and no absolute-to-signed vacuum ratio has appeared.
No lower bound on the fractional time gaps is needed.
Zero gaps between spectators use operator norms; collisions of original
fields have already been grouped by (2).

## 3. A genuine two-time source with all degrees

Fix the SAME two distinct times \(t,s\) for all active source labels \(j\).
Let
\[
 P_j=C_j(U_t,U_s)\,Q_j(U_t,\lambda_t)\,R_j(U_s,\lambda_s),
\qquad
 C_j(U,V)=\sum_{i=1}^{D_j}f_{ji}(U)\overline{h_{ji}(V)} .
\tag{7}
\]
The endpoint polynomials \(Q_j,R_j\) are even and individually gauge
invariant. Every scalar feature \(f_{ji},h_{ji}\) is bounded, continuous,
and individually gauge invariant on its own spatial slice.
Define
\[
 c_{jt}=\sup_U\sum_i|f_{ji}(U)|^2,\quad
 c_{js}=\sup_V\sum_i|h_{ji}(V)|^2,\quad
 c_j=\sqrt{c_{jt}c_{js}},\quad
 w_j=c_jb(Q_j)b(R_j).
\tag{8}
\]
A zero constant simply removes the zero source.
The bound uses (8), not \(\sum_i\sup|f_{ji}|\sup|h_{ji}|\).
There is no claim that every alternative optimized projective representation
has a larger norm. The improvement is a direct estimate for the supplied
factorization, independent of its displayed rank \(D_j\).

For multiindex \(\alpha\), expand the coefficient functions, and FIRST form
the complete endpoint Grassmann products
\[
 Q_\alpha=\prod_jQ_j^{\alpha_j},\qquad
 R_\alpha=\prod_jR_j^{\alpha_j}.
\tag{9}
\]
All factors are even. Thus the original source powers commute, and (9)
keeps every collision without an extra guessed ordering sign.
The scalar features have tensor labels \(I\) and satisfy pointwise
\[
 \sum_I|f_I(U)|^2
   =\prod_j\left(\sum_i|f_{ji}(U)|^2\right)^{\alpha_j}.
\tag{10}
\]
Put \(A_I=M_{f_I}{\cal S}(Q_\alpha)\) and
\(B_I=M_{\overline{h_I}}{\cal S}(R_\alpha)\).
Scalar multipliers commute pointwise with the fiber source operators.
Consequently all four sums in (4) are bounded, with
\[
 uv\le\prod_j w_j^{\alpha_j}.
\tag{11}
\]
Equation (6) and the EXACT coherent thermal identity prove
\[
 |E_m\prod_jP_j^{\alpha_j}|\le\prod_jw_j^{\alpha_j}.
\tag{12}
\]
This is a theorem on the actual interacting gauge integral, not a
fixed-background or finite-matrix extrapolation.

Let \(W\) be any finite ordered word of additional individually physical
slice polynomials, including odd ones. At \(t,s\), multiply its complete
local factors into (9) before using (2). At other times multiply all
same-time factors together before splitting the word into its two arcs.
The original odd ordering is retained by the inherited source identity.
If \(B\) is the product of their budgets (3), the same proof gives
\[
 |E_m[W\prod_jP_j^{\alpha_j}]|
       \le B\prod_jw_j^{\alpha_j}.
\tag{13}
\]
Thus arbitrary additional time slices and their thermal order are allowed.
This does not admit arbitrary independent crossing pairs of ACTIVE source
endpoints; (7) uses one fixed pair \(t,s\).

## 4. Full analytic norm and actual source-dependent normalization

For positive radii \(\rho_j\) define the complete Taylor norm
\(\|F\|_\rho=\sum_\alpha|[z^\alpha]F|\rho^\alpha\).
It is a submultiplicative Banach-algebra norm.
With the original source exponential,
\[
 F(z)=E_m e^{\sum_jz_jP_j},\qquad
 N_W(z)=E_m[W e^{\sum_jz_jP_j}],\qquad
 L=\sum_j\rho_jw_j ,
\]
equations (12)–(13), including the original factorials, imply
\[
 \|F\|_\rho\le e^L,\qquad
 \|F-1\|_\rho\le e^L-1,\qquad
 \|N_W\|_\rho\le B e^L .
\tag{14}
\]
No degree is discarded. Positive Grassmann degrees truncate at each finite
cutoff; scalar terms use their full ordinary exponential.

Since \(F(0)=1\), if \(L<\log2\) its geometric inverse converges in this SAME
complete algebra:
\[
 \boxed{
 \|F^{-1}\|_\rho\le\frac1{2-e^L},\quad
 |F(z)|\ge2-e^L,\quad
 \left\|\frac{N_W}{F}\right\|_\rho\le\frac{B e^L}{2-e^L}.}
\tag{15}
\]
The middle inequality holds on the closed polydisc.
This is nonvanishing of \(Z_m(z)=Z_mF(z)\), not of each background Pfaffian.
For any multiindex \(\alpha\), the fully normalized response obeys
\[
 |\partial^\alpha(N_W/F)(0)|
 \le\alpha!\rho^{-\alpha}\frac{B e^L}{2-e^L}.
\tag{16}
\]
All denominator responses are included. Also
\(\|\log F\|_\rho\le-\log(2-e^L)\), with the branch fixed at zero.
These are absolute sums of SIGNED INTEGRATED source coefficients; they
are not absolute propagator moments under a Pfaffian-reweighted probability.

## 5. An explicit cutoff-uniform physical two-time source

The following spatial kernel is PRIOR work, imported from the exact
same-slice kernel theorem. Its new use is inside the two-time source (7).

At each endpoint choose actual ordered spatial adjoint transports
\(O_t(r_t\leftarrow x;U_t)\) to a common root, and a REAL physical profile
\(f_t\). With the ORIGINAL field scaling \(\lambda_{\rm phys}=a^{-3/2}\lambda\),
set
\[
 \Lambda_{t,a}
   =a^3\sum_x f_t(ax)O_t(r_t\leftarrow x)\lambda_{\rm phys}(t,x)
   =a^{3/2}\sum_x f_t(ax)O_t(r_t\leftarrow x)\lambda(t,x),
\quad
 Q_{t,a}=-\tfrac12\Lambda_{t,a}^TC\Lambda_{t,a}.
\tag{17}
\]
The complete four spinor and three color components are present.
The transported field transforms at the root; its full scalar bilinear
\(Q_{t,a}\) is individually gauge invariant. Its double spatial integral
has the literal coefficient \(a^6\) in physical fields.
This is NOT the one-integral local mass density.

On the full coherent space of \(q=6V_s\) modes let
\(L_t=a^{3/2}(f_t(ax)O_t(r_t\leftarrow x))_x\otimes I_2\), with a consistent
spin/color ordering. Its six rows obey exactly
\[
 L_tL_t^\dagger=s_{t,a}I_6,\qquad
 s_{t,a}=a^3\sum_x f_t(ax)^2 .
\tag{18}
\]
Every transport is real orthogonal. The source kernel
\(\Delta_t=L_t^\dagger L_t\) is real symmetric, positive, spin scalar,
and has six eigenvalues \(s_{t,a}\). It changes only the source:
all original field coordinates are still integrated.

The source \(e^{uQ_{t,a}}\) shifts the original spatial coherent matrix
\(B_m\) to \(B_m+u\Delta_t\); pairing and temporal overlap are unchanged.
The imported coefficient identity and its exact norm (6a) give
\[
 \frac{\|{\cal S}(Q_{t,a}^k)(U_t)\|_{\rm Fock}}{k!}
 = e_k(L_t(U_t)B_m(U_t)^{-1}L_t(U_t)^\dagger)
 \le {6\choose k}(s_{t,a}/x_m)^k,\quad 0\le k\le6 ,
\qquad Q_{t,a}^7=0 .
\tag{19}
\]
The equality is pointwise before the gauge supremum.
Here \(e_k\) is the elementary symmetric polynomial and
\(B_m\succeq x_m I\). For a nonzero profile the sixth coefficient is
nonzero: all twelve independent smeared Majorana rows are saturated.
This is source rank, not a restriction on the integrated field.

Now take
\[
 P_a=C(U_t,U_s)Q_{t,a}Q_{s,a},\quad
 c=\sqrt{\sup_U\sum_i|f_i(U)|^2\,\sup_V\sum_i|h_i(V)|^2},\quad
 d_a=\frac{c\,s_{t,a}s_{s,a}}{x_m^2}.
\tag{20}
\]
In the Taylor coefficient of order \(k\), (10), (19), and (6) give
\[
 |[z^k]E_m e^{zP_a}|
   \le k!{6\choose k}^{\!2}d_a^k,\quad 0\le k\le6.
\tag{21}
\]
There are no higher coefficients: \(P_a^7=0\) in the ORIGINAL Grassmann
algebra, independently of whether its separately mapped operator is nilpotent.
Thus the COMPLETE envelope is
\[
 G(u)=\sum_{k=0}^6 k!{6\choose k}^{\!2}u^k
 =1+36u+450u^2+2400u^3+5400u^4+4320u^5+720u^6 .
\tag{22}
\]

For several labels \(P_j=C_jQ_{t,a}Q_{s,a}\) sharing these endpoint
composites, put
\(u=(s_{t,a}s_{s,a}/x_m^2)\sum_j\rho_jc_j\).
The multinomial identity sums every mixed coefficient to the same \(G(u)\).
Different endpoint composites instead use the general estimate (14).

The mixed-contact identity (12)–(13) of the prior spatial-kernel proof
gives explicitly
\(\|{\cal S}(W_tQ_t^k)\|\le b(W_t)k!{6\choose k}(s_{t,a}/x_m)^k\).
Normal ordering leaves the positive scalar-kernel coefficient as the middle
density, with all spectator rows outside it. It does not multiply separately
mapped fields. Apply (6) to all remaining ordered spectator times. Therefore
\[
 \|F\|_\rho\le G(u),\qquad \|N_W\|_\rho\le B G(u),\qquad
 \boxed{\left\|\frac{N_W}{F}\right\|_\rho
                   \le\frac{B G(u)}{2-G(u)}}\quad(G(u)<2).
\tag{23}
\]
This is the required relative source estimate on the same radius.

The exact rational certificates give
\[
 G(1/47)=\frac{21492799591}{10779215329}<2,\qquad
 G(1/46)=\frac{1196815717}{592143556}>2 .
\tag{24}
\]
The latter is a negative control on the ENVELOPE threshold, not a physical
partition zero. A more useful margin is
\[
 u\le1/72:\quad G(u)<8/5,\quad
 |F|\!>2/5,\quad \|F^{-1}\|_\rho<5/2,\quad
 \|N_W/F\|_\rho\le4B .
\tag{25}
\]
In particular, if \(c\le C_0\), \(s_{t,a}\le S_t\), \(s_{s,a}\le S_s\)
uniformly at fixed physical profiles, choose the cutoff-independent radius
\[
 \boxed{\rho_0=\frac{(1-\mu)^2}{72\,C_0S_tS_s}.}
\tag{26}
\]
Zero source profiles can be omitted. On a fixed spatial torus of side \(R\),
the profile \(f=R^{-3/2}\) has \(s_{t,a}=1\) exactly for every \(a=R/N\).
Actual spatial path lengths may grow under refinement; orthogonality makes
(18) independent of that length. This proves a uniform norm, not existence
or path renormalization of a continuum limit.

For an explicit joint gauge coefficient, let \(w(U)=\tfrac12\operatorname{tr}U_p\)
for a spatial plaquette and take a finite continuous nonnegative partition
of unity \(r_i\) of its interval \([-1,1]\).
Set \(f_i(U)=r_i(w(U))^{1/2}\) and \(h_i(V)=r_i(w(V))^{1/2}\).
Then \(C(U,V)=\sum_i\sqrt{r_i(w(U))r_i(w(V))}\) has \(c=1\).
If each partition function reaches one, its literal sum-of-separate-suprema
budget is the number of bins, while (26) has no such factor.
The equality defining the features means the SAME scalar formula is used
on the two slices; it does not identify their integrated gauge fields.
No positivity of their signed gauge marginal is assumed.

## 6. Boundaries of the result

The original gauge integral, temporal seam, holonomy, all spin/color modes,
zero-Pfaffian fibers and saturated coefficients remain in every identity.
The mechanism uses the positive PHYSICAL transfer to estimate signed
integrated coefficients. It never normalizes at a fixed background.

Admitted active source labels share two anchors. Additional ordered physical
spectators may occupy arbitrarily many times. General colored temporal
dressings, unrestricted joint gauge functions, arbitrary graphs of active
time pairs, and the actual repeatedly conditioned coarse source norm are
not covered. In particular, an individually colored factor in (7) would
invalidate the same-physical-space use of (6).

The uniform source in (17) is a spatially nonlocal, smear-then-square
observable. A local scalar density has a different cutoff budget, analyzed
with an explicit asymptotic in scale_and_failed_routes.md. Neither
cutoff-uniform norms for this smaller family nor finite rational checks
prove continuum convergence, a tuned interacting trajectory, complete C14,
or any change in scientific score.
