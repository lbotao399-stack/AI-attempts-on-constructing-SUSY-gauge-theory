# Sharp electric compression of the complete original transfer-energy scalar reader

D06 / Issue #300, PR #303, Wilson–Majorana only; operator Renko6626, native Dot Astra R98 physical lane. Input c03e89f741c884536a8ded7adde2dd4b97a318fc; candidate for independent review. No Codex. This bounds an error in the actual original many-body gap-pair spectral measure, on arbitrary subsets of the gap window, not just a change of the transfer used to compute time correlations.

## 1. A sharper single-cut statement, in configuration space

Same original strict subpole logarithmic calendar and all-AP physical transfer as R89 axial_transfer_dyadic_decay.md (96e4ef7fe389879ec7360f227d3af72d4ff88517), R90 actual_mass_slice_residual.md and R78 compressed_gibbs_heatbath.md (69cec95f49d52927e6a12e564e7cd27e2de68d43) sections 1-2. All-AP first, ordinary trace on the physical Gauss subspace including all Fock sectors. Native stage25 source_transfer_theorem.md @dca73e7869c364b5a1a712f1da1ce65a6974ef6a blob 75324f1cb1179284b54652d2eb2dc8f16e2087a5 Eqs. 19-25; critical_mass_all_ap_reflection.md and critical_mass_subpole_signed_chessboard.md @548321c0d44bf166c895ad11d69bf25978425a54, blobs be98d82487246de323997d672db2f502a037ea08 and f2f17d338387bba7ef075c905fcffe116fae9151; signed_scalar_susceptibility.md @026868f6d646f1f81d6fb867048f63acaa0fe013 blob eecb9d86fa26505c8309a86e16ac64873b96a35d Eqs. 3,4.

On one fundamental link let k(u)=exp(beta Tr(u)/2); irrelevant common constants cancel. Let k_sharp be its *actual character-series truncation* through spin J/2; the corresponding convolution equals the original link convolution times its sharp Peter–Weyl projection. It is not the Taylor polynomial E_J=exp(-beta) sum through n=J of [beta(1+t)]^n/n!, t=Tr(u)/2. But E_J has support at spin <=J/2 and k-E_J has nonnegative character coefficients since each (1+t)^n does. The positive character series of k converges absolutely uniformly: sum of its coefficients times dimensions at the identity equals exp(beta) by the positive Taylor character expansion. Hence the omitted sharp tail has uniform absolute value at most its identity value by |chi_j(u)|<=2j+1. The identity tail is bounded by k(1)-E_J(1), not by a dimension count. Consequently on *every* field,
```
 |k_sharp(u)/k(u)-1| <= exp(2 beta) delta_J,
 delta_J=(2e beta/(J+1))^(J+1),     J=ceil(beta log(2+beta)).
```
Indeed k(u)>=exp(-beta); Taylor relative Poisson error at identity <=delta_J. Since beta=4log(N)/K, exp(2beta) is a fixed polynomial price in N, so the right side is sp (smaller than every fixed inverse power of N). For the simultaneous spin cutoff P on a complete slice the kernel of K^(1/2) P K^(1/2) has product ratio 1+sp, uniformly on all plaquette configurations, using (1+eps)^(3N^3)-1. P commutes with Gauss and acts trivially on the Fock factors. No pointwise ordering of sharp kernels, cut through a source, or [X,P]=0 is assumed.

## 2. Physical scalar numerator, both adjacent cuts and two marked slices

Write X=K^(1/2) C K^(1/2) as in R89. For f=cos(2pi k_perp.y/N)/sqrt(V_s), or its sine partner, on one slice use the centered local additive mass *numerator*
```
 B = partial_f X - c X = K^(1/2) [partial_f C - c C] K^(1/2)
   = X^(1/2) A X^(1/2),       c = Tr(X^N A_raw)/Z.
```
A=A_raw-cI is the bounded original normalized scalar tangent from R90, ||A||<=C sqrt(V_s); centering is held fixed throughout. Owner's original logarithmic mass coordinates are expanded in direction f/(1+m) for this first derivative. Real f, hence B Hermitian. Let B_sh=P B P (finite rank). At finite N, X is injective positive trace class in the original physical Hilbert space; none of its eigenvalues or eigenvectors are replaced.

With D=B-B_sh and N>=4 one has the **same-ensemble, two-mark seminorm estimate**
```
 E := Tr[D X^(N-2) D*]/Z = Z^(-1) sum_ij lambda_i^(N-2) |D_ji|^2 = sp.   (1)
```
Expand the norm: each of its four traces has two adjacent *distinct site slices* carrying centered one-slice numerators, and all N-2 intervening steps on the other arc unmarked. P on an end of either marked numerator acts only at the adjacent electric bond midpoint; the shared midpoint has either I or P since P²=P. There are at most three changed complete temporal electric interfaces. In the cyclic native cut construction each P joins the ordinary half electric kernels into their sharp kernel, and leaves every spatial, Fock, twisting and Gauss factor unchanged. In particular the unmarked gauge kernel in the original Pfaffian path integral is multiplied by a scalar R independent of both mass variables with sup|R-1|=sp. One may insert the two P factors before differentiating two independent mass variables on the corresponding distinct site slices: neither differentiation acts on R. Terms containing -c are zero- and first-derivative numerators with polynomially bounded coefficients. All traces divided by the *same unreplaced original* Z are therefore within sp of Tr[B X^(N-2) B*]/Z.

For the last estimate signed-vacuum total variation alone would not bound mass numerators. In the unnormalized jet divided by Z one needs total variation of the zeroth, first and mixed-second unintegrated compatible Pfaffian derivatives. Concretely on the good set the inverse bound O(beta) gives at most a fixed polynomial times the positive original Pfaffian by finite-dimensional differentiation (dimension 12N^4, polynomial direction norms). On the bad set use the *undivided* complementary minor bound: expand a fixed number of skew variations in components; at fixed order the number of minors and coefficient sizes are polynomial, and every (d-2l)-Pfaffian minor is bounded by O(u^-l) times the full clipped paired-singular-value product M, u=c_0/beta. This is the exterior-norm bound on the (d/2-l)-th wedge of the skew form, equivalently the paired-singular-value Pfaffian comass estimate in R78 and its pinned input; does not divide by a singular Pfaffian. Bad integrated comass/Z<=exp(-c_1 beta²). Thus a bounded gauge multiplier R-1 costs its uniform norm times only polynomial N, including the independent spatial sums, contacts and fixed center coefficients. The two slices are distinct; no same-site logmass Hessian is being introduced. The four near-equal traces enter with coefficients 1,-1,-1,1, giving (1), nonnegative by Hilbert-space positivity. This reasoning does not assert a small relative error in tiny individual matrix elements or any normalized source-excited state.

## 3. Window-uniform original transition theorem, including the whole physical axial DD

Write p_i=lambda_i^N/Z. In the original eigenbasis only, define the array Atilde_ji=(P B P)_ji/sqrt(lambda_i lambda_j); do not treat X^-1/2 PBP X^-1/2 as a bounded operator. For p_i with lambda_i>=lambda_j>0 put r_ij=lambda_j/lambda_i. Equation (1) yields
```
 sum_{lambda_i>=lambda_j>0} p_i r_ij |A_ji-Atilde_ji|² <= E.         (2)
```
In particular every subwindow with log(lambda_i/lambda_j)<=g costs e^g E, instead of e^(Ng) for compressing the *normalized* insertion by its two exterior projectors. These are different source arrays. For g<=C log N the error is sp with the same J. This includes the whole physical middle gap interval, not merely the thermal gap O((log N)/N).

There is a stronger uniform claim without any restriction on the ratio. Use scalar_time_moment.md (52c8fa82149030dbbca621587a5b483aca991637) Eqs. 1-3 and scalar_spectral_tail.md (6533adfd699511f8d270b5ea3ea1d3828ce4f724). For fixed physical period and three distinct positive physical-frequency samples with Z_l,a in a compact positive interval, the exact positive multiplier of each original pair p_i |A_ji|² at lambda_i>lambda_j is
```
 h(r)=a²(1-r^N)(1+r)(1-r) / [r product_l(s+a² Z_l,a)],   s=(1-r)²/r .
```
For r<=1/2, s>=1/(4r) implies h(r)/r<=C a² r. For r>=1/2, h(r)/r<=C a^-4 by the three lower bounds a² Z_l,a. Thus h/r is bounded by a fixed polynomial globally, including arbitrarily tiny r. Equal eigenvalues and the equal-site excess do not enter this DD. For *any* subset W of distinct ordered positive-gap pairs, (2) shows sum_W p_i h(r)|A-Atilde|²=sp. The uncompressed weighted Gram is polynomially bounded by ||A||² sup h, even without a selected mass; the compressed weighted Gram is finite and polynomial by the triangle inequality in this weighted space. Cauchy–Schwarz for a difference of squared norms proves
```
 sup_W | sum_W p_i h(r) ( |A_ji|² - |Atilde_ji|² ) | = sp.           (3)
```
The estimates are uniform in the strip. The two real directions already contain 1/sqrt(V_s), so sum their two (3)s without another volume factor. This controls total variation of the nonnegative DD-weighted pair measures up to at most twice the displayed supremum. Restrictions by arbitrary spectral intervals or within a fixed eigenbasis are allowed; statements invariant under degeneracy may use whole spectral projectors. No inverse of the projected transfer, no replacement of transfer eigenvalues, no narrow-gap price e^(Ng). It is the restriction of the *insertion numerator* only. In particular a concrete exact finite boundary representation has matrix B_sh on Ran(P), and matrix-valued positive measure P 1_{X in d lambda} P there; it uses this original transfer measure, **not** the spectral measure of P X P.

The result is not an estimate of the retained DD. At r=exp(-Theta(a)), fixed P_phys=Na, h(r) is Theta(a^-3). Boundedness for this band still needs total retained squared bare transitions of order O(a³), vanishing o(a³); the corresponding weighted middle measure over all scales still needs the bound in scalar_spectral_tail.md. Nor would one axis alone prove arbitrary signed angular cancellation and Spin(4) covariance of the common D10 hierarchy. No tuned mass or score change.
