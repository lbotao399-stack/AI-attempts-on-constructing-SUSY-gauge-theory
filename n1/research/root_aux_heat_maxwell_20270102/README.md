# Literal auxiliary heat scalar: retained Maxwell coefficient and cubic weak-chart source

Issue [305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), PR [1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639), Step 05 / U05 and the first altered Maxwell input to Steps 08–13. Human operator Li Botao; OpenAI Dot, 2 January 2027. Target head `886cfeabfa1d5407e5c06ebb1895c4e19ae4b608`, scientific input `efa38049a1b4191cabece8660b2b4a24063448e4`. This is a local analytic source and quadratic metric comparison, not proof of the actual all-depth fitted history, `Compared`, or a score change.

Read [literal auxiliary weight](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ce40323324dbb3897467e97e394b13cbe824d3/n1/research/target_reconstruction_20261230/TargetReconstruction/Statements/Auxiliary.lean), [Paper.Step02](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/886cfeabfa1d5407e5c06ebb1895c4e19ae4b608/formal/overlay/Paper/Step02.lean), [Paper.Target](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/886cfeabfa1d5407e5c06ebb1895c4e19ae4b608/formal/overlay/Paper/Target.lean). Contrast the earlier [actual local polynomial shells and quadratic scalar price](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/efa38049a1b4191cabece8660b2b4a24063448e4/n1/research/native_referee_source_packet111_20261230/PR1639-actual-local-heat-polynomial-shells-genuine-finite-reads-and-quadratic-scalar-source-dec30.md), which treats the extracted positive-energy scalar and O(u delta²) local difference. Here the scalar is the **full literal log cosh** at finite u, with the complete physical quadratic source retained and a cubic weak remainder. No globally weak frame or interacting mass gap is assumed.

## 1. The first exact pushdown

Write V=fermionLinks(U), the literal two fine links per mid transporter. The scalar

    L_u(V)=log auxWeight(u,V)=(1/2) Tr log cosh(u H(V)/2)

depends only on V, and the heat/Pfaffian operator also depends only on V. Let w(U) be the original fine Wilson and cutoff factor. For each actual fixed bounded measurable fine marked observable F(U) (or each exterior coefficient before taking a Berezin integral), form the pushforward signed/complex measure of w(U) F(U) dU under the actual map U->V. Multiplication by exp L_u(V) commutes with this pushforward, simply by the definition of pushforward applied to each coefficient. Thus the scalar is a spectator in the exact fine conditional hard-two integration at fixed V, including all fine marked numerators. No change to the conditional fine integration or division by its vacuum density is made. Retune the resulting mid gauge law, not a fictitious one-step fine Wilson law with the aux scalar evaluated on single fine links.

## 2. Literal analytic scalar shells

On the full regular gauge support Step 02 gives H²>=1/2, ||H||<=13. The literal target also controls the fundamental mid plaquette chord, not just its adjoint chord: each mid plaquette is the signed transported product of the four elementary fine plaquettes on its two-by-two square. On nonzero target weight each fine chord is at most 1/1000 by IsCutoff, so the mid chord is at most 4/1000. Thus all fundamental plaquette logarithms used below on this support have an unambiguous principal branch. This fact is not inferred from adjoint regularity alone. Set M=16, S=I-H²/M²; hence ||S||<=q=511/512. Its range on the mid lattice is two. Use fixed r=1023/1024 >q and define

    F_u(z)=(1/2) log cosh((M u/2) sqrt(1-z)),    |z|<1.

Use the principal square root and the analytic log specified by (w-log 2+log(1+exp(-2w)))/2, w=(M u/2)sqrt(1-z). For u>=1, on |z|<=r Re w>=u/4 and |w|<=12u. The series for the final logarithm is bounded uniformly. Thus F_u=sum_n a_n z^n has |a_n|<=C u r^(-n), with C absolute. Continuous functional calculus on the actual spectrum identifies

    L_u(V)=Tr F_u(S(V))=sum_x sum_n ell_n(x;V),
    ell_n(x;V)=a_n Tr_spin,color (S(V)^n)_{x,x}.                      (1)

The literal finite-read ball has radius 2n plus a fixed padding. The sum over shells converges in operator norm and for each individual local density. Keep products of signed AP hops and their exact repeated occurrences within each polynomial, not absolute coefficients of all individual paths.

On a globally regular real reference, an actual normalized link-direction derivative of S of any fixed order d has bounded operator norm and finite support when that direction is a single link. For general directions of bounded supremum norm, bounded incidence still gives a dimension-independent operator norm. Differentiating S^n with d occurrences yields at most C_d(n+1)^d terms with remaining unhit factors bounded by q. Consequently each local degree-n derivative is at most

    C_d u (n+1)^d r^(-n) q^max(n-d,0).                                (2)

A tail n>B is bounded by C_d u (B+1)^d exp(-cB), reducing c if necessary. It is a bound on the actual grouped coefficient, not a derivative of a selector. Outside the literal regular support this proof says nothing.

## 3. Retain the actual covariant quadratic source before the reset

For ell_n choose a complete injective coordinate read box around x and ordered coordinate root paths, with all plaquettes needed for straightening its link loops retained. Assume their chord radii <=delta, with C(n+1)^2 delta small. The root-frame transporter of a link is a product of at most C(n+1)^2 transported elementary plaquettes: exchange adjacent coordinate moves in the two root paths closed by that link, retaining each exact conjugating subpath and orientation. This is the elementary nonabelian path telescoping identity. The physical AP sign is a separate hop sign and is not altered by this color frame.

Let Y_e be the su(2) logarithm of the root-frame link, and let Z_e be the sum of the logarithms of those transported signed plaquettes in the actual telescoping product. A principal logarithm exists for each plaquette; after conjugation to the root its norm is O(delta). The root-frame link itself is close to identity because the product has length O((n+1)^2). Expanding the product of exponentials and the logarithm at identity gives

    max_e ||Y_e||, max_e ||Z_e|| <= C(n+1)^2 delta,
    max_e ||Y_e-Z_e|| <= C(n+1)^4 delta².                             (3)

For example, bound the terms of total order >=2 by C (sum ||X_i||)^2 using the absolutely convergent exponential product and log series when sum ||X_i|| is small. This works for noncommuting factors; replacing the whole product by exp(sum X_i) is not an exact identity. Z_e uses the actual path transports before projection, not an independent flat reference.

Write Q_n for the homogeneous quadratic Taylor part of ell_n in the identity-centered link logarithms on its complete read list. For the local numerical polynomial only, extend all framed read links by identity outside the box; its value is unchanged exactly. At the identity-color reference, every first derivative inserts a single traceless color generator into a product that is otherwise identity in color; hence the first derivative of ell_n vanishes. For all sufficiently small link logarithms (including complex ones) the extended S lies within fixed small operator-norm distance of the flat S, by bounded incidence. Choose q<q1<r such that ||S||<=q1. The product rule for up to three directional derivatives, with the direction's sup norm before summation, gives

    |ell_n(Y)-ell_n(0)-Q_n(Y)| <= C u (n+1)^3 (q1/r)^n ||Y||_infty³,
    |Q_n(Y)-Q_n(Z)| <= C u (n+1)^2 (q1/r)^n
                       (||Y||_infty+||Z||_infty)||Y-Z||_infty.         (4)

For n=0, the corresponding Taylor terms vanish. Constants can absorb the fixed q1^-3 factor for n=1,2. Equations (3),(4) yield the local bound

    |ell_n(V)-ell_n(1)-Q_n(Z(V))|
        <= C u (n+1)^9 (q1/r)^n delta³.                              (5)

This construction is gauge invariant: root-frame links and all transported plaquette logs rotate by the common adjoint at x under a true gauge transformation, and Q_n is invariant under the common global color rotation because the original trace polynomial is. The chosen path procedure translates with x. To make exact signed-coordinate covariance of each decomposition explicit, average the Q_n(Z) over the finite signed-coordinate symmetry orbit of the rooted path procedure. Each choice has the same genuine quadratic Taylor part, since the gauge-invariant ell_n is unchanged by the root gauge and the discrepancy in (5) is cubic. The average therefore retains that same quadratic jet, with the same bound. It is not an averaging over independently selected physical measures.

**Fixed t-weighted derivatives.** For a fixed number d of actual link turns, multiply each of their Lie directions by t, where the weak read box has delta<=t. Permit each of the d complex turn parameters in a fixed small disk. The perturbed true plaquettes differ by O_d(t), since the actual link products have bounded number of factors. The root transports and inverses along the local straightening paths have norms bounded by exp(C_d(n+1)^2 t), hence uniformly bounded when (n+1)^2 t is small. Transported plaquette logs still have norm O_d(t). They depend holomorphically on the complex turn parameters: continue reverse paths by inverse, not by conjugate transpose. Their products and the root-frame log remain in the ordinary convergent local exponential/log charts; (3) holds on this polydisk with O_d(t). The identity exterior extension for the grouped finite polynomial also obeys the small global operator-norm perturbation bound on that polydisk. Thus (5) holds there with delta replaced by t and constants depending only on d. Cauchy's derivative estimate on a smaller disk bounds every such fixed mixed derivative by C_d u (n+1)^9 (q1/r)^n t³, with a harmless d-dependent polynomial factor if more read padding is required. For the literal tail n>B use (2) on the actual regular real reference with the fixed turn derivatives, without a complex chart for that tail. No derivative of a Borel predicate or of a cutoff boundary is taken.

It follows that the scalar with its constant and these exact covariant quadratic shells retained has local remainder

    C_d u [t³ + exp(-c'B)]                                           (6)

through fixed t-weighted jet order on a weak injective read region of radius C B. A fixed number of spare exponential shell weights may be reserved in all the sums by decreasing c'. In the original slow schedule t=S_x/sqrt(x), S_x=exp((log log x)^2), u of order (log x)^2, B a sufficiently large multiple of (log x)^2, we have

    u t³ = o(S_x/x),   u exp(-c'B)=o(S_x/x),   B²t->0.

Indeed the first ratio is u S_x²/sqrt(x)->0. Unlike the earlier O(u t²) estimate, this is a genuine small cubic remainder relative to the original local regular allowance, after changing the complete retained quadratic metric. It is not a proof that the original unchanged metric can absorb the full quadratic.

For a globally regular rough exterior, the grouped shell values have uniform C u(q/r)^n bound regardless of a local weak chart. The retained covariant Q_n(Z) for injective read boxes (n≤B) also has a uniform C u polynomial(n)(q1/r)^n bound (the plaquette log norm is bounded in the strict support, and all transports are unitary). A shell meeting an old flagged location is charged with its complete read support, without differentiation of the flag, and without duplicating that physical shell. For any fixed flag position the sum of the absolute scalar or quadratic shell bounds over all roots whose read box contains that position is at most C u sum_n polynomial(n)(q1/r)^n<=C' u, because the number of such roots is O((n+1)^4). Thus m flags have an added exponential price at most exp(C'u m) on this admitted physical regular support. If the original hard-owner reserve is exp(-c S_x² m), it pays this new factor after delay since u=o(S_x²). This only binds the scalar value charge on existing owners; the full signed owner integration, compatibility with corrected frames and possible repairs outside the original regular region are not proved here.

## 4. Infinite-volume Hessian and actual Maxwell coefficient

The full identity-centered Hessian of L_u can be defined on the infinite mid lattice by derivatives in finitely supported link directions, summing the grouped shells (1). A local derivative of S is finite-rank with support within a fixed distance of its link. In a term of the second derivative of Tr S^n, root the cyclic trace at one differentiated S factor, so the rank bound and (2) give C u(n+1)^2(q/r)^n for the two-link coefficient. If the second link is farther than 2n plus fixed padding, that term is zero by polynomial range; the mixed second derivative of S itself is zero unless the two links are within this fixed padding. Therefore the Hessian kernel K_{u,ij}^{ab}(x-y) is bounded by C u exp(-c |x-y|) and has exponentially weighted moments of every fixed order with bound C_d u. There is no volume factor. Color invariance gives delta^{ab} times one spatial-link kernel: the real adjoint representation of SU(2) is the irreducible three-dimensional rotation representation. All Hessian computations below use fundamental coordinates A=i A^a sigma_a, so the normalized Wilson plaquette price 1-ReTr/2 has quadratic term |curl A|²/2.

Use midpoint link Fourier phases, i.e. interpret A_i(x) as a vector on x+e_i/2. The exponential moments give analytic K_u(p) in a fixed complex strip. Exact invariance under local gauge transformations implies the discrete linear Ward identity

    K_u(p) d(p)=0,    d_i(p)=2 sin(p_i/2).                             (7)

To see this without an infinite trace of a constant, differentiate the relative polynomial traces for finitely supported link changes: they are finite rank and invariant under conjugation by gauge transformations of finite support. At identity the first derivative is zero. The second derivative annihilates every finite support gradient. Since the kernel is summable, Fourier transformation gives (7) at every p, not just a set of finite meshes.

Coordinate permutations and reflections act on the linearized midpoint links as ordinary signed orthogonal vector transformations R. The corresponding spin Clifford intertwiners rotate the gamma matrices. The Wilson operator is covariant under that rotation; H²=W†W is covariant even if det R=-1 because the chirality sign cancels. Hence the scalar log cosh, an even function of H, has

    K_u(Rp)=R K_u(p) R^T.

Inversion R=-I gives K_u(-p)=K_u(p), so no odd Taylor terms. By (7) the constant term vanishes: insert p=lambda v and let lambda->0 for all v. Signed-coordinate reflections and permutations force the quadratic diagonal terms to be a p_i²+b sum_{j!=i}p_j² and off-diagonal terms c p_i p_j. Applying (7) at cubic order forces a=0, c=-b. Define the scalar d_u=b. Exponential moments bound |d_u|<=C u and all fourth derivatives by C u. Thus for p close to zero,

    K_u(p)=d_u (|p|² I-p p^T)+O(u |p|⁴).                            (8)

The exact mid Wilson quadratic is K_W(p)=|d(p)|² I-d(p)d(p)^T, so the actual remainder after the marginal shift is K_u(p)-d_u K_W(p)=O(u |p|⁴). Retain this remainder as part of the physical modified metric, not as a discarded term. A concrete exact expression for d_u is available shell by shell: expand S^n as a finite sum of actual closed Wilson-hop paths with spin trace coefficients c_{n,path}. For a transverse abelian color test with momentum along axis 0 and links in axis 1, the sum of the signed test along a closed path is i p times its signed area projected to plane 01, plus O(p²). The adjoint trace of exp(theta i sigma_3) is 1+2 cos(2 theta), with second derivative -8. Hence the contribution of shell n to d_u is

    -8 a_n sum_{closed paths in shell n}
                c_{n,path} (area_01(path))².                         (9)

The sum in (9) is finite per shell; group it before taking the absolute bound. The Taylor/exponential-moment proof above gives absolute convergence over these **grouped** shell coefficients. The first possibly nonzero shell is n=2: in H^4 the eight unit plaquette loops in plane 01 at a fixed root have spin traces -1/2 each, and the S² coefficient of H^4 is M^-4. Thus the n=2 contribution is +32 a_2/M^4 (=a_2/2048 at M=16). The earlier shells have zero area. This is an exact normalization check, not an evaluation of the total d_u.

## 5. Finite AP torus and the modified metric

Let K_{u,N}(p) be the identity-centered finite torus Hessian in the same midpoint convention. For each fixed shell with path length 2n<N, every closed path has zero winding and AP factor +1. On lifting such a path to the covering lattice after fixing one differentiated link, the other differentiated link belongs to the unique corresponding lift in its path. This identifies the finite coefficient with the periodization of the infinite one. The same is true for repeated marks: distinct lifts differing by N cannot both occur on a path of length <N. For the longer shells use the trace-rooted norm estimate above; at most C(n+1)^4 possible infinite link-image positions appear per fixed finite residue. Summing n>=ceil(N/2) gives a per-link coefficient error <= C u exp(-cN) after reducing c to absorb the fixed polynomial factor. Fourier summation over at most N^4 residues gives again

    ||K_{u,N}(p)-K_u(p)|| <= C u exp(-c'N)                             (10)

at the torus momenta. The torus exact discrete Ward identity remains true with the periodic gauge gradient d(p); AP signs affect fermions, not that gradient. At p=0 the residual is real toron dependence and cannot be set to zero. The flat toron calculation proves that the scalar is not an exact Wilson term at finite N. Equation (10) only bounds that Hessian by an exponentially small term.

At every nonzero momentum, split a link vector into its d(p)-longitudinal and transverse components. Both K_{u,N} and K_W annihilate the longitudinal component, by exact gauge invariance. The transverse eigenvalue of K_W is |d(p)|². On the fundamental Brillouin zone, (8) gives ||K_u(p)||<=C u |d(p)|² for small p; away from zero the compact bound C u and the positive lower bound on |d(p)|² give the same conclusion. For every nonzero torus momentum |d(p)|>=c/N, so (10) costs at most C u N² exp(-c'N)<=C' u in the ratio. Hence for every vector v at nonzero p,

    |v* K_{u,N}(p) v| <= C u v* K_W(p) v.                            (11)

For beta sufficiently greater than u, and after separating the verified zero-momentum toron correction, the shifted actual quadratic action beta times K_W minus K_{u,N} is positive on the ordinary transverse modes, with relative metric change O(u/beta). Equations (8),(10) preserve the Maxwell form of the principal small-p marginal; its sign in the inverse gauge coefficient is beta-d_u because the scalar enters the positive logarithm of the gauge weight. The beta of the original fine Wilson law and the fitted mid coefficient remain related by the actual first hard-two response, not by an assumed equality. The full short-range modified metric, its p^4 remainder, and the cubic/quartic jets of the covariant Q_n(Z) must enter the actual stationary integration.

## 6. What still has to be proved

This derives the actual finite-u scalar's local corrected quadratic and irrelevant source, rather than bounding its extensive total by a constant. It identifies a genuine shifted mid metric and a small cubic weak contribution on the regular support in the original logarithmic schedule. It does not establish the full altered interacting gauge/fermion stationary fit, the common larger-depth source recurrence, exceptional-owner compatibility with all actual repairs, a positive selected normalized vacuum on the paired history, or convergence of literal marked correlation functions with the scalar retained. Those are required for Step 05 / U05 and the physical target version of Steps 08–13. There is no mass gap assumption and no score implication. The finite-volume heat operator estimate without this scalar also does not prove these claims.

`verify.py` independently checks the exact n=2 loop-area coefficient in rational complex spin algebra and the discrete Ward / Maxwell tensor coefficient argument in symbolic algebra.
