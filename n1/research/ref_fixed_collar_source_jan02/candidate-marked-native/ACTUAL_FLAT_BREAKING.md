# Exact nonzero flat bare breaking and a finite normalized degree-three detector

Status exact finite algebraic result, independently checked with Gaussian integers and symbolic entry calculations. It is NOT a nonzero continuum anomaly, nor a nonzero correlation of the particular target local fields. No native full replay and no scoring credit.

## The actual source at flat field

Use precisely Paper.Target.latticeIntegral, Paper.Step24.breaking, Paper.Supervariation.response and Paper.Variation.linkForce. At U=1 every fieldStrength is zero, hence current and gluinoShift vanish. For any actual IsCutoff c, its value at identity is positive and is a smooth function of the real trace. Along any link turn exp(i t pauli_a) on a flat configuration, the first derivative of each plaquette trace is zero (traceless Pauli); thus both the gauge Wilson derivative and the cutoff trace derivative vanish, and logSlope w=0. No extra plateau assumption is needed for this flat statement.

The exact remaining operator is the odd cubic

    breaking(beta,w,x,alpha,1)
       = - sum_(mu,a) form(pairSlope(opposite N,(x,mu),a,1))
                         * turnField(x,alpha,mu,a).

The order is form (quadratic) followed by turnField (linear), with the source minus. It is independent of beta at this field.

## Actual N=2 antiperiodic source, exact projector slope

Take N=2, cut_i=N/2=1 and x=(0,0,0,0). On the site space let T_i be the exact flat hopping row-to-column shift from Paper.Step02, with sign - when row x_i=1. Then T_i^2=-1, T_i^*=-T_i, and different directions commute. Spin gamma_i are the four explicit source matrices. At flat, color is the identity. Omitting only the tensor identity symbols, actual Wilson is W=3+sum_i gamma_i T_i, and H=Gamma W with Gamma=gammaFive. By the explicit Clifford relations H=H^* and H²=13 I; the Gaussian-integer checker also verifies both as full direct coordinate matrices.

The original link turn is Paper.Vary.arc=cos(t) I+i sin(t) pauli_a, and Paper.Smooth.hoppingSlope uses ad(i pauli_a)*adjoint(U_link) at the affected row. By the actual Paper.Step01.ad definition,

    ad(i sigma_a)_(cb)= (1/2) Tr[sigma_c (i sigma_a sigma_b-sigma_b i sigma_a)]
                     = -2 epsilon_(a b c).

In particular for a=1 with zero-based Pauli labels, the relevant entries (c,b)=(0,2),(2,0) are -2,+2, checked directly from the source Pauli matrices. Let E_mu be the single positive site edge matrix at x→x+unitStep mu (seam sign + at x=0). Factoring out this fixed real skew color ad matrix, the actual H derivative K_s on the site-spin block is

    2 K_s = Gamma[-(E_mu-E_mu^T)*I_spin + (E_mu+E_mu^T)*gamma_mu].

This uses exactly Paper.Smooth.hermitianSlope: adjoint of hoppingSlope changes E to E^T and ad to -ad, hence the displayed relative signs. No Fourier transform is used.

The native CF.Operator.Series.projector is (1/2)(1+polarity(H)); on the admitted regular sector polarity=sign(H). It is the POSITIVE sign projector, not its complement. Differentiate P²=P and HP=PH at flat. The derivative D has zero diagonal blocks relative to P±; its mixed blocks obey 2 sqrt(13) D_+-=K_+-, and the analogous negative direction with the same positive coefficient. Therefore

    D projector_H[K] = (K-H K H/13)/(4 sqrt(13)).

This also follows from the spectral divided differences; the argument fixes the sign without assuming a protected physical mass gap. Paper.Smooth.overlapSlope is Gamma Dprojector, and Paper.Variation.pairSlope has onSpin(chargeConj) on the LEFT. Thus the actual derivative matrix is C Gamma (K-H K H/13)/(4 sqrt(13)), with C=chargeConj, order C Gamma (not its reversed or missing factor variant). All remaining matrix numerators are Gaussian integers over the single positive sqrt(13) denominator.

## Explicit ordered source coefficient

Take alpha=0 and the following three components in precisely this order:

    p = ((0,0,0,0), spin 0, color 0)
    q = ((0,0,0,0), spin 2, color 1)
    r = ((0,0,0,1), spin 1, color 2).

The explicit gamma row alpha=0 has support only at spins 2 or 3; hence the only way a term of breaking has this ordered triple is for turnField to supply q, with color a=1 and mu=2 or 3. It cannot supply p (spin0 absent) or r (wrong site). Paper.Grassmann.form(M)=(1/2) sum_{i,j} M_ij lambda_i lambda_j, so the ordered p,r coefficient is (M_pr-M_rp)/2. Appending lambda_q swaps q and r once, canceling the overall minus of breaking. The two actual pairSlope entries and their ordering contributions, independently computed by the symbolic direct-entry projector method, are:

    mu=2: M_pr= i sqrt(13)/676, M_rp=-i sqrt(13)/676,
          gamma_2(0,2)=-i, ordered contribution sqrt(13)/676.
    mu=3: M_pr=5 sqrt(13)/676, M_rp=-5 sqrt(13)/676,
          gamma_3(0,2)=1, ordered contribution 5 sqrt(13)/676.

Their sum is exactly

    coefficient_(p,q,r) breaking(1) = 6 sqrt(13)/676 = 3/(26 sqrt(13)) ≠ 0.

The first full-matrix Gaussian-integer implementation uses the common denominator 208 sqrt(13) after form's factor 1/2; it gives numerator 24 for the same ordered triple, 2976 nonzero cubic monomials for each alpha, and includes all 34560 nontrivial ordered summands. The independent symbolic computation uses the source ad trace directly, direct H/K entries and positive/negative projector formula; it gives the same witness above. No floating-point tolerance or missing same-coordinate term is involved.

## Arbitrarily large even periods of the specified parity: exact coordinate compression

Let N=2r0 with r0 odd. Take the actual opposite cut_i=r0. In one dimension multiply the two-period sign repeat by z(x)=-1 if canonical x>r0, +1 otherwise (the exact seam gauge from the earlier seam packet). The 1D real matrix B sends f at x modulo 2 to

    z(x) (-1)^floor(x/2) f(x mod 2).

Direct evaluation at each step, including row r0 and the periodic last row, gives T_N B=B T_2. The last seam works because r0 odd: (-1)^(r0-1)=+1. Its norm identity is B^T B=r0 I. At the positive link 0→1, both repeat signs are +, so B^T E_N B=E_2. These identities were separately checked exactly for odd r0=1,3,5,7,9,11,13; the above formula proves them for every odd r0.

Take the tensor of these four site maps, tensored with the unchanged spin/color labels, and normalize R=r0^(-2) times that tensor, so R^T R=1. It obeys H_N R=R H_2 and its true adjoint relation, since H_N is Hermitian. The range is a reducing subspace. For the same local link derivative at x=0 in each direction, compression is

    R^T K_N R=r0^(-4) K_2,

because both local endpoints have sign + and each normalized coordinate contributes r0^-2; the exact adjoint hopping derivative has the same compression. No summing over other physical links. The positive projector compresses to P_2 by reducing functional calculus. Compress its differentiated projection and commutator identities as above; they obey exactly the same equations with H_2 and r0^-4 K_2, so the unique mixed-block derivative is r0^-4 times the N=2 derivative. Spin C and Gamma commute with the site embedding.

Substitute lambda_(N,i) -> sum_j R_ij lambda_(2,j) in the actual exterior algebra, a permitted linear exterior homomorphism. R is real, so transpose rather than adjoint ambiguity in the quadratic form disappears. pairSlope form compresses with r0^-4; actual turnField at x0 with r0^-2. Therefore the ENTIRE flat cubic restricts exactly to r0^-6 breaking_(N=2), and remains nonzero. This proves nonzero bare operator for arbitrarily large N=2 mod4, including multiples 2B with odd B and odd quotient. It does not assert the particular selected history has this parity, or every even N, or a uniform nonzero normalized continuum contribution.

## Actual normalized finite detector with a fixed-degree, generally nonlocal smooth test

At flat N=2 the overlap is D=(1+W/sqrt(13))/2. Its real part is the strictly positive scalar (1+3/sqrt(13))/2, hence it is invertible. The actual skew pair matrix M=C D is invertible and the Berezin Gaussian functional L(F)=berezinOn(gaussianOn(M) F) has L(1) nonzero. More generally for any even antiperiodic flat N, each T_i^N=-1 prohibits ±1 eigenvalues; the skew derivative S_i=(T_i-T_i^*)/2 is invertible. The commuting flat shifts and Clifford relations imply A=sum gamma_i S_i antihermitian with -A²=sum S_i^* S_i positive definite. The scalar Wilson Laplace part commutes with A, so W is normal, has no real eigenvalue, and D=(1+W(W^*W)^(-1/2))/2 has no zero. Thus the same Gaussian normalization assertion holds in the specified larger periods. No uniform physical spectral gap is invoked in this free-field test.

Use the exact source right derivative and slopeForm. Define eta_p=slopeForm(M,p), c_pq=deriv_q eta_p=M_qp for M skew. The source Supervariation.gluino_identity is precisely the right-Berezin integration-by-parts rule

    L(F eta_p) = -L(deriv_p F).

For any degree-three X and any ordered distinct p,q,r, the explicit fixed-degree detector is

    W_pqr = eta_p eta_q eta_r + c_qr eta_p - c_pr eta_q + c_pq eta_r.

For clarity expand the right derivative in the actual order:

    L(X eta_p eta_q eta_r)
      = -c_qr L(X eta_p)+c_pr L(X eta_q)-L((deriv_r X) eta_p eta_q),
    -L((deriv_r X) eta_p eta_q)
      = c_pq L(deriv_r X)+L(deriv_p deriv_q deriv_r X)
      = -c_pq L(X eta_r)+L(deriv_p deriv_q deriv_r X).

Hence L(X W_pqr)=L(deriv_p deriv_q deriv_r X)=coefficient_(p,q,r)(X)*L(1). For the actual odd source insertion order O X, choose O0=-W_pqr (both odd), so L(O0 X)=L(X W_pqr). This gives exactly the nonzero normalized fixed-flat witness above, without dividing by individual transition overlaps. The detector uses the true pair matrix, not a new choice of bare action. Its degree is at most three plus its explicitly written linear contact; it is generally nonlocal in the lattice coordinates because eta involves M. The independent right-Grassmann finite checker validates this signed formula directly.

This even yields a true finite gauge-integrated normalized breaking expectation for some allowed smooth test, but not a target physical-field expectation. Fix actual N=2, actual beta>0, actual IsCutoff c, and take O0 as the constant exterior polynomial evaluated using the flat M. The unnormalized h(U)=berezin(gaussian(pairForm(U)) O0 breaking(U)) is continuous near U=1 because the real Wilson cutoff density stays positive there, the overlap is in the strict regular domain, pairSlope is continuous there, and logSlope is continuous where density>0 (Paper.Variation.link_identity proof supplies the actual derivative). At identity h(1)≠0 by the preceding detector and nonzero Gaussian normalization. There is an open neighborhood where Re(conj(h(1))*h(U))>0 and w.density>0. Choose a smooth nonnegative scalar bump chi(U) supported in this neighborhood, positive on a smaller identity neighborhood; e.g. a smooth function of the sum of squared ambient link matrix distances to one. This yields a genuine Smooth insertion O=chi O0 in Paper.Variation, degree<=3. The finite product Haar prior has positive mass on the smaller open set, so the real part of conj(h(1))*latticeIntegral(beta,c,O breaking) is strictly positive. The exact target denominator is nonzero by Paper.Step03. Thus the full gauge-integrated normalized breaking read for this fixed smooth test is nonzero. The bump and detector may depend on N,beta,c and need not be local or gauge invariant. This is an allowed observable in the original finite Step24 relation, not claimed to be a target local bilinear/strength product or its continuum limit.

In the original exact Ward identity this nonzero breaking term is balanced by the actual current and local variation/contact terms. It does not prove an uncanceled continuum anomaly or nonzero breaking for a fixed current-normalized physical test. It specifically rules out setting the bare breaking operator identically zero on flat/small fields, which would be an invalid shortcut in a marked construction proof. All-scale normalized irrelevance still needs genuine current/contact renormalization and stage-local control.
