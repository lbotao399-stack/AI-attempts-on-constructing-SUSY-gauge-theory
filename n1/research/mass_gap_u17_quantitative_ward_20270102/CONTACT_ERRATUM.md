# Actual original same-chirality simultaneous contact law: narrow erratum to the magnetic pair audit

Issue #305, original adjoint-overlap regulator, no mass-gap premise. Input main `45ce40323324dbb3897467e97e394b13cbe824d3`. Operator Botao Li; author OpenAI Dot. This is a mathematical cross-check and repair of the wording/algebra in `n1/research/native_referee_source_packet118_20261230/PR2142-actual-original-Magnetic-P-even-site-Pfaffian-orientation-centered-pair-pointwise-positivity-dec30.md`, §3. The primary original source already specifies the correct *product over distinct quaternionic lines*. The audit's displayed trace formula is correct for that source and for separated supports, **not** for the ordinary product of two individually centered scalar bilinears with overlapping supports. Thus the original U17 separated positivity proof is unchanged. The correction below explicitly identifies the whole finite all-order contact law on the existing source, not an alternate P fit or a new source definition.

## 1. Original field, Pfaffian orientation, and exact finite source

Read the original `n1/research/overlap_adjoint_20261205/reflected_chiral_powers.md`, first formula and Signs of the diagonals; `chiral_bilinear_separation_law.md`, first paragraph and (1); `chiral_kinetic_residue.md`, centered-source Pfaffian identity; `n1/research/mass_gap_20261227/gap_twisted_pair_dec27.md`, §1, (2)–(4), at the input commit. These are the source definitions used by this result. The same even-n spin-major order and charge form C of the pinned §1 orientation audit give Pf(C)=+1; on the actual n=32·3^k and variable allowed odd-ratio refinements no change of orientation is made. The argument applies in the actual collar support at each fixed field U using the original quaternionic reality. Outside the support the physical gauge factor is zero. Keep the original undivided Pf(CD_m) throughout, with m the purely algebraic positive mass regulator, D_m=mI+(1−m)D. No positive mass is inserted in the actual target.

Let P_+ be the chosen original chiral projection. A site has three quaternionic color lines, each complex rank two, with projections P_i that are C-compatible. Let M_i=ξ^T C P_i ξ/2 be the original raw Grassmann bilinear. M_i²=0 because it is a decomposable two-form. All M_i commute (even parity). For a diagonal real site function f, define M(f)=Σ_i f(x_i)M_i and τ(f)=Tr_C(P_+f)/2=3Σ_x f(x). The original individually centered strength is O(f)=M(f)−τ(f). The same original physical bare Z and powers of a multiply each profile; these scalar factors are included in the following T, not dropped or restored after differentiating. Define T=Σ_l t_l f_l, as a diagonal matrix on P_+ with one scalar per site and hence one value on triplet lines. The original contact-subtracted marked product is

    C(T)=∏_i [1+T(x_i)(M_i−1)].                         (1)

As formal series at T=0 this equals

    det_C(I−T)^(1/2) exp(M(T(I−T)^(-1))).                  (2)

Indeed line-by-line `(1−u)exp(u M_i/(1−u))=(1−u)+u M_i`; the apparent poles cancel. The square root is the polynomial ∏_i (1−T(x_i)) whose constant term is +1, not an arbitrary sign or an absolute value. C(T) is independent of the orthogonal color line decomposition by (2). This is the literal `reflected_chiral_powers.md` source, extended to multiple independently marked strengths on the identical site lines.

Write B_m=P_+D_m^(-1)P_+ on the plus space and A_m=B_m−I. Dividing ONLY at m>0 by the original positive fixed-field Pf(CD_m), squaring the Pfaffian generating identity (with the same physical sign), and using the determinant lemma on the plus block gives

    (E_m C(T))² = det_C(I−T) det_C(I+B_m T(I−T)^(-1))
                = det_C(I+A_m T).                         (3)

The equality of formal square roots is unique since both constant terms are one. Multiplication by Pf(CD_m) gives a polynomial in the marked strengths and in matrix entries before taking m→0. This is precisely the old physical source; nothing is inferred by dividing through a massless singular background.

## 2. Ordinary centering versus true coincident counterterm

At m>0 ordinary Wick pairing of two *individually centered* fields gives

    E_m[O(f)O(g)] = (τ fA_m)(τ gA_m) − τ(f B_m g B_m).       (4)

This follows by differentiating det_C(I+B_m(t f+u g))^(1/2) and multiplying by exp(−tτ(f)−uτ(g)). Expanding B_m=I+A_m, and using diagonal fg=gf and cyclic trace, the second term in (4) equals

    −τ(f A_m g A_m) − τ(fg) − 2τ(fg A_m).                   (5)

The last two terms vanish for the separated profiles of Pair §1, but **do not vanish by individual centering for overlapping profiles**. E.g. on any actual invertible overlap field at m=0, B_0=I by the exact chiral inverse identity, so E_0[O(f)²]=−τ(f²) for real nonzero f. No positivity or mass-gap assertion for this ordinary product is valid. (There is no contradiction with OS positivity of reflected operators, which is a different pairing.)

The coefficient of tu in the original C(tf+ug), however, is

    [tu] C(tf+ug) = O(f)O(g) + 2M(fg) − τ(fg)
                  = O(f)O(g) + 2O(fg) + τ(fg).             (6)

Derive from (2) by product rule or by excluding the repeated line in (1), using `(M_i−1)²=1−2M_i`. E_m of the second summand of (6) equals τ(fg)+2τ(fgA_m), exactly cancelling (5). Thus the audited trace formula `(τ fA_m)(τ gA_m)−τ(f A_m g A_m)` requires (6) or fg=0. This is the actual physical original contact rule; no need to alter Pair's separated source or reinterpret its sign.

## 3. Simultaneous arbitrary finite order, not sequential independent centering

Taking the formal logarithm in the even Grassmann algebra in (2) gives

    log C(T) = Σ_{b≥1} [M(T^b) − τ(T^b)/b].                (7)

For a finite list of separately marked scalar parameters t_1,...,t_k, put f_B=∏_{i∈B}f_i for each nonempty subset B of {1,...,k}. Let b=|B|; the **exact** labeled coefficient is

    [t_1...t_k] C(T) = Σ_{π set partition of {1,...,k}}
          ∏_{B∈π} [b! M(f_B) − (b−1)! τ(f_B)].             (8)

There are no omitted symmetry factors: each mixed coefficient of T^b for a labeled block is b! f_B and the exponential sums unordered set partitions. All bilinears even, all original graded Grassmann signs are in their even M_i values; no interchange of odd insertions is used. A block of size one is O(f_i). A block of size ≥2 is supported only on the simultaneous overlap of all its profiles. Equation (8) therefore gives one compatible contact correction for each arbitrary finite number of same-chirality marked fields, rather than pairwise corrections applied in a nonassociative order. For jointly disjoint supports, all non-singletons vanish and it reduces to ordinary product. The same formula holds with actual complex scalar strengths by polynomial extension. The local structure and original factors of a/Z are preserved since the profile strength is T itself and every coefficient contains each label once. This identity concerns raw microscopic chiral scalar insertions; mixed chirality, gauge/current and SUSY variation contacts are separate U12/U13 obligations.

## 4. Undivided massless selection and sign

At any fixed gauge field in the collar, with complex kernel rank r of D and selected chiral part E_+ of rank r_+, the source audit's original spectral identity gives A_m=(m^(-1)−1)P_{E_+}+O_U(m), with the O_U(m) on ker(D)^⊥ and no mixing of kernel and complement. Let p_red be the positive original reduced Pfaffian; Pf(CD_m)=m^(r/2)(p_red+o_U(1)). From (3), for each fixed T the determinant is at most O_U(m^(-r_+)), by multilinear expansion in the r_+ kernel rows. If r_+<r, the squared undivided coefficient tends to zero. If r_+=r, multiply by m^r and use the determinant lemma for the rank-r term: the limit is det_C(E^* T E), where E is the original paired isometry onto the pure plus kernel. The nonnegative physical polynomial square root for T≥0 (small real T<1 gives an accretive D_m+P_+T/(1−T), no zero eigenvalues, hence no sign flip from T=0) fixes the limit as p_red sqrt(det_C(E^* T E)). No uniform limit in U is used: the original undivided finite exterior polynomial already gives every coefficient continuously, and the massless identity follows pointwise; integrate only after this identity with the original nonnegative gauge factor. The degree in T is r/2. This identifies the pure r=2k same-plus contribution to the exact k-mark product, with zero on every other rank (including both-chirality kernels). The ordinary centered product would instead contain lower-rank local coincident terms from (5).

For nonnegative profile functions every coefficient in (1) after the normalized positive-m Pfaffian is nonnegative by the original multiaffine line proof in `reflected_chiral_powers.md`: substitute independent strengths per line, the determinant has positive Hermitian part for nonnegative strengths, the real polynomial has no zeros there and starts +1; the leading monomial as all chosen strengths tend to infinity gives its nonnegative coefficient. Restoring the positive undivided Pfaffian, taking m→0 coefficientwise, and substituting T(x_i)=Σ_l t_l f_l(x_i) preserves nonnegative coefficients. Thus this is true even for overlapping positive profile marks in the **original corrected** convention. In pure rank four, (3) gives exactly the original paired trace formula of Pair(3), including profile overlap if (6) is used. This does not imply a positive continuum condensate from bare positivity and does not pay the uniform terminal ratio in Pair(4).

## 5. Score and replay scope

The U17 rubric remains 3/4; the proof does not supply the actual selected marked history or fixed-volume/infinite-volume normalization. It does rectify a technically dangerous statement at the audit level and gives an explicit all-order contact compiler for one original physical source. This directly protects the existing exact finite source rule (U02, already closed) and the coincident-source portion of U12; it is not enough for U12=1, since complete mixed current/Ward/anomaly source and original RG providers remain open. The primary original source is already correct. The source audit should be read with the explicit disjointness/contact qualification above, not as a reason to retract original Pair proof.

`verify_contacts.py` supplies independent exact rational coefficient checks: direct multiplication of the original line factors versus the simultaneous set-partition rule, and determinant/polarization checks for a nontrivial real paired covariance (including overlap), plus the plain-product counterexample. These are finite controls of combinatorics and normalization; the general proof is the displayed algebra. No Lean or continuum claim.
