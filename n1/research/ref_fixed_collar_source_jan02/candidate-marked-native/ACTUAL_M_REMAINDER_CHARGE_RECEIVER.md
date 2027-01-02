# Actual #3083 separated remainder receiver: exact support and forbidden-charge channels

Scope: source-level proof on the original literal lattice (source 986dd35e0c0c930b90b0cd5886fb066ff7126be0) and the exact pinned #3083 interface, not a score or full target Ward proof. #3083 head f4e11ff7527569c24427347040a75faffded11f8: n1/research/target_ward_subspace_20270102/TargetWardSubspace/ConservedOnM.lean and research/Paper/SmearedWard.lean. Its upstream.tsv pins TargetReconstruction modules to 143b02dca0fe8ce575dfdce06e28e3d7daddbf3b, in n1/research/target_reconstruction_20261230: Statements/TargetCutoffs.lean, Statements/ConservedFromBreaking.lean, ConservedFromBreaking/Rows.lean and Statements/OneLattice.lean. Those are the exact receivers used below. No arbitrary redefinition of M or its required nontrivial physical probes is proposed.

## 1. Exact finite two-current remainder, all four coefficients

The actual SmearedWard.remainder is

    (a-b) response(w,0) + b response(w,beta)
      - sum_mu (mixed(zz,yy,x,mu,alpha) - mixed(zz,yy,x-e_mu,mu,alpha)).

The two responses have the very same Wilson weight w=wilsonFamily N beta hc, even for variation parameter 0. They differ only in the gluino shift factor; localWard proves their identities with precisely that fixed w. Combining the two gives a times the link part and b times the shift at beta on the variation side. This is not the bare breaking except at (a,b,zz,yy)=(1,1,beta/4,0). Both gamma structures of mixed are odd and flip chirality, so their raw one-letter sigma image has charge -chi_alpha. Wilson cutoff regularity and index in 4Z on its actual nonzero support are required as in Paper.Step11.

Let O=W(S) be any smooth physical polynomial with gauge dependence excluding the actual turned positive links at fineSite(x) and gluino support excluding x. Suppose its auxiliary support also excludes every x-e_mu. W and its inverse contract only at the same site, so support is preserved (or reduced); one must not infer link independence from Grassmann support alone. Then the two actual variations of O at x vanish identically for all gauge fields, and the full integrated original weighted response on O is zero separately for t=0 and t=beta, by variation_identity with the common w. This does not need an inverse D, uniform denominator or mass gap.

Now if S is of definite quarter charge q=-chi_alpha, multiplication by either mixed current at x or a predecessor uses the ordinary product in the auxiliary receiver, because there can be no onsite kappa cross pair. Its charge is -2 chi_alpha modulo4, forbidden by the original fiber_rotation. Thus the full actual remainder expectation with O is exactly zero, for arbitrary complex a,b,zz,yy. If q is even the same conclusion follows from fermion parity. Only the sector q=chi_alpha is left for separated odd external words. For integer charge q=4k±chi_alpha the surviving allowed terms of the variation/insertion have charge 4k and therefore lie in precisely the index=4k sector, not all topologies.

At overlapping sites there is also an exact reduction of the full remainder, without assuming it zero. Write mixed=sum_t J_t sigma_t (t includes site and color in the original order). For a pure q=-chi_alpha S, the ordinary first gauge insertion and gluino derivative of delta_tilde have forbidden charge; the ordinary product with the mixed current also has forbidden charge. Therefore the only finite terms are

    E[O remainder_x,alpha] =
     - a sum_(mu,c,t,j) gamma_mu[alpha,t] kappa_(j,(x,t,c))
                                E_sigma[d_j^R D_(mu,c) S]
     + sum_mu E_sigma[
       sum_(j,t) kappa_jt J_t(x,mu,alpha) d_j^R S
      -sum_(j,t) kappa_jt J_t(x-e_mu,mu,alpha) d_j^R S].

Here E_sigma is normalized using the same literal scalar and constant auxiliary orientation, and gauge coefficients inside E_sigma are kept there. The sign of the first term is the last-slot cross from ACTUAL_MIXED_AUXILIARY_CONTACTS; the divergence has the opposite sign to its current star contact. This is an all-degree local contact receiver for the forbidden channel. For q=chi_alpha the cross pieces and simultaneous derivative are forbidden instead, leaving ordinary auxiliary current, link insertion and shift. The two channels must not be conflated. The one-strength result in ACTUAL_SAME_CHIRAL_BREAKING_ROW is the specialization; here no expansion/factorization of general mixed fermionic correlations is made.

## 2. Exact SiteFields binding on the literal target span

At fixed period d and cutoff n let F be the actual SiteFields with hF : F.IsTarget(timed j,Z). For v=timed j(u) its original linearity gives

    F.phi(v,y,U) = sum_l,m u_l Z_lm latticeField(y,U,m).

This already includes the original time-factor map (timed j); no repeated -i or inverse Z is inserted. This polynomial is smooth for every n by Paper.Step24.field_smooth and finite scalar linearity. For x != y, variation t x alpha of this fixed finite linear sum is zero for every t by Step24.variation_far and linearity; thus SmoothFieldsOnM and NearFieldsOnM hold exactly for a submodule M contained in range(timed j), using a preimage of v and not requiring it unique. For NearFieldsOnM the epsilon torus distance hypothesis excludes x=y already at m=0, so no actual estimate on Z is needed, or even a large-cutoff threshold. For parity-transformed labels use the original hMpar; for the whole target span this is provided by actual target parity acting linearly, or directly by the raw label parity stability in Statements/LabelSection. An arbitrary smaller M must satisfy its own closure, not merely containment in the span.

This does not assert Smooth/Near for an arbitrary enlarged M. For the exact upstream BareLabels receiver, bareField reads a finite polynomial in seenLinks and seenGluinos (with scalar seamSign). Every such finite polynomial is smooth in the links at every n, so the same smooth conclusion follows for actual images under the fixed mix and linear section. For near support, if the actual finite set of representatives for generators of M has gluino/affected link range R_n in lattice coordinates (fine links have half the spacing), require (d/N_n)(R_n+2) ->0, with R_n taken large enough to include both the gluino offsets and the half-grid stored-link offsets from 2y+1. Then any fixed torus epsilon separation excludes all actually turned links and all differentiated gluino sites on those representatives. No automatic range bound follows from the source's parity or right-angle commutation of mix. The actual selected mix/section must supply the radius, not an alternate local polynomial.

## 3. Wrapped supports, actual Z and exact hb pieces

The requested #3083 BreakingVanishesOnM uses SiteFields.beside d beta c 3 w f with exactly the original ordered product of F.smeared in Statements/TargetCutoffs. At each site y of one external factor, the coefficient contains

    Delta^4 [wrapped(d,true,g,position Delta y) F.phi(v,y)
           +wrapped(d,false,g,position Delta y) F.phi(o.par(v),y)],
    Delta=d/N.

The odd wrap transforms the label by the actual parity, not by a chiral phase. A nonzero wrapped summand entails some translate of position Delta y by d times an integer vector in tsupport g; otherwise every summand is zero. This is the precise support argument already used in #3083 wrappedFar_onM. Under Separate d (w ++ [(0,f)]), different external site choices in any nonzero expanded product must be distinct modulo the torus, since two identical sites would yield two supports at distance zero after a period shift. If f(position Delta x) != 0, the sites y in every nonzero external term have torus distance >= epsilon >0 from x. For y=x-e_mu that distance is at most Delta, by the integer representatives of ZMod N: position(x)-position(x-e_mu)=Delta e_mu+d k for an integer k. Hence for Delta<epsilon each such y is distinct from x and every predecessor. This uses the actual centered chart and wrapped parity, not an infinite-volume shortcut. The original test Central d f ensures the normal quotient/forward seam conventions used in #3083.

Expand only the actual F.phi coefficients above. Each raw source label maps under W^-1 to a single local auxiliary type:

    .bilinear true / false: charge +2 / -2 (same mod4 charge 2),
    .strength r s b: charge chi_b.

At distinct site choices the inverse Wick of the ordered physical product is the ordered ordinary product of these inverse images, with no inter-site contact and with all original row coefficients, wraps and Delta powers retained. This proves a decomposition of each actual word into four quarter-charge channels, defined intrinsically by the polynomial W^-1 even if label preimages are not unique. The even channels and q=-chi_alpha contribution to the precise beside ... 3 expression are identically zero eventually in n for every choice of (a,b,zz,yy) at that n. The q=chi_alpha portion remains. For any selected exterior row which is genuinely pure in the forbidden charge, this discharges its separated hb exactly, independent of limits, scaling or positive Gram. The original parity-block condition of Z does not ensure its fermionic rows have single chirality. It is not permissible to replace Z by a block-diagonal surrogate.

For one useful actual set of physical labels purity does follow without assuming the full Z chiral. The source ConservedFromBreaking/Rows.field_flow applies exact RowsRead with hF and gives F.phi(flow j z y alpha mu)=mixed(zz,yy,mu,alpha). It is exact, and the same proof currentReadFromRows gives CurrentReadOnM on the required words. Thus genuine selected flow rows, when their actual RowsRead certificates are available, are pure charge -chi_alpha regardless of other Z rows. Literal centered bilinear target rows are pure mod4 charge 2 under the actual parity-block Z, even if they mix both chiral bilinears. Any separated word made of these exact pieces has definite total residue. This uses the original flow coefficients and -i read; no choice of zz,yy separate from actual RowsRead. Neither their nonzero selected values nor complete physical current reconstruction are proved here.

## 4. Precise remaining limit conditions

Let O_n^(allow) be the actual W image of the q=chi_alpha component of the full wrapped exterior product. By the exact same source localWard / tested, and support separation, its contribution to hb is

    sum_mu sum_x Delta^4 Q_mu(f,Delta)(position Delta x)
        E[O_n^(allow) mixed(zz_n,yy_n,x,mu,alpha)],

with the exact quotientTest of #3083 and its supportRoom/stepValue. All contact terms vanish at these supports. Only this distributional combination, not the absolute size of either current alone, is needed to tend to zero. If the external word is pure forbidden/even it is zero with no estimate, but the actual prescribed M generally contains allowed words.

For a sufficient quantitative leakage criterion at a fixed period, expand the actual external polynomial tensor by raw local label tuples and wrapped parity. Let e_n be the sum of absolute coefficients of the allowed residue among those label combinations before the site quadrature (max over the finitely many parity choices), in the same actual Z and label preimages. Let K_n bound the normalized literal ordered correlation of each such tuple with either unit-coefficient current structure at sites within the actual separated supports. With fixed number r of external factors, each wrapped coefficient is uniformly bounded at fixed d and fixed compact support, and the lattice volume sum Delta^4 sum_x gives d^4. For interior f the forward quotient is bounded by ||partial_mu f||∞. Finite triangle inequality thus bounds the remaining expression by

    C(d,w,f) e_n (|zz_n|+|yy_n|) K_n .

This is an exact sufficient condition if the product tends to zero (or if the signed current combination cancels directly). No such bound on K_n or leakage is supplied by gauge-only concentration or positivity of a single reflected Gram. If the pure actual selected rows have zero leakage then no bound is needed for that forbidden channel. In general do not infer it for allowed physical current probes.

The FiniteMomentumBreakingOnM hfin in #3083 is a different stress-tensor insertion with a derivative on the middle slot and requires the same actual T and measured derivative read; FiniteUpperLowerDefectOnM uses actual delta labels, wmn and annulus bounds, not just the local current contact. The exact h_b pieces here provide no unconditional hfin/hup/annulus. They do identify two genuine smooth/local hypotheses for the target span and isolate the remaining one residue class of the Step25 physical remainder. Enlarged source M and common limit families remain the required original ones; no score claim follows from shrinking M to vacuous parity-only probes.

Independent replay verify_m_remainder_charge.py checks 2079 centered predecessor modular-chart identities and all 2048 combinations of a two-site 4-spin exterior word and appended letter, including ordinary/cross charge selection and cross vanishing for distinct sites. The actual selected compensated low-map work independently reports joint positive Gram and chirality calibration, rather than an exact full-Z charge leakage bound; this note consequently does not use such a bound.
