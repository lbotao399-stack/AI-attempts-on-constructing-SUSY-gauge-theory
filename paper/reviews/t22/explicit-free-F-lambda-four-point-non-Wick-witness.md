# Step22 second conjunct: explicit free composite Fλ non-Wick witness

Exact current author Target.Interacting (8a0524454af2b4a84f14718fae97ea76205a191e, blob77324194e1a7537a95502593ecaec7a855dceb9a) asks for some four fermionic Field entries and smears whose ordered vacuum four-point differs from the antisymmetrized sum of the three pair products. The centered same-target source and actual common fit donors preserve the physical Fλ gauge/spin source; the following is the exact free limiting tensor witness relevant to that conjunct, NOT yet actual sectorwise continuum short-distance matching.

## 1. Exact Gaussian calculation, no invoke "composite implies non-Gaussian"

In free 4D Euclidean gauge theory use three independent adjoint colors a=1,2,3, canonically normalized free gauge potential and Majorana gluino, independent from each other. Define the fermionic local color singlet
O_u(x)=Σ_a F^a_{12}(x) u^T λ^a(x)
for a constant complex spinor u. F12 is a purely spatial curvature plane. The free covariance away from contact of F12 in the same plane at points separated on time axis is
<B_i^a B_j^b>=δ_ab b_{ij},
b_{ij}=c_B |t_i−t_j|^-4, c_B=1/π²
in standard unit normalization: free potential covariance δ_muν/(4π²r²), each of −∂_1² and −∂_2² at separation along time gives 1/(2π²r⁴). This gauge-invariant curvature covariance does not depend on longitudinal completion. Other action conventions give a fixed nonzero common c_B.

The free Majorana covariance on the time axis is δ_ab γ_4 C^-1 times a fixed nonzero convention factor sign(t_i−t_j)|t_i−t_j|^-3. Matrix γ_4 C^-1 is symmetric invertible by C^T=−C and Cγ_4 C^-1=−γ_4^T, so there exists u with u^T γ_4 C^-1 u≠0 (otherwise polarization gives zero matrix). Use that same linear combination at all four points. Then <ψ_i^a ψ_j^b>=δ_ab c_{ij}, with c_{ij}=c_F sign(t_i−t_j)|t_i−t_j|^-3, c_F a fixed nonzero complex number. No massful or finite-filter propagator is used. Actual Euclidean/Majorana source orientation and half-normalized free pole merely fix the common nonzero convention factor; contact terms vanish at distinct points. The physical Target strength entries for spatial indices carry no extra time-index factor. A fixed change of spin basis or λ_t=iλ_o is invertible and does not alter existence of a witness.

Let t_1<t_2<t_3<t_4 and label pairings A=12|34, B=13|24, C=14|23. Define B_p=b_ij b_kl, F_q=c_ij c_kl. The oriented fermionic pairing signs are (ε_A,ε_B,ε_C)=(+1,−1,+1). Wick's rule for independent bosonic and fermionic Gaussian measures gives the exact four-point
G4=Σ_{p,q} ε_q B_p F_q d^{c(p,q)}, d=3,
where c(p,q)=2 for identical pairings and 1 for distinct pairings: the color deltas form two disjoint edges when p=q, versus one four-cycle and one free color sum when p≠q. Each two-point G_ij=d b_ij c_ij. Its antisymmetrized pair product Σ_q ε_q G_ij G_kl is precisely the p=q contribution. Therefore the discrepancy is exactly
Δ4= d Σ_q ε_q F_q Σ_{p≠q} B_p.

Take literal four separated times t=(0,1,2,3), same spatial position. Removing common factors c_B²,c_F², we have
(B_A,B_B,B_C)=(1,1/256,1/81),
(F_A,F_B,F_C)=(1,1/64,1/27).
All fermion pair products have the same sign factor since t_i<t_j in each pair. Consequently
Δ4/(d c_B² c_F²)=(1/256+1/81)−(1/64)(1+1/81)+(1/27)(1+1/256)=65/1728,
and Δ4=(65/576)c_B² c_F²≠0 for d=3. Reversing the common ordering consistently gives the same nonzero statement, with global fermionic permutation sign. This is an exact rational witness at distinct Euclidean points. It proves the Fλ composite is non-Wick even in a free constituent theory; it is not by itself evidence of interaction, which is why Target includes its independent no-power bilinear conjunct.

## 2. Smearing and literal Target basis labels

Choose smooth nonnegative bumps of unit integral supported in four sufficiently small disjoint neighborhoods of these points, with strictly ordered Euclidean times. The free kernels are continuous on the product of these separated supports; shrink the neighborhoods so the integrated discrepancy remains within half its nonzero point value. The four-point and pair product smear consistently with product profiles (four-point integration of the pair products factorizes exactly). Thus an actual smooth compactly supported separated test witness exists. No point evaluation of a distribution at coincidence needed.

O_u is a fixed linear combination of the four spin labels Field.strength 1 2 α (indices translated to author's spatial convention). The discrepancy is multilinear in four operator arguments. If every quadruple of actual basis labels with these smears Wick-factorized, every linear combination would also factorize, contradiction. Thus there is at least one basis-label quadruple as required in exact Target.Interacting. At Minkowski boundary, the same nonfactorization follows for standard free Wightman fields by analytic continuation/unique boundary values on the positive-energy tube; in a reconstructed target theory the same inference uses actual analytic reconstruction and boundary uniqueness, not an extra arbitrary Euclidean extension.

## 3. How an actual same-source continuum proof would use this

Suppose the actual renormalized target sector fields have short-distance matching, on these fixed separated scaled smears, to the canonically normalized free composite at leading nonzero multiplicative factor, with the same factor per field in BOTH two- and four-point correlators and errors little-o of the corresponding product factors. This may be expressed after an invertible leading field-coordinate map, taking its inverse to select F12λ_u. The actual fixed hard-two fine forward face at odd root has affine weak-field factor 1/4 relative coarse F; earlier actual marked birth carries that fixed coefficient and the exact spin/contact convention. The physical field-response/right inverse must keep a nonzero component in the chosen F12λ_u direction, with actual fitted Z and same physical vacuum; cannot just replace by an auxiliary coarse clover without source matching. The source contact conversion does not generate additional coincident terms in this witness because the four scaled supports remain separated for every positive scale.

Under this genuine sectorwise matching, dividing each field by its leading normalization and scaling to fixed separated points gives the displayed free Δ4 plus o(1). If scaling all four smears by f_s(x)=f(x/s), field engineering dimension 7/2, the free smeared four-point scales s^(16−14)=s² (both pair product terms have the same s²); multiply by the actual nonzero running factors to compare. The nonzero leading constant therefore forces a non-Wick four-point for sufficiently small physical s in that sector. The almost-every-sector quantifier requires a genuine sectorwise short-distance/identity-leading theorem (or a justified positive disintegration/sector argument), not merely nonzero averaged discrepancy. Neither the actual common finite fit nor the six-bilinear running witness alone supplies this higher physical marked continuum matching.

Conclusion: exact free tensor witness for the SECOND new interaction conjunct is supplied. The first no-power asymptotic of the connected chiral bilinear and the actual sectorwise higher-field normalization/identity coefficient are still separate substantive obligations; no claim of Step22 closure, Lean proof or score.
