# A protected neutral fixed-volume ratio: toron logarithm cancels through order 1/logβ

December 27, 2026. Research-only. Fixed finite actual all-axis AP adjoint-overlap SU2 positive massless gauge integral, trivial center background, Wilson β=4/g² and same stripped action S≥0. Use toron theorem and its leading-prefactor audit, measure_and_chiral 1fd51842e3580d4434ec28a75565c891257b1d13, occupied Words 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 §§1–3, Running witness fc25eb5e0e1942bc56f8295f3e91f6762e24fed1 (21),(26),(27). The result below is about β-independent raw centered sources in that actual fixed finite law. It is not the renormalized continuum coupling witness or a computation of physical spin2 κ.

## 1. Exact raw centered Fierz discrepancy

Use Words Eq.(1)–(3): centered field-order values are the polynomial obtained with auxiliary contact canceling the local C^-1 Gaussian term (i^k factors for k slots). At any invertible massless D, the normalized centered contraction is S=−(D^-1−I)C^-1; it has zero equal-chirality blocks by the half-overlap Ginsparg-Wilson identity and chirality-commuting C. Use raw bilinears M_±=(1/2)X^T C P_± X and A_μ=(1/2)X^T C γ_μγ5 X, with color sums. The four-slot field-order phase i^4=1; individual two-slot phases are kept as in Words. This is not a relation for uncentered raw λ.

At fixed sites x,y, write q=S_+−^{ab}(x,y), r=S_-+^{ab}(x,y), each a 2×2 complex spin block for ordered real adjoint colors a,b. Cross Wick contraction for each color pair is

  K(B,B')=−(1/2) Σ_{αγρσ} B_{αγ} B'_{ρσ} S_{αρ} S_{γσ}.

This is the per-color version of Running (27). With native C=diag(−J,J), J_12=1, B+=CP+, B−=CP−, B_μ=Cγ_μγ5, direct Fierz yields

  K_+−=det q, K_-+=det r,
  Σ_μ K_μμ=−2[det(q+r^T)−det q−det r],
  Σ_μ K_μμ+2(K_+−+K_-+)=2 det(q−r^T).                 (1)

The cross polarization is the determinant's symmetric bilinear polarization, not Hermitian adjoint. This can be checked algebraically by the four Pauli matrices in the native basis; random arbitrary complex q,r independently reproduced the equality including sign and factor 2. No assumption of color-diagonal covariance, parity at each gauge field or complex conjugation was used. Sum (1) over the actual same-color contractions a,b. Full four-field word additionally includes within-insertion singleton means: M means vanish at invertible D (equal-chirality centered propagators zero), axial contributions are Σ_μ <A_μ(x)>_U <A_μ(y)>_U. Thus the symmetrized neutral discrepancy

  F(U)=W(U) ∫_centered [ Σ A_μ(x) A_μ(y)
                       +2(M_+(x)M_-(y)+M_-(x)M_+(y)) ]

is a smooth gauge-invariant source polynomial density, and on invertible configurations equals W Pf times the sum of the quadratic spin discrepancy (1) and axial singleton products. One can smear x,y with any fixed separated profiles; all statements finite sums and preserve the bounds. In the full symmetric ensemble singleton means vanish by the pinned mod-4 charge and signed permutations; the expression does not require discarding fixed-gauge disconnected terms.

For an invertible flat commuting holonomy, diagonalize covariant shifts with commuting color holonomies. Literal Wilson mass-one symbol A_W(p)=B+iΣγ sin p, B=−1+Σ(1−cos p), R=(B²+Σ sin² p)^1/2. Then

  D^-1−1=−i Σγ sin p/(R+B).

This holds in each shifted Fourier/color mode, and hence the full position/color kernel is pure vector Clifford type before multiplying C^-1. Since γ_μ C^-1 symmetric in full spin, r=q^T for every color pair. Every axial one-point spin trace tr(Cγμγ5 γν C^-1)=0. Thus F=0 at every invertible flat tuple. Also dF=0 there, since the two factors in every determinant and in axial singleton products vanish, and Pf,W smooth. All centered source coefficients are polynomials in the literal finite D and fixed contact factors, never a division by a massless Pf; extend F and its first derivative by continuity to singular flat tuples. Invertible flats are dense: massless overlap zero can occur only if a charged color simultaneously cancels all four AP shifts, a closed lower-dimensional locus. This is why the symmetrized M pair matters; an unsymmetrized K_+− may retain a linear deviation. Reflection-symmetric averaged profiles can identify the two means if separately verified, otherwise use (1) exactly as written.

## 2. Stronger uniform fixed-N bound F=O(S), even at central singularities

Near a regular flat point, S comparable to squared normal distance and F and dF vanish on the flat manifold. Compact regular regions away from central points give |F|≤C_N S by Taylor. Around central enhanced points ordinary distance² is not bounded by S because of nonquadratic harmonic curvature. Instead use the actual operator structure.

Let T_μ be the unitary covariant forward shifts including real AP seam; adjoint plaquette holonomy bounds give ||[T_μ^{±1},T_ν^{±1}]||≤C sqrt(S) by transporting the elementary rectangle (adjoint representation Lipschitz near identity). Set B=−1+Σ(1−(T+T†)/2), S_μ=(T−T†)/(2i), Vspin=Σγμ S_μ, A_W=B+i Vspin. Then [B,S_μ],[S_μ,S_ν]=O(sqrt(S)); H²=A_W†A_W=R²+O(sqrt(S)) with R²=B²+Σ S_μ² spin scalar. In central neighborhoods the sign kernel is gapped, so R has a positive lower bound; functional calculus/resolvent gives H^{-2,root}−R^-1=O(sqrt(S)), and [R,B],[R,S_μ],[R^-1,B],[R^-1,S_μ]=O(sqrt(S)). Consequently the literal D=(I+A_W(H²)^−1/2)/2 equals D0=(I+(B+iVspin)R^-1)/2 plus O(sqrt(S)). Here D0 is only an algebraic approximation; no normality of D0 assumed.

At the central flat adjoint point all AP free modes have nonzero momentum and R+B>0 (overlap zero only p=0). This persists as a uniform fixed-N invertible scalar matrix R+B on sufficiently small central charts. D itself has bounded inverse there. Put K=I−iVspin(R+B)^−1. Commutators above, and Vspin²=Σ S_μ²+O(sqrt(S)), give

  (R+B+iVspin)K
   =R+B+Vspin²(R+B)^−1+O(sqrt(S))
   =2R+O(sqrt(S)).

Equivalent orders of R^-1 here differ only O(sqrt(S)). Thus D K=I+O(sqrt(S)), D^-1−I=−i Vspin(R+B)^−1+O(sqrt(S)). All operators other than γ are spin scalar in the displayed leading term. Hence each spin discrepancy q−r^T and axial singleton trace is O(sqrt(S)) in the actual centered covariance on that chart. Formula (1) gives F=O(S), with constants depending on fixed N. Gauging to central trivial adjoint links does not affect these bounds since color transformations commute with spin structures.

Outside all flat neighborhoods S bounded below; source polynomial bounded by compact gauge space and admitted kernel-gap smooth zero extension. Combining these regions proves |F(U)|≤C_N S(U) globally. Then use |F|e^-βS≤C_N β^-1 e^-(β/2)S. The unweighted tree-gauge Wilson integral has the same β^−(9V−3)/2 logβ toron order as the Pf-weighted positive vacuum (same proof with smooth density one). Thus

  | ∫ F e^-βS | / Z_N(β) ≤ C'_N /β.                   (2)

For fixed nondegenerate reflected bilinear profiles choose raw sym M=(M_+M_-+M_-M_+)/2 with nonzero same central free Wick value (positive reflected Gram). Leading log coefficient of its numerator is that center value times the vacuum coefficient, since the center-invariant adjoint source values agree at all 16 enhanced points and other regions are lower logarithmic order. Hence <sym M>→nonzero. The protected dimensionless ratio satisfies

  -Σ <A_μ(x) A_μ(y)> /(4 <sym M>) = 1+O_N(β^-1).      (3)

with those fixed profiles. The common 1/logβ toron contribution cancels, not only the partition normalization. Arbitrary source pairs generally have an uncanceled 1/logβ correction (a holonomy bump is the previous counterexample). Equations (2)–(3) rely on raw centered spin structure and common gauge law. Finite β-dependent reference matrices C_N,G_N or unequal charged/axial multiplicative renormalizations need to be explicitly factored before applying this raw statement; the physical running ratio of Running(23) is not asserted to equal (3) in the continuum.

## 3. A concrete finite-N coefficient test against toron-fixed weak expansion

One can strengthen (2) to existence of the order β^-1 coefficient as an explicit leading-log-saddle Gaussian average, whether or not it is nonzero.

In a central chart use S_*(h), quartic P4 and z_*(h) from the toron prefactor proof. Let Bcall(U) denote the collection of the matrices q−r^T for all relevant colors/sites and axial means. On central charts these are smooth functions of links because D invertible. Bcall=0 on flat. Its reduced function Bred(h)=Bcall(h,z_*(h)) vanishes on all commuting h. In particular d_h Bred(0)=0: directions with only one nonzero holonomy span the h coordinates and are actual commuting tuples.

In maximal-h1 sector put h1=r n, h_j=r u_j n+v_j, h^0=r(n,u_j n). Set r=β^-s with 0<s<1/4, v=w/(sqrtβ r), z=z_*(h)+y/sqrtβ. For fixed s, u,n,w,y, smoothness gives

  sqrtβ Bcall(h,z) → d_h² Bred(0)[(n,u_j n), w] + d_z Bcall(0)[y].      (4)

Indeed Bred(h^0)=0, d_v Bred(h^0)=r d_h² Bred(0)[(n,u_j n),·]+O(r²), and sqrtβ |v|²=O(β^{2s−1/2})→0. Normal variation is first order and coefficients tend to those at zero. Formula (1) and singleton product are homogeneous quadratic in Bcall, so β F density tends to smooth positive vacuum density at zero times an explicit quadratic polynomial P of the right side of (4). The leading log saddle density is exp[−(w^T H4(n,u)w+y^T Hz(0)y)/2] with actual Haar/Pf/collar Jacobian, as independently derived in the prefactor audit. Dominated convergence is legitimate: β|F|≤C βS and on chart βS≍|w|²+|y|² after this substitution, giving Gaussian domination with a polynomial factor. The r<β^-1/4 core and regular remainder contribute only O(β^−p) to β times numerator, negligible compared with β^−p logβ. Therefore

  lim_{β→∞} β <neutral discrepancy> =
      (sum of central sector integrals of P(B_hv[w]+B_z[y]) with leading Gaussian log measure)
      / (sum of the same central sector integrals without P).             (5)

This is a finite explicit derivative/integral expression. Normal y and transverse w Gaussians factor in the leading log chart. Their mixed quadratic contribution integrates to zero by separate sign parity. The normal contribution is the usual central fixed-holonomy Gaussian response; an extra harmonic-valley contribution from B_hv[w] remains to be evaluated. It may vanish or not. This gives a falsifiable finite-N comparison of full gauge averaging against the central fixed-toron weak coefficient, using derivatives of the exact centered overlap at the identity, no gauge Monte Carlo or score. It is not a claimed numerical value. Chart changes must transport derivative and Gaussian covariance jointly. If one identifies the ordinary weak expansion in a different gauge normalization, compare only after this transport.

## 4. What this contributes to a physical higher-order test

The RP light-cone theorem on the original selected e=0 physical low field gives an independent infrared control. For χ=[barφ(h)], with λ±=E±|p| and the same all-polarization current readers, it proves no nonzero λ−=0 measure and

  ∫_{λ−>0} λ+²/λ− dμ_χ <∞.

Thus spectral filters w_ε(p)=λ+²/(λ−+ε) on positive λ− with a chosen compact nonzero energy band increase to a finite moment, uniformly avoiding a spurious massless-shell pole; p=0 is deliberately separated. It supplies an exact continuum infrared reader condition, not a fixed-N estimate of UV loop coefficients.

For every such spectral band B, Ward qJ=d_A ∂barφ gives the exact measured coefficient

  (Σ_{β,dotβ} ||Π(B) Q_{opposite β} J_{βdotββ}(h) Ω||²)
  / (∫_B Σ |D_{βdotβ}(p)|² dμ_χ(p)) = |d_A|²,

whenever denominator nonzero, in the pinned one physical reference normalization. The same expression with a nonnegative bounded spectral weight is exact. To use the inverse moment, divide by Σ|D|² away from zero momentum and weight by w_ε; the numerator and denominator then have the same finite monotone limit. An independently normalized spin2 pair (if the required actual source/domain matching is established) admits its corresponding coefficient from QO versus D reader. This gives a concrete physical test free from unknown vacuum zero-energy weight; phases require a mixed reader rather than norms.

There is no proven transfer of fixed-N (3) or (5) to those physical filters: N-dependent constants can diverge, β~log N is a diagonal not the fixed-N β-first limit, and the raw neutral ratio becomes a nontrivial running coupling after different bilinear source normalizations. To obtain a bridge, one would need uniform controlled finite-N neutral/spectral matched normalization (or subtract (5) with certified continuum remainder), then compare both physical Ward coefficients on the same fixed renormalization scheme through at least o(t²). The two-column chain comparison in overlap_np_rees_moving_source_obstruction_dec26.md gives the independent operator condition. The present results identify a toron-nuisance cancellation for a specific neutral ratio and its explicit finite-N first-coefficient test, while ruling out an infrared massless-pole explanation for the matched physical chiral scalar. Neither proves a higher-loop effect, protection, or flat correction in physical κ.

## 5. Explicit nonzero harmonic axial response at a special finite momentum (not an integrated ratio proof)

The coefficient in (4) need not vanish at the level of the exact propagator. Consider an allowed rectangular shape with three odd extents ≥3 and one even extent. All-axis AP permits p=(π,π,π,p4) with s=sin p4!=0. At the trivial central flat, W=w is scalar, R=sqrt(w²+s²), A0=w+iγ4 s, u=s/(R+w), and K0=D0^-1=1−iuγ4. Choose constant-link perturbations only in directions 1 and 2 with noncommuting adjoint algebra directions. Let a1,a2 denote the linear Hermitian color contributions to S1,S2 (including cos p1=cos p2=−1). Then B1=0 and the scalar linear term of H² vanishes because S1^0=S2^0=0 and S4 has no perturbation. The linear D term is

  D1=i(γ1 a1+γ2 a2)/(2R),

and the second-order spin correction from H² is

  D2^spin=−A0 γ1γ2 [a1,a2]/(4R³).

The remaining D2 terms arise from spin scalar or vector pieces (second-order Wilson terms and scalar H² correction), and cannot generate a three-distinct-gamma term upon sandwich by K0. Since γ1,γ2 anticommute with γ4,

  K0 D1 K0=(1+u²)D1,    A0 K0²=R(1+u²)I.

In the inverse expansion D^-1=K0−K0 D1 K0+(K0 D1 K0 D1 K0−K0 D2 K0)+…, the γ1γ2 term from D1² cancels the spin D2 correction, as required by centered chirality. The remaining axial three-gamma response is exactly

  (D^-1−I)^(2)|_{γ1γ2γ4}
       = i u(1+u²) γ1γ2γ4 [a1,a2]/(4R²) !=0.

This is an axial Clifford spin structure, so multiplying by C^-1 yields a nonzero spin-transposition mismatch. The quadratic constant-link path is sufficient for the harmonic mixed response at the saddle: the S_* minimizing tangent agrees with the tree-fixed constant candidate, and the proof of the explicit quartic P4 equality forces its second-order curvature difference d1 ξ=0; identical holonomy logs then force ξ to be a pure gauge difference, removed in common tree gauge. Thus the harmonic h×v contribution to the spin mismatch in (4) can be genuinely nonzero. However this single Fourier/color component does not prove that its quadratic contribution to the symmetrized gauge-invariant position-space ratio (5) is nonzero after all momentum, color, profile and Gaussian averaging. Nor is this a claim about a continuum loop correction. The full coefficient remains a tractable finite algebraic/Fourier plus Gaussian calculation.

## 6. Direct proof of the Fierz polynomial identity used above

Writing the axial antisymmetric spin matrix in block form Bμ=[[0,bμ],[-bμ^T,0]], its upper-right block bμ=J Gμ, with Gμ=−iσ_k or I for γ4. Pauli completeness yields Σμ (bμ)_{ab}(bμ)_{cd}=2 J_ac J_bd. The two nonzero cross-block Wick terms in K(Bμ,Bμ) give b_{ab} b_{cd} q_{ad} r_{bc}. Thus Σ Kμμ=2 J_ac J_bd q_ad r_bc=−2 J_ac J_db q_ad (r^T)_cb, where J_db=−J_bd. The last contraction is the determinant polarization det(q+r^T)−det q−det r. For B+=−J and B−=J the scalar cross contractions are det q and det r. Therefore the symmetrized discrepancy is 2 det(q−r^T), an exact polynomial identity for arbitrary complex spin blocks, not just the random coefficient checks. This proves the formula in §1 without positing any reflection/inversion symmetry at fixed interacting gauge field.
