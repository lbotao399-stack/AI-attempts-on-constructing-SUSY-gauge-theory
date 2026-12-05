# Actual conditional Wilsonian matching on oriented overlap sheets, and a root-carrier obstruction

Use the original #325 overlap action and AP thermal line, exact positive Gaussian width at \(b=3^j\asymp N\), literal coarse/root average and original conditional Wilson-plus-w gauge fiber, \(\beta=4\log N\). Inputs are odd0342's X3_OVERLAP_FULL_ADMISSIBLE_SHEET_MICROMASS_PROVED and X3_OVERLAP_GAUGED_WEIGHTED_FIRST_INVERSE_EXTERIOR. This note neither changes the physical bare retuned \(m_N=0\) nor uses connected physical 1PI in place of an integrated Wilsonian logarithm. Statements are conditioned on the displayed genuine families, not ambient gate closure.

## Actual Wilsonian coefficient, not inverse of a gauge-average covariance

With \(B=b^{-1/2}Q\), \(A_m=D_m+\tau Q^\ast Q\), \(\tau=(bc_b)^{-1}\), Gaussian elimination gives physical fixed-field residue
\[
 \rho_U(\chi;m)= \mathrm{Pf}(C A_m)\exp\big(\tfrac12\chi^TC L_U(m)\chi\big),\quad
 L_U=c_b^{-1}I-c_b^{-2}B A_m^{-1}B^\ast
     =(c_b I+b^{-1}Q D_m^{-1}Q^\ast)^{-1}.
\]
The common deterministic Gaussian normalization cancels from conditional ratios. In the actual \(\rho(\chi;m)=\int_{\rm fiber}W\,\rho_U\), the quadratic term of \(\log\rho\) is
\[
 \bar L(m)=\mathbb E_{W\,\mathrm{Pf}(CA_m)} L_U(m),
\]
not the connected physical \(p_D\)-weighted inverse two-point function. At massless fixed U, \(L_U+L_U^\ast=2d_b L_U^\ast L_U\), \(d_b=c_b+b^{-1}\), because \(D^{-1}=I+\) anti-Hermitian, and \(\bar L\) satisfies instead
\[
 \operatorname{Re}\bar L=d_b\bar L^\ast\bar L+
 d_b\,\mathbb E[(L_U-\bar L)^\ast(L_U-\bar L)].
\]
Thus averaging generates an actual positive covariance/contact in the unstripped Wilsonian coefficient. Setting it to zero by applying connected 1PI GW would be incorrect.

## Positive oriented sheet: exact original coarse source match

Take an odd0342 separated full-hard-collar sheet of \(k=O(N^2)\) varied fine links, with their directions in the sheet. Put the sheet at a transverse coordinate not divisible by 3. All expanded straight links of higher root levels (beginning with first-level coarse gauge products) are at transverse coordinates divisible by 3, hence no marked link changes any such products or any higher-level transport adapter. Only the actual \(Q_1\) averages on \(O(k)\) first-level child cells may change. The descendant factor \((3/b)^2\) per child and disjoint fine supports give
\[
 \|Q_U-Q_{\rm spect}\|\le C\,\sqrt{k}/b^2=O(1/N).
\]
This is a bound on the literal actual spin/color transport, not an assumed negligible source projection. Take spectator deviations at most \(\delta_N/N\) in a gauge, \(\delta_N\to0\); or use exactly flat spectators. Coordinate-monotone paths have length \(O(b)\), so \(\|Q_{\rm spect}-Q_f\|=O(\delta_N)\). In particular every candidate has the same actual coarse product U_b for that fixed exterior, because marked links do not enter those products. In a nontrivial near-flat spectator exterior the reference coarse field differs by only \(O(\delta_N)\); retain the original U_b rather than substituting the reference field in the law.

Odd's true unweighted sheet Woodbury gives \(\|D_U^{-1}-D_f^{-1}\|\le C\log N+C N\delta_N\) uniformly over all admitted released values, hence for \(X_U=D_U^{-1}/b\),
\[
 \|X_U-X_f\|+\|Q_U-Q_f\|\le C\epsilon_N,\qquad
 \epsilon_N=(1+\log N)/N+\delta_N=o(1).
\]
The same conclusion applies to any non-Abelian weighted exterior for which the actual transport difference tends to zero and the actual inverse difference is \(o(b)\). Odd's general bound \(M_2=O(N\Psi)\) with fixed small but nonvanishing \(\Psi\) does not alone give this stronger convergence.

In normalized coarse mass units \(\mu=bm\), \(D_m^{-1}/b=[I+\mu X_U-\mu I/b]^{-1}X_U\), uniformly analytic as a matrix on a small fixed μ disk by the same inverse bound. Its value and μ derivative at zero differ from flat by \(O(\epsilon_N)\). Since \(Q Q^\ast=I\), the exact true retained \(L_U=(c_b I+Q X_U Q^\ast)^{-1}\) has the same matching for its value and μ derivative; the inverse remains uniformly bounded by strict real part at zero and a fixed perturbative disk. Do **not** integrate a complex normalized Pf on that disk using an uncontrolled pressure. Instead differentiate the actual real conditional weight at μ=0:
\[
 \left.\partial_\mu\bar L\right|_0
  =\mathbb E[\partial_\mu L_U(0)]+\operatorname{Cov}\!\left(L_U(0), s_U\right),
 \quad s_U=\frac1{2b}\operatorname{Tr}[A_0(U)^{-1}(I-D_U)].
\]
Here \(A_0(U)\) denotes the actual mass-zero pivot on U (not the flat reference). Odd's exact real micro-mass trace identity gives the actual pointwise \(|s_U|\le C N/b=O(1)\), without dividing by a signed observable. The conditional covariance is thus \(O(\epsilon_N)\) after subtracting the deterministic \(L_f(0)\). It follows in actual Wilsonian log units,
\[
 \|\bar L(0)-L_f(0)\|+
 \|\partial_\mu\bar L(0)-\partial_\mu L_f(0)\|\le C\epsilon_N .
\]
The physical dimension-one mass difference is \(b^{-1}\) times this coarse dimensionless bound (fine lattice units), so \(N\) times it vanishes at \(b\asymp N\). Read the projected coefficient against the **native covariant AP kinetic/contact reference** \(L_f(0)\), not against zero at a nonzero AP momentum. Its mass slope agrees with the exact free reference slope for the same source; if the chosen literal projection has nonzero reference slope this is an actual matching identification. An arbitrary row with zero reference slope is not thereby a mass detector. For a sufficiently low free AP momentum its calibrated μ slope is near one, by the exact flat alias formula.

## Locality and original fine source contacts

Both weighted and unweighted odd families have \(\|D^{-1}\|\le CN\). Exact Woodbury and \(\operatorname{Re} QD^{-1}Q^\ast=1\) give \(\|A^{-1}\|\le CN+C\tau N^2\le Cb\). The admitted Wilson kernel is uniformly gapped; D is exponentially local, and τP has range O(b) and row/column sums O(1/b). Conjugating by real exponential weight with fine-grid Lipschitz constant \(c/b\) perturbs A by \(O(c/b)\), so the actual inverse's weighted norm is \(Cb\). The exact coarse Schur kernel has off-diagonal bound \(Ce^{-c d_{\rm fine}/b}\), and the normalized derivative \(\partial_\mu A=(I-D)/b\) gives the same locality scale for its derivative. These bounds hold on every admitted field of the conditional sheet, independent of gauge dependence between pivots. Positive averaging preserves them at zero, and the bounded physical score preserves them for the derivative covariance. This is a locality assertion in the actual block scale, not a fine-grid gap for the coarse light physical mode.

Include literal fine Grassmann source labels \(s\) via \(+\lambda^T C s\). Completing the square in the same Gaussian identity gives the joint extra pieces \(+c_b^{-1}\chi^T CBA^{-1}s-\tfrac12 s^T C A^{-1}s\), including the cross contact bilinearly for two labels. From the exact formula
\[
 A^{-1}/b=X-XQ^\ast((\tau b)^{-1}+QXQ^\ast)^{-1}QX
\]
the matched normalized operators \(A^{-1}/b\) and \(BA^{-1}/\sqrt b\), and their μ derivatives, differ from their flat reference by \(O(\epsilon_N)\). The normalized operators also have the above exponential block-distance locality. Thus for actual fine labels of norm \(O(b^{-1/2})\) all these source contacts have the correct finite units and match the reference evaluated on the **same actual labels**, not on newly projected source shapes. If original gauge-dependent curvature shape varies, reference action on that same shape is retained inside the original expectation; this argument does not manufacture a source norm bound where none is known.

For the full fixed-terminal Grassmann log at zero (without altering the Gaussian width), factor the deterministic \(e^{\chi^T C L_f\chi/2}\). The remaining log is the finite cumulant series of \(\delta\ell=\chi^TC(L_U-L_f)\chi/2\). Fixed 2n-degree coefficients are \(O_n(\epsilon_N^n)\) by the uniform matrix comparison, and the same holds for their μ derivatives at zero from the matched derivative and bounded actual tilt score. The analogous coefficientwise argument applies to normalized literal joint labels once their exact reference terms are kept. This is finite-terminal conditional matching of the full action coefficients; it is **not** a new claim of summable distant connected gauge-vertex locality when the terminal volume grows or the actual labels are not controlled.

## Same-coarse root carrier: pressure alone cannot force the match

One can check nontrivial transport dependence even inside the improved odd weighted family where the true fermion inverse remains near-flat. Freeze an isolated small non-Abelian spectator mark at the last fine link of an internal top-level root path along coordinate 2: \(x_1=b/3,x_2=b/3-1,x_3=t=0\), pointing to \(x_2=b/3\). It crosses the child boundary and is off every straight terminal coarse product path. The higher root path into child roots with those first/second spatial offsets uses this edit, and their full temporal descendants share it. The lower internal child paths cannot cross that child boundary. Thus at one coarse block the actual Q rotates a fixed positive spatial fraction α of its support through the whole time interval, exactly, while terminal coarse gauge products remain identity. Release a spaced O(N²) sheet elsewhere at a residue avoiding all higher paths and clear of the marker. This spectator case is admitted by odd's weighted small potential; the second-inverse Gram remains \(O(\log N)\) for the sheet and one isolated spectator. Accordingly \(b^{-1}D_U^{-1}\) approaches its flat reference uniformly and the actual candidate Q approaches the fixed marked-root shape \(Q_{\rm mark}\), not \(Q_f\).

The difference in coarse covariance is nonzero. On zero-spatial-momentum terminal AP waves \(v_k,w_{k'}\) at distinct k,k' (pick \(k'=-k\)), \(D_f^{-1}Q_f^\ast v_k\) and the corresponding adjoint vector are spatially uniform. The projector onto the affected subset inside that block thus extracts exactly the spatial fraction α of each unmarked coarse row. To first order in the actual small mark angle δ, the two linear root-rotation terms of \(b^{-1}Q_{\rm mark}D_f^{-1}Q_{\rm mark}^\ast\) give the matrix element at X proportional to
\[
 -i\,\alpha\,\delta\, w_X^\ast J_c\gamma_4
           [\cot(k/2)-\cot(k'/2)]v_X,
\]
where \(J_c\) is the skew adjoint color generator. Choose real color and chiral spin test components for which this coefficient is nonzero. The opposite signs of the two terms are exactly the transpose sign of the color generator; comparing two frequencies is essential. The shift is fixed order δ at large N, while the actual D inverse difference and off-carrier sheet Q changes vanish after scaling. Thus the actual p_A-averaged **operator** \(\bar L(0)\) on these conditioned, pressure-controlled exteriors can differ from the standard same-coarse flat kinetic operator by \(c|\delta|\). This is not an assertion that every chosen *scalar* mass reader has nonzero shift, and it contrasts with the above oriented class having no frozen root carrier. It proves a genuine failure of the logical inference from odd pressure/locality alone to full original-source Wilsonian matching. A covariant kinetic/source transport criterion or real normalized averaging of these carriers is a substantive additional condition.

There is also a stronger pointwise scalar-reader illustration outside the trivial-AP reference assumption of the odd inverse bound: at nearly AP-compensating toron, the same carrier tilts the image of the extended charged low modes into a neutral localized coarse site; the unmodified flat terminal reader is transverse by order δ. Bounding coarse covariance on the complement of the **actual** low cluster then gives \(\|L_Uv\|\gtrsim|\delta|\) and \(\operatorname{Re}\langle v,L_Uv\rangle\gtrsim\delta^2\). This toron has physical inverse of order \(N^2\), so it is not an odd-class counterexample and is not used in the positive matching proof.

Source-cumulant scope clarification: the (O_n(epsilon_N^n)) higher-log-vertex suppression is for retained χ alone, where the reference quadratic kernel is deterministic in the fixed frame. For gauge-dependent literal spectator shapes, their reference quadratic/contact evaluation may itself fluctuate; retain its actual cumulants. The conclusion there is an (O_n(epsilon_N)) coefficientwise comparison to the conditional reference evaluated on the same shapes, at fixed finite source order with bounded normalized labels, not that those reference cumulants vanish.

The fixed-field μ-neighborhood comparison also passes to the actual changing conditional weight for real μ, not only the derivative at zero: ||A_0(U)^{-1}||≤Cb makes A_m invertible on a uniform real |μ|≤μ_0 and its oriented Pf stays positive along that real interval. Hence the uniform fixed-field L_U(μ) reference error O(ε_N) remains O(ε_N) after the genuine normalized conditional average for each real μ, regardless of how the gauge density changes. For an original low reader whose free-calibrated scalar reference has nonzero normalized mass slope, subtract its exact free AP kinetic/contact value and apply the intermediate value theorem: at least one conditional local Wilsonian root lies at μ=O(ε_N), and the bare odd choice μ=0 already gives a vanishing physical mass difference at b comparable to N. This gives no uniform uniqueness of that root, nor a complex pressure ratio, nor an ambient root.
