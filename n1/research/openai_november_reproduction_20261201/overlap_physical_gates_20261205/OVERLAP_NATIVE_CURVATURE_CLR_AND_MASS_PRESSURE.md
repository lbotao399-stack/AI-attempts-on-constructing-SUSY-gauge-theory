# Native physical overlap: curvature CLR count, pressure derivative, and absolute source law

This bounds the **physical** singular spectrum of D=(1+X(X†X)^−1/2)/2, not the Wilson donor spectrum. Assume the entire original compact gauge support with literal fundamental plaquette cap 1/120, uniform donor gap, spatial periodic and physical temporal AP field. No freezing, no flat-tube assumption, no gauge-field interpolation. The bound supplies an independently spectral reason for the O(N/log N) mass-pressure limitation, plus actual absolute-source low-mode tails; it does not prove a bounded physical mass pressure derivative density.

## 1. Covariant ordered Fourier calculus with a curvature form error

Let T_j be the genuine covariant nearest-neighbor shifts in the adjoint bundle, with AP temporal wrap. Set A=Σ_j[1−(T_j+T_j†)/2]. Its free symbol is a(p)=Σ_j(1−cos p_j). For a smooth spin-matrix-valued symbol f on the Brillouin torus, write f=Σ_{k∈Z⁴} fhat(k)e^{ip k}, and Q(f)=Σ_k fhat(k) T_1^k1···T_4^k4, in this fixed order. All Fourier sums converge in operator norm, with polynomial moments of arbitrary fixed order.

Let F(x) be the sum of ||I−Ad U_p|| of plaquettes incident on x and put V_F(x)=Σ_y(1+d(x,y))^−K F(y), with one fixed K>8. The torus graph distance is used, so the weighted kernel has uniformly bounded row sum. Say E is curvature-bounded if |<u,E v>|≤C||V_F^1/2 u||·||V_F^1/2 v|| (if curvature vanishes, this means E=0). Then
  Q(f)Q(g)−Q(fg),  Q(f)†−Q(f†)
are curvature-bounded with constants from finitely many polynomial Fourier moments. Proof: to reorder a product of finite words, swap neighboring signed unit shifts until ordered and cancel inverse neighbors. Every elementary swap error is a shifted, transported (Ad U_p−I), with AP signs canceling on that contractible plaquette. For a pair of word lengths total l there are at most C l² swaps, and all error endpoints and plaquette positions are separated by at most C l. Each summand obeys a weighted sesquilinear Cauchy–Schwarz bound: F at the shifted location is bounded by C(1+l)^K V_F at either endpoint. Sum over shifts by unitarity and over the Fourier coefficients by absolute polynomial moments. The argument for adjoint reverses the word and reorders. It remains valid on a finite torus even when long words wind; no noncontractible path is replaced by identity.

Such errors stay curvature-bounded after multiplication by scalar/matrix transport kernels with sufficiently many uniform polynomial off-diagonal moments. Indeed V_F(x)≤(1+d(x,y))^K V_F(y) by triangle inequality, and vice versa, so weighted left/right multiplication is bounded by weighted Schur tests. This also explains why an operator-norm O(sup F) is not the estimate used. Further,
   Σ_x V_F(x)^2 ≤ C Σ_x F(x)^2 ≤ C E_W
by discrete Young inequality, bounded plaquette incidence and actual SU(2) identity ||I−U_p||²=2(1−Tr U_p/2), with ||I−Ad U_p||≤2||I−U_p||.

## 2. Transfer of the free physical symbol through the actual gapped donor

Let x(p)=a(p)−1+iΣ γ_j sin p_j be the native free Wilson symbol, so X=Q(x) exactly and h(p)=x†x is scalar strictly positive. Set H=X†X and r_t(p)=(h(p)+t)^−1. By §1,
  (H+t)Q(r_t)−I = (H−Q(h))Q(r_t) + Q(h)Q(r_t)−Q(hr_t)
is curvature-bounded with constant C/(1+t), since all requisite derivatives of r_t obey uniform O((1+t)^−1), also for t→0 by the free donor gap. Multiplying by the **actual** (H+t)^−1 yields (H+t)^−1−Q(r_t) curvature-bounded with constant C/(1+t)^2. Indeed finite range and the actual closed collar gap give uniform exponential weighted kernel bounds of size C/(1+t) for (H+t)^−1 by exponential conjugation: the conjugated H changes by O(η) in norm for a fixed η small against the gap, and applying to columns gives a uniform exponential kernel. This bound also provides all polynomial moments needed above.

Integrate t^−1/2/π to get H^−1/2−Q(h^−1/2) curvature-bounded, and use the product/adjoint rules to conclude that physical D†D=½I+(V+V†)/4 with V=XH^−1/2 differs from Q(d) by a curvature-bounded operator. Here
  d(p)=½[1+(a(p)−1)/sqrt((a(p)−1)^2+Σ sin²p_j)]
is the true scalar free physical squared singular value. This transfer uses neither a massless inverse nor perturbative plaquette amplitudes in a single global tree gauge.

There is fixed c>0 such that d−c a is strictly positive away from p=0 and has positive definite Hessian at zero. Indeed d has only the physical zero: all sin p_j must vanish and a<1; only p=0 qualifies, where d=|p|²/4+O(|p|⁴). By the smooth Morse lemma near zero, d−c a is a sum of squares of four smooth coordinates there. Use a smooth two-element quadratic partition of unity near/away from zero and the ordinary positive square root away to construct five smooth real f_i with d−c a=Σ f_i² globally. The Fourier-error rule transfers each Q(f_i²) to Q(f_i)†Q(f_i) modulo a curvature-bounded operator. Since Q(a)=A exactly, this proves the genuine quadratic-form inequality
  D†D ≥ c A − C V_F.

## 3. Actual CLR count

A is a covariant lattice Laplacian, spin-trivial with unitary color transports and physical AP signs. Its expanding nearest-neighbor heat kernel is dominated in absolute matrix norm by the scalar periodic heat kernel, term-by-term in the path expansion (unitary transport products have norm one). The latter has diagonal ≤C(t^−2+N^−4), by the elementary 4D Fourier sum or independent 1D heat kernels; for short times this is an upper bound as well. Thus e^−t(cA+N^−2) has diagonal norm ≤C t^−2 uniformly for all t>0. The operator-valued heat-kernel CLR theorem on counting measure applies: [Frank, Cwikel's theorem and the CLR inequality, Theorem 3.2 and Lemma 3.4](https://arxiv.org/abs/1206.3325), which does not require positivity preservation. It gives #(cA+N^−2−v<0)≤C Σ_x v(x)^2 for nonnegative scalar v. The finite spin/color fiber factor is absorbed in C. By min-max, choose v=C V_F+2λ²+2N^−2 to put a strict margin for the weak <= threshold. This proves, for every actual admitted gauge field,
  n_U(λ):=Tr 1_[0,λ](|D|) ≤ C(1+V λ^4+E_W(U)),     0≤λ≤1.
The constants are volume-uniform even for arbitrary AP-compensating torons or nonzero topology. The addend E_W is not a donor gap term; it allows actual physical zeros in such fields.

## 4. Mass pressure and true absolute raw-source tails

Let Z_m be the unsquared positive one-copy physical partition at positive m and denote F(m)=log Z_m. Native normality yields |D_m|²=m²+(1−m²)|D|²; the pointwise physical Pf derivative is
  ∂_m log Pf(CD_m) = (m/2) Σ_j (1−λ_j²)/(m²+(1−m²)λ_j²).
Integrating the previous cumulative count by Stieltjes parts gives for m≤1/2
  0≤∂_m log Pf(CD_m) ≤ C[m V+(1+E_W)/m].
There is no arbitrary regulator mass inserted in the physical probability. The root thermal pressure bound at mass zero, positivity/monotonicity of the actual Pf in m, and the uniform pure Wilson upper imply E_phys,m E_W≤CV/β, hence
  0≤F'(m)/V ≤ C[m+1/(mβ)+1/(mV)].
At physical m≈const/N this gives O(N/log N), not a uniform local Re G estimate. It also implies the same diagnostic bound for m Re[(ε²+(1−ε²)|D|²)^−1] with m=ε>0 under the genuine **massless** absolute raw-source law whenever its true E_W bound is available. This does not change the massless source law or infer a signed denominator.

More explicitly let n_r be an actual finite-degree raw ordered source Pfaffian minor (r inserted Grassmann slots, bounded polynomial wedge norm), with positive absolute law Z_|n_r| and thermal pressure lower as in OVERLAP_ACTUAL_ABSOLUTE_ODD_THERMAL_PRESSURE.md. The coefficient bound from unitary skew singular value normal form or compression singular-value interlacing is
    |n_r(U)|≤N^C C^V λ^((k−r)_+/2) on {n_U(λ)≥k}.
It needs no physical inverse, including exact zero modes: |n_r| vanishes if more than r zero slots remain. For a decomposable r-row insertion take an orthonormal basis of its source row span, then the residual dimension-d−r skew compression can discard at most r of the small singular values (equivalently transform to the Pfaffian exterior vector normal form). A finite number of such terms is bounded by the assumed wedge norm. The same argument in the positive physical-m vacuum uses (m+λ)^(k/2) when m+λ≤1.

The deterministic count gives E_W≥c(k−CVλ⁴−C)_+ on this event; keep one half of the Wilson exponent for this cost and integrate the other half with the actual pure gauge thermal upper. Comparing with the actual absolute marked lower, for 0<λ≤1 one obtains
  P_|n_r|,β(n_U(λ)≥k) ≤ exp[CV+O(N³ log β) − (k−r)_+ |log λ|/2 − c β (k−CV λ⁴−C)_+].
Analogous positive vacuum bound uses m+λ for λ in its valid range. This avoids estimating the Wilson donor spectrum instead of physical low modes, and suppresses high multiplicity in the true marked measure. At λ~1/N it still controls only O(V/log N) low slots by the available O(V) pressure comparison, rather than O(V/N); hence it cannot supply the required bounded local Re G or source-relative Pf boundary covariance. Eliminating this remaining extensive entropy cost for low modes would be a new input. No B02 closure.

## 5. The curvature term is sharp even at thermal action scale (pointwise obstruction)

For an actual family of periodic compact link fields choose the smooth line bundle L on the unit 4-torus with c1(L)=dx1∧dx2+dx3∧dx4, embedded as the reducible SU(2) bundle L⊕L^−1. Discretize a fixed constant curvature connection in each plane on a base torus of side ℓ (two unit fluxes). One may use the standard periodic Landau link array with a boundary transition link per plane; all fundamental plaquettes in the two planes are exactly exp(±2πiσ3/ℓ²), and all other plaquettes I. For ℓ large the actual collar is strictly positive and donor gapped. The adjoint bundle is L²⊕C⊕L^−2, viewed equivalently as a determinant-one SU(3) defining-representation connection. Its continuum index has magnitude 8: each charged line contributes ∫c1(L^±2)²/2=4, and the neutral line zero. [Adams, continuum limit of fermionic topological charge on the 4-torus](https://arxiv.org/abs/hep-lat/0009026) gives convergence of the exact native overlap index to this fixed continuum index for Wilson mass parameter 1. Since both sides are integers, exact index on all sufficiently fine base cells is 8 in magnitude. This invocation only uses a fixed smooth continuum connection at increasing ℓ, not the stronger nonuniform high-flux finite-volume theorem.

Tile this genuine base link array k times in each direction, N=kℓ. True physical AP is implemented by working with quasi-periodic fermion functions, keeping the gauge links periodic exactly; translation by ℓ is then an exact unitary commuting with the full donor and its overlap functional calculus, with eigenvalues e^(iθ_j) where θ_j=(2πn_j+πδ_j4)/k. Each of the k⁴ Bloch sectors is the same base cell with scalar boundary twists θ_j. The original donor gap bound applies unchanged for every continuous scalar twist (plaquette commutators and donor norm unaffected). Thus each fiber's integer overlap index persists along a continuous path to no twist, yielding at least eight true physical zero modes per fiber. In particular n_U(0)≥8k⁴. The Wilson energy is exactly 2 k⁴ ℓ⁴ [1−cos(2π/ℓ²)] ∼4π² k⁴. The collar is not merely admissible; all such plaquettes lie in the strict inner positive set for large ℓ.

Choose cofinal k divisible by six with log(kℓ)∼c ℓ⁴ for arbitrary fixed c>0. This respects the prescribed β_N proportional to log N, and E_W∼V/β_N with adjustable proportionality. The uniform physical gap of the donor holds, but the actual physical overlap has n_U(0)≥c V/β_N. For a positive m=μ/N the zeros alone give (∂_m log Pf)/V≥c/(mβ_N) on this true admissible family. Thus the O(1/(mβ)) spectral pressure scale cannot be improved by a deterministic energy and admissibility argument, and the curvature term of the CLR inequality has optimal order in that sense.

These large-index fields are suppressed by the **actual** massive Pf factor m^(n_U(0)/2); at mass zero an actual finite-degree absolute raw source coefficient is identically zero there once its degree is below the index. Index stability extends this statement to small open admitted neighborhoods. Therefore this is a sharp deterministic obstruction, not a claim of an ambient lower bound or a counterexample to a statistical pressure theorem.

### Exact local replay

The free elementary bound may be taken d≥a/16: for a≥1 use d≥1/2 and a≤8; for a≤1 write S=Σ sin²p_j, S≥a and h=(a−1)²+S≤2, so d=S/[2√h(√h+1−a)]≥a/7. Choosing c=1/32 leaves the strictly quadratic zero required above. The exact replay check_OVERLAP_NATIVE_CURVATURE_CLR_AND_MASS_PRESSURE.mjs checks these rational free-symbol ingredients and the actual periodic two-flux plaquette/AP algebra in 737,872 exact assertions; it does not replace the analytic overlap index or CLR theorem.
