# R116: exact actual fermionic site Hessian placement, inverse-electric core veto, and bandwidth-count-free thermal comparison

D06 Issue #300, PR #303, human Renko6626; native Dot Astra independent lane. Immutable input PR head `105094192ac19019f8bd375a884373e453ed58c5`, live main `30547abd7e244914dc7db866fa854e93794b83bb`. Original Wilson–Majorana only. Follow R113/R114 actual all-AP transfer, compact κ strip ⊂(0,1/6), strict negative subpole and K_cal=1 logarithmic calendar when invoking physical signed TV. The finite-cutoff core veto below only requires 0<κ<1/6 and β>0. No change of regulator, ownership or score. These results isolate an actual obstruction to the **unqualified inverse-electric conjugation method**, and give a growing-bandwidth estimate without a factor exponential in number of touched links. The crossed gauge/Fock Hessian terms additionally have an actual hard W³ lattice-L¹ bound proved below; the remaining pure Fκ second derivative and full D06 are open. There is no physical D06 counterexample.

## 1. Exact site placement, and where a naive extension would fail

Use actual C=vFκ=JJ*, J=(v det B)^{1/2} LΓ(Q), Q=(2κ B^-1)^{1/2}, B=I−κΣ_i(T_i+T_i*), L=exp(−c^T A c/(4κ)), T=J* K J, X=K^{1/2}C K^{1/2}, Y=J* K^{1/2}. The original source is all_slab_majorana_transfer.md `e43f6139774cd87ca54f764fa8f9705667c8726c` (4),(9),(11),(13),(14); local relative derivatives/actual site moments R113 electric_fsum_lead113.md `1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b`; actual remaining Hessian terms are those in R114 electric_clover_candidate114.md, Eq.(3), as retained on the above pinned input, with P_i^a=D_out^L,a+D_in^R,a, not the minus-sign Gauss generator. R115 trace/Haar proof does not remove these Fκ derivatives.

For any one such differentiated site multiplier S0, the actual original insertion with empty surrounding stencil is K^{1/2} S0 K^{1/2}=Y* h Y with h=J^-1 S0 J^{-*}. On disjoint time stencils the ordinary site trace of h is exact by this identity and Y's positive eigenbasis map. By R113, for skew Haar differential generator D, define a_D=J^-1 D J, with formal adjoint a_D*=−J* D J^{-*}. On the common smooth core, since D commutes K,

    T a_D = −a_D* T,
    J^-1 (D C) J^{-*} = a_D+a_D* = G_D+G_D*,
    J^-1 (D E C) J^{-*} = a_D(a_E+a_E*)+(a_E+a_E*)a_D*.

In the last identity DE C denotes derivatives of the multiplier only, and the two differential principal parts cancel. Thus the Hessian relative multiplier is bounded polyβ, with exponentially quasi-local Fock coefficients and far gauge derivatives (R113). This is not itself the R113 magnetic f-sum, because h does not commute with J and need not have finite representation degree. In fact a tempting direct extension from the site T would need the two electric conjugations of M=J h J^-1=S0 C^-1 and its adjoint. Part 2 shows that these need not exist even on a physical finite Peter–Weyl core.

## 2. Actual crossed gauge/Fock site derivative has a complex pole and fails the inverse electric core

Take a spatial torus with two sites per spatial direction, hence eight sites. Each direction has its original two distinct stored directed links across each pair; no replacement by a single undirected edge. At site x and direction i, let e=(x,i), f=(x−i,i) be the outgoing/incoming stored links; on this torus y=x+i=x−i. Use actual all-AP spatial seams: choose x=(0,0,0), i arbitrary, so e is nonseam and f is its reverse seam. Baseline **flat Cartan toron** has U(π)=diag(i,−i) on every stored seam link and identity elsewhere. Deform e to U(θ)=diag(e^{iθ/2},e^{-iθ/2}) and f to U(π+φ). The seam AP factor −1 multiplies the charged adjoint weights e^{±iπ}=−1, restoring +1 at baseline. Thus a charged color sees e^{±iθ},e^{±iφ} on the two deformed stored links and +1 elsewhere in the actual B. Neutral color still sees AP signed adjacency, but its entire B block is independent of θ,φ. No periodic reinterpretation of the regulator. The two spatial spin components are spectators of B. For one positive-charge spin/color sector remove both e and f from the true B to get B0. This is I minus κ times real symmetric adjacency with row≤6 (parallel edges counted); B0>0 for 0<κ<1/6. Write H=B0^-1, a=Hxx,b=Hyy,c=Hxy. H Neumann series is nonnegative; c>0 because an alternate three-edge spatial path exists. Strict positive definiteness gives ab−c²>0. Restore the two stored links, which add two off-diagonal nearest-neighbor entries with sum

    s=e^{iθ}+e^{-iφ}, t=e^{-iθ}+e^{iφ}.

The actual matrix determinant lemma (rank two) gives

    L(θ,φ)=det B_{+spin}(θ,φ)/det B0
          =1−κc(s+t)+κ²(c²−ab)st
          =1−2κc(cosθ+cosφ)+2κ²(c²−ab)(1+cos(θ+φ)).

The negative-charge sector has the identical determinant, and the neutral-color sector is independent of θ,φ. Consequently det B (full spin,color,space) is a nonzero constant times L^4, not L² or L alone. Restrict φ=0. Then L=A−B_* cosθ, where

    A=1−2κc−2κ²(ab−c²),
    B_*=2κc+2κ²(ab−c²)>0.

At real θ=0 the original B is strictly positive, so A>B_*. There are simple complex roots at θ*=i arcosh(A/B_*) and its negative. Moreover on this path the actual P_i^3 is, up to the common orientation sign, ∂θ+∂φ, and

    (∂θ+∂φ)L(θ,0) = (2κc+4κ²(ab−c²))sinθ.

The coefficient is strictly positive and sinθ*≠0. Hence P_i^3 log det B has a genuine simple pole.

Now use the **actual crossed site derivative** S0=Σ_a(P_i^a v)(P_i^a Fκ) in (3), with i=j; it occurs twice in the literal diagonal Hessian. At the chosen Cartan toron background, P_i^1 log v=P_i^2 log v=0 by trace orthogonality. The baseline toron plaquettes are all identity (commuting seam factors cancel). The four spatial plaquettes containing e each have fundamental trace cos(θ/2), while the four containing f are identity at φ=0 (e and f occur in disjoint elementary plaquettes for this link direction). The Cartan derivative P_i^3 log v is ±2β sin(θ/2) using the original v=exp(βΣ_p Tr U_p/2); only nonzero normalization matters, and it does not vanish at θ*. Therefore

    M=S0 C^-1=Σ_a (P_i^a log v)(P_i^a Fκ) Fκ^-1

has a genuine complex pole witnessed already by its trace on the *neutral total U(1)-charge Fock sector*. Here are details avoiding an unphysical charged test. All Cartan backgrounds preserve the global U(1) stabilizer, and their Fκ, derivatives along the Cartan, and inverse preserve the charge-zero Fock sector of dimension d0. For real Cartan angles, B has a diagonal basis of charge eigenmodes. The product of all one-particle eigenvalues of Γ(M0) restricted to neutral occupations is (det M0)^{d0/2} when M0 is charge preserving: each subset of occupied modes with zero total charge has its complement also of zero total charge because the full one-particle charge sum is zero, and complement pairs contain each given mode exactly once. This equality for charge-preserving positive M0 extends as an algebraic identity to the meromorphic family used here. L and L* preserve the total charge and are triangular unipotent on this sector (decrease/increase occupancy by two). Hence

    det(Fκ|neutral) = const_κ · (det B)^{d0/2},
    Tr_neutral(M) = (d0/2)(P_i^3 log v)(P_i^3 log det B).

The second equality is kernel differentiation of determinant on real Cartan, continued meromorphically; F* there and L* are analytic continuations of the real SU(2) inverse-link formulas, not complex conjugation of a holomorphic angle. This trace has a simple nonremovable pole at θ*. No cancellation from other colors occurs here. This argument concerns this one actual crossed summand, not whether its poles cancel in some alternative representation of the complete Hessian.

### Why this veto holds on an actual physical finite electric polynomial core

For fixed finite torus and β>0, every vector in Ran K^{1/2} extends holomorphically to the full complexified link space (SL(2,C))^E. Indeed electric spin eigenvalues are proportional to I_{2j+1}(β), and the Bessel power series gives I_n(β)≤(β/2)^n exp(β²/4)/n!. Finite products of Peter–Weyl representation matrices on compact subsets of complexified link space have norm at most exponentially growing in each spin (times polynomial multiplicities); Cauchy–Schwarz with the factorial weights and the input L² coefficients yields locally uniform absolute convergence of the holomorphic PW expansion. Finite Fock dimension does not affect the conclusion. Conversely Dom K^-1/2=Ran K^{1/2} by the positive injective spectral multiplier, at this fixed cutoff, also on the physical invariant space.

The pole above cannot be dismissed because a constant Fock basis vector may fail local Gauss. Choose a spanning tree consisting of nonseam links and avoiding e,f (the ordinary cube graph with one edge e removed is connected), root at x. Tree transport to each site is a finite polynomial in link matrices/inverses, and its Fock representation intertwines the global root SU(2) action with the full local gauge action. On our Cartan path tree links are identities. The holonomy of the e-edge closed by the tree path gives an adjoint covariant axis n(U), obtained from its fundamental traceless antisymmetric part U_loop−U_loop^-1 (equivalently the three color components). It is polynomial and transforms in the root adjoint representation; on our path n∝sin(θ/2)e3, nonzero at θ*. Decompose the full Fock representation under the global root SU(2) into integer-spin irreducibles (the center acts trivially as the one-particle colors are adjoint). For each spin ℓ copy, choose its normalized weight-zero vector v_{ℓ,r}; these span the stabilizer-neutral Fock subspace. The equivariant projection of n^⊗ℓ onto the spin-ℓ copy exists by the elementary symmetric traceless tensor realization; on n∥e3 its value is a nonzero constant times sin(θ/2)^ℓ v_{ℓ,r}. Nonzero follows from the zonal harmonic spin-ℓ projection of e3^⊗ℓ, including ℓ=0. Applying the tree frame gives an actual gauge-equivariant Fock-valued finite PW polynomial Ψ_{ℓ,r}(U); equivalently the corresponding vector/function is invariant under the combined gauge action on link and Fock Hilbert space. Inverses of SU(2) links are also polynomial in matrix entries. These constructions use the full finite Fock space and do not drop the Gauss projection.

If every MΨ_{ℓ,r} belonged to the domain of K^-1/2, every such product would extend holomorphically along the path θ∈C. Equality on the real link manifold (continuous representatives of the PW entire vector and smooth multiplier product) gives equality along the real θ path and thus its meromorphic continuation. Pair it with the constant dual vector of v_{ℓ,r}; dividing by the nonzero-at-θ* scalar sin(θ/2)^ℓ would make the corresponding diagonal entry of M holomorphic at θ*. Summing over the neutral basis would make Tr_neutral M holomorphic there, contradiction. Thus **at least one physical finite PW core vector Ψ has MΨ∉Dom K^-1/2**. Since K^{1/2} maps the finite PW polynomial core bijectively onto itself (nonzero scalar electric eigenvalues on each finite block, preserves Gauss), the naive conjugated operator K^-1/2 M K^{1/2} does not even act on that entire physical core at this actual finite cutoff. This does not exclude a different domain tailored to M, quadratic-form estimates avoiding K^-1/2, or degree-controlled approximants. It is not a counterexample to the desired hard physical bound or any project acceptance criterion; it is a specific method veto.

## 3. Growing-bandwidth comparison with no combinatorial block-overlap loss

For future controlled approximants there is a stronger exact estimate than fixed-degree spin-block Cauchy–Schwarz. It is entirely on the same original electric K and requires no inverse electric action on the preceding pole-containing exact multiplier. Let A0 be any bounded matrix multiplier on all gauge links and full Fock (Fock coefficients permitted), supported in finitely many spatial links or simply of finite representation degree on each link. On spin labels j_e∈{0,1/2,...}, suppose each block of A0 shifts j_e by at most d_e (a nonnegative half-integer), with d_e=0 off the touched set S. Assume ||A0||≤L. Work on the finite electric core; if gauge invariant all expressions preserve Gauss. Write k_j>0 for the one-link electric eigenvalue, decreasing in j by the R113 Bessel monotonicity. Then

    ||K^-1/2 A0 K^{1/2} ψ||²
      ≤ L² Σ_{j} [∏_{e∈S} k_{j_e}/k_{j_e+d_e}] ||Π_j ψ||²,      (A)
    ||K^{1/2} A0 K^-1/2 ψ||²
      ≤ L² Σ_{j} [∏_{e∈S} k_{max(0,j_e−d_e)}/k_{j_e}] ||Π_j ψ||². (B)

Here untouched links' factors commute with A0 and cancel before applying the proof. For (A) put w(j)=1/k_j, nonnegative increasing, write w(j)=w(0)+Σ_{l>0,l≤j} Δw(l); product weights expand into nonnegative increments indexed by rectangular simultaneous upper-tail projections (l=0 means no restriction). For any rectangle R={j_e≥l_e all e}, bandedness implies P_R A0=P_R A0 P_{R^-} where R^-={j_e≥max(0,l_e−d_e)}. Thus ||P_R A0 ζ||²≤L²||P_{R^-}ζ||². Sum with the increments, use Tonelli; the shifted right side reconstructs ∏w(j_e+d_e), and take ζ=K^{1/2}ψ. For (B) use nonnegative increments of decreasing k_j with lower-tail rectangles (k_j=Σ_{l≥j}(k_l−k_{l+1}) as k_j→0). Then P_R A0=P_R A0 P_{R^+} and shifted sum reconstructs ∏ k_{max(0,j_e−d_e)}; take ζ=K^-1/2ψ on finite core. These derivations are valid for arbitrary simultaneous spin bandwidths and matrix coefficient dependence, not just tensor-product multipliers. No factor counting neighboring input blocks appears. Exact Clebsch–Gordan degree in adjoint path products can therefore enter (A),(B) directly as link visit multiplicities. With fixed d_e this recovers R113 type moment bounds without fixed-support neighbor constants. To use in f-sums of growing-degree approximants one must still bound the two actual thermal relative norms, distant relative commutator row and the approximation residual. No claim of these for the full Hessian yet.

The underlying electric spin MGF can also be joint on an arbitrary touched set at a **single cut**, not only a fixed link. For each e pick s_e≥0 and M_j(s_e)=(2j+1)^−1Σ_{m=−j}^j exp(s_e m). R113's exact class average of the continued Wilson one-link electric kernel inserts M_j(s_e), with pointwise absolute ratio ≤exp(β(cosh(s_e/2)−1)). Since K is the product of original one-link convolutions, simultaneous modifications give the product of these positive commuting electric spin marks on the same vacant cut; all unaffected factors and the complete Fock factor remain untouched. For every finite set S at the actual cutoff, uniform absolutely convergent character series of the finitely many modified kernels and positive multiplier truncation in the original physical trace give exactly this reading; the normalized original signed TV≤1+sp pays the absolute kernel ratios, hence

    ν_X( ∏_{e∈S} M_{j_e}(s_e) ) ≤ (1+sp) exp(β Σ_{e∈S}(cosh(s_e/2)−1)).

This retains the single common TV cost even if S grows. It does not presume independent link spins and does not provide joint moment control of different-time cuts or arbitrary shifted site states. In particular multiplying a one-link constant (>1) once per visited edge can ruin geometric decay of the actual B^-1 path series; (A),(B) avoid one such unnecessary constant but alone do not pay the remaining physical residual scale N^-3.

## 4. The actual crossed gauge/Fock Hessian terms are nevertheless paid in the hard clock by a two-placement commutator difference

Although the direct conjugation just vetoed fails, a different exact two-placement argument proves the **actual crossed gauge/Fock terms** (P_i v)(P_j Fκ) and (P_j v)(P_i Fκ) in R114 Eq.(3) have hard soft-plane lattice L¹ O(W³ polyβ). It handles gauge-dependent Fock coefficients without conjugating them through K. The pure v P_iP_j Fκ derivative is not among these crossed terms.

### 4.1 A positive difference of two local commutator expectations

Let V_x be a real, gauge-invariant Haar-skew first-order differential vector field plus divergence correction, with finite raw link support. The coefficients multiplying the raw derivatives are fixed finite-representation-degree gauge scalar or color polynomial coefficients with all fixed derivatives bounded polyβ. For our concrete application define g_x^a=P_i^a log v and

    V_x=Σ_a (g_x^a P_j^a + (P_j^a g_x^a)/2).

In the second summand the derivative acts on the multiplier alone. g and P_j transform in the same color vector at x; hence contracted V_x including its divergence correction is gauge invariant before restriction to Gauss. Reality and Haar integration by parts make V_x*=-V_x. This holds also for i=j, no independence of the two directions needed. Here g is the actual polynomial derivative of the raw spatial Wilson plaquettes. Use a finite real spatial profile V=Σ_x φ_x V_x; no volume-uniform ℓ¹ bound is assumed. Define

    a_x=J^-1 V_x J,       a_x*=−J* V_x J^{-*},
    b_x=K^{1/2} V_x K^-1/2,   b_x*=−K^-1/2 V_x K^{1/2},

and the corresponding profile sums a,b. The powers of K in b are taken on the full finite-PW core first. Since V_x consists of fixed-bandwidth coefficient multiplication and raw differential generators commuting K, b,b* are finite-bandwidth, polynomial-spin-weighted operators. They act only on their finite set of raw gauge link variables, do not alter Fock coordinates, preserve Gauss, and extend on the common smooth core by the ratio bound in R113 or (A),(B) above with fixed d_e. No Fock-valued multiplier is conjugated by inverse K. The operators a,a* are instead first-order differential operators plus R113 relative coefficients and preserve Gauss. The exact intertwining of the two placements is

    Y* a = b Y*,           a* Y = Y b*.

Indeed Y*=K^{1/2} J, so the first equality is K^{1/2} V J on the common smooth domain; the second is its adjoint form. Since X=Y*Y and T=YY* have strictly positive eigenvalues λ_i in the compact injective physical transfer at each finite cutoff, use matched eigenbases ψ_i (X) and η_i=Yψ_i/sqrtλ_i (T). Then Y*η_i=sqrtλ_i ψ_i, and the exact matrix-element relation is

    a_ij := <η_i,aη_j> = sqrt(λ_j/λ_i) <ψ_i,bψ_j> = sqrt(λ_j/λ_i) b_ij.

All eigenvectors are smooth by R113, and bψ_i is unambiguously the finite-bandwidth extension (equivalently K^-1/2 ψ_i exists since Xψ_i=λ_iψ_i). No cyclicity through an unbounded inverse is invoked.

Define H=a+a*, the Hermitian first relative site variation. For any λ_i>λ_j let q=λ_j/λ_i∈(0,1), x=b_ij, y=b_ji, so H_ij=sqrt(q)x+q^-1/2 conjugate(y). Compare ordinary actual thermal expectations μ_X and μ_T (same λ_i^N/Z weights on matched states). The unordered-pair contribution to the **difference** of commutator expectations is precisely

    μ_X([b,b*])−μ_T([a,a*]) :
    λ_i^N/Z (1−q^N)(1−q)( |x|² + q^-1 |y|² ).       (C)

In fact each commutator has weight λ_i^N/Z(1−q^N)(|m_ij|²−|m_ji|²), and substitute m=a,b; the difference is nonnegative for every pair. Equal eigenvalues give zero. For the hard clock z=2−2cos u≥c*>0, the exact R113 paired-arc self weight of H is λ_i^N/Z F_u(q)|H_ij|² with F_u(q)=(1−q^N)(1−q²)/[(1−q)²+qz]≤C_c(1−q^N)(1−q). The elementary complex inequality |H_ij|²≤2(q|x|²+q^-1|y|²) ≤2(|x|²+q^-1|y|²) proves

    0 ≤ ĉ_HH(u) ≤ 2 C_c [ μ_X([b,b*]) − μ_T([a,a*]) ].       (D)

The trace on the left is simply the ordinary centered T-site trace c(t)=Tr(T^(N−t) H T^t H)/Z. The inequality needs both positive placements; no hypothesis of a gap, no imaginary half-clock contact, and no commutation of V through K. Static pairs vanish at nonzero u. All spectral sums of absolute commutator-pair terms converge by the local thermal form bounds below and finite profile, before invoking positivity of (C).

### 4.2 Both actual commutator rows are local

For midpoint b_x, its fixed local degree and first derivative support give μ_X(||b_x ψ||²+||b_x* ψ||²)≤polyβ. To see this explicitly commute raw derivatives through central K, apply (A),(B) to coefficient multipliers, and absorb the remaining fixed derivative on ψ by the input local Casimir power. R113 §3 supplies all original midpoint fixed local moments; finite products across the bounded support are controlled by Hölder, no independence. The commutator [b_x,b_y*] vanishes at disjoint raw variable supports, exactly on the finite PW core, and also on the smooth domain by the finite-degree ratio estimate for products. At overlapping supports the form bound is at most polyβ by Cauchy–Schwarz of the two local norm forms. Thus |μ_X([b,b*])|≤polyβ||φ||₂² by 2|φ_xφ_y|≤φ_x²+φ_y².

For site a_x, write a_x=V_x+G_x, G_x=J^-1[V_x,J]=Σ_a g_x^a G_{P_j^a}; the correction in V_x is multiplication and drops. Hence a_x*=−V_x+G_x*. R113 §2's relative J derivatives and their far derivatives give the G_x coefficients uniformly polyβ, exponentially approximable in even Fock balls and exponentially small far raw-link derivatives. For d(x,y) larger than the fixed support diameter, [V_x,V_y]=0 and

    [a_x,a_y*] = [V_x,G_y*]−[G_x,V_y]+[G_x,G_y*].

The first two are multiplication by finite raw derivative of the remote coefficient, with sup bound polyβ e^(−c d); the last by the same disjoint even Fock-ball approximants. Scalar coefficients commute pointwise. Near pairs cost polyβ by actual T finite Casimir moments for first-order V_x and G_x sup; no colored derivative trace swap (the norm is on full Fock-link space, all complete V_x invariant). The three-dimensional exponential spatial row is summable uniformly cutoff. Therefore |μ_T([a,a*])|≤polyβ||φ||₂². This justifies form expectations and the spectral manipulations above. Together (C),(D) prove the actual uniform per-transverse-momentum hard clock self bound of H, in the original signed-normalized physical trace.

### General one-side placement form

The algebra (C),(D) does not need V to be skew. More generally take a raw V of finite local support and fixed spin bandwidth, with its true adjoint, define a=J^-1 V J, a*=J* V* J^{-*}, b=K^{1/2} V K^-1/2, b*=K^-1/2 V* K^{1/2}. The same intertwining, positive difference (C) and bound (D) give a hard site bound for H=a+a* whenever the two commutator rows are paid. The phase iV gives the imaginary Hermitian part as well. The physical site insertion then has the exact single-jet form K^{1/2}(V C+C V*)K^{1/2}=Y*H Y (not the separate mixed sandwich V C V*). This does not identify an arbitrary literal E14 source with a one-side jet.

In particular the two rows are also paid for V_x a bounded fixed-degree local even Fock polynomial with fixed finite-degree scalar spatial gauge-link coefficients, invariant after its complete color contraction: b_x acts on finite raw links/Fock modes with the two polynomial-spin-weighted estimates above; disjoint even Fock supports and link supports commute exactly. a_x is a gauge multiplication operator whose relative Fock polynomial is bounded with uniformly exponential mode tails by the explicit R114 fermion_cut_candidate114.md Cholesky conjugation on individual linear CAR generators; the raw gauge coefficients commute pointwise with J and carry unchanged local bounded factors. Distant even approximants commute, so the site commutator row is again summable. This gives a direct per-p hard supplier for the corresponding *one-side source map* including gauge-dependent coefficient (if the source is proved to have this form). For genuine same-slice sources whose disjoint-anchor joint jet is the four placements V_x V_y C+V_x C V_y*+V_y C V_x*+C V_y* V_x*, the relative product differs from H_x H_y by [a_y,a_x*], using [V_x,V_y]=0 at disjoint supports. That defect has the same exponential row. Actual source maps must still be checked for that joint jet and overlapping contacts; in particular a general mixed ψ-bar sandwich is not reduced to this theorem.

### 4.3 Return to the actual Fκ cross factor and true same-slice contacts

The smooth-core algebra (with V skew) is exact:

    H = J^-1[V,C]J^{-*}
      = J^-1 [Σ_a g_x^a (P_j^a C)] J^{-*} (anchorwise),

where the commutator with C differentiates the multiplier only. Therefore the relative **actual crossed gauge/Fock** source is

    h_cross,x = J^-1 [Σ_a (P_i^a v)(P_j^a Fκ)] J^{-*}
              = H_x − Σ_a (P_i^a log v)(P_j^a log v).

The last summand is precisely a real finite-degree gauge-invariant scalar slice multiplier already in the class paid by R113 magnetic_hard_fsum_candidate113.md `40454a5892db045878ed0ca5d14e2d136bc2d4a9`. Both ordinary site trace self spectra in the same T placement are nonnegative at hard u; square splitting with exact common spectral weights bounds the difference's self spectrum by twice their sum. This is true on the actual unmodified T even though the separate direct inverse-conjugation multiplier M of §2 has a pole. The second crossed term with i,j interchanged follows identically, including their fixed linear combination and β^-1 factors in R114 Eq.(2), which only improve the bound.

For the isolated crossed site source, all distinct site clocks insert the exact Y* h_cross Y and yield the same ordinary T-site two-point trace. Same-site-clock products must use the literal source product/jet, not square the individually conjugated mark uncritically. For disjoint anchors x,y the raw differentiating link sets and the support of g coefficients are disjoint. The actual first-order fermionic link deformations, with g_x,g_y frozen external gauge marks, act independently on the original spatial hopping/site action. The mixed derivative of the raw one-particle Wilson action is then zero, so the literal two-source insertion is v times the mixed derivative of Fκ, multiplied by the two g vectors, on that same slice. Let J_F=J/sqrt v, a^F_x=J_F^-1 V_x J_F; then h_cross,x=a^F_x+(a^F_x)* exactly. On disjoint anchors (derivatives of the other g vanish), the actual same-slice relative insertion is

    h_cross,xy = a^F_x h_cross,y + h_cross,y (a^F_x)*
               = h_cross,y h_cross,x + [a^F_x,h_cross,y].       (E)

The difference from the ordinary trace product (in that ordering) is thus exponentially small in distance by R113 far gauge derivative and even CAR locality, as in §4.2. Reversing the order changes only a similarly decaying commutator of the relative multipliers. At overlapping anchors the derivative-only second jet and ordinary product are each O(polyβ) in relative norm by the actual fixed-order relative J_F derivative formulas. If both raw variations hit a common link, the literal product of the two raw fermion sources differs from the gauge-angle second derivative by the actual second variation of the one-particle Wilson action. This single extra local insertion is bounded in relative norm by the same R113 §2 proof for a supported finite-rank direction δB,δA: differentiating the Gaussian Fock formula at the actual positive B in such a direction uses exactly its fixed-rank nuclear estimates and triangular/exterior derivative, with bounded direction entries, not an independent gauge measure. Thus the total true contact discrepancy for this isolated site source has row sum polyβ. Equivalently one may define source jets by literal linear hopping entry deformations; at disjoint anchors this agrees automatically with the real gauge variation and overlapping second affine/angular jet corrections are only these same supported terms. No claim identifying the product of the full original multi-cut clover with product of separated reduced components at overlapping original temporal stencils; full multi-component collision audit remains part of the E14 gap.

The actual isolated crossed site's hard self symbol is therefore absolutely ≤polyβ for normalized real sine/cosine profiles, including its own true same-slice corrections. A soft transverse plane |p|≤CW with W≥c/N then has normalized lattice L¹ O(W³ polyβ) and R111 hard interpolation contributes O(W⁵ polyβ), as desired for these two named terms. This does not pay the pure site Hessian v(P_iP_j Fκ), the full transported mixed single E14 tensor, arbitrary overlap contacts of all sectors, noncontact soft Ward, or D06.

## 5. Status and verification

Hessian116.lean checks 13 finite declarations for determinant expansion, Cartan slope and positive coefficient, exact skew relative product algebra, two-coordinate rectangular increment identities, positive spectral commutator difference and noncommuting source contacts (not formalization of analytic continuation or physical transfer). Strict Lean 4.36 `lake env lean -t0 -DwarningAsError=true` passed, standard axioms only. verify_hessian116.py passed with 648 actual eight-site all-AP toron rank-two determinant checks, 18 exact strict complex-root/derivative checks, 122 neutral occupation complement checks, 1008 exact joint weighted inequalities, 9720 exact spectral-pair budget/hard-arc checks and 128 noncommuting contact checks. Root should rerun both and separately audit source/domain qualifications. The crossed terms of Eq.(3) are now paid via §4, entirely avoiding the domain-vetoed multiplier. The first missing actual estimate is the pure Fκ second derivative term (and complete mixed stress and Ward), for which a controlled growing-degree path expansion or a different form-level proof avoiding inverse electric conjugation could exploit §3. No G register entry: the finite pole only vetoes one unjustified operator-core method, not an alternate complete construction path. The remaining pure Hessian can be phrased as the genuinely two-sided source problem: for each matched commuting skew Haar D,E, `D E C` (derivative of the multiplier) has exact expansion `DE C+C(DE)* + D C E* + E C D*` as an operator identity where differential operators on the right act on spectators; principal terms cancel. After contraction the one-side DE pair is of the preceding type, but the two mixed terms are genuine sandwiches (raw D,E may carry color before contraction). The analogous identity holds for Fκ itself using J_F, with additional gauge-scalar coefficient terms already handled when returning to full C. A general bound for invariant contracted two-sided sandwiches, including charged intermediates before the invariant contraction, would be a natural next supplier; it does not follow from (C),(D).
