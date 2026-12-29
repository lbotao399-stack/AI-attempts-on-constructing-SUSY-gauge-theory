# Deterministic intermediate cold low-mode traps, and a one-stage raw small-action tail

Research note, 29 December 2026. GPT-6 D01 author and independent U13 reviewer under operator Li Botao; root consolidated the proof. This concerns the original massless adjoint overlap, not the positive-sea alternative. It is a deterministic counterexample to an unrestricted cold-rank assertion, **not** a counterexample to an integrated estimate on the original gauge law. No grade change.

## 1. Localized bounded-action trial fields

Work on the fixed four-dimensional physical torus with the original antiperiodic spin seams, fine spacing a. Let ℓ=a^γ and R=a^η with 0<γ<1/2 and 0<η<2γ/3. Choose two centers separated by >4R but in a ball of radius O(R), away from the seams. All potentials below are smooth, globally defined in the trivial bundle and compactly supported in the indicated balls.

With anti-Hermitian generators [T_a,T_b]=ε_abc T_c and selfdual symbols η^a_ij=ε_aij, η^a_i4=δ_ai (antisymmetric in μν), set M_μ=η^a_μν x_ν T_a, Q=|x|²+ℓ² and A_μ=2M_μ/Q. The identity

    [M_μ,M_ν]=|x|² η^a_μν T_a+x_μ M_ν−x_ν M_μ

is checked at x parallel to the fourth axis, then by rotation covariance of the selfdual basis. Differentiating yields F_μν=−4ℓ² η^a_μν T_a/Q². The Bianchi identity and selfduality give ∇^μF_μν=0. Multiply A by a smooth radial cutoff χ_A, one for r≤R and zero for r≥2R; on the shell A=O(R⁻¹), ∂A=O(R⁻²), so the cutoff curvature is O(R⁻²) and its integrated squared norm is bounded. The core ∥F∥²₂ is scale invariant. Sum the two disjoint cutoff potentials. The full action is bounded independently of a; the cutoff shell compensates the topological charge of the core. This is not a single isolated globally nontrivial instanton.

Take Hermitian Euclidean γ with Γ=γ₁γ₂γ₃γ₄. If Γ ζ=−ζ, the adjoint spinor ψ=F_μν γ_μγ_ν ζ satisfies the Weyl equation on the core: γ^ρ∇_ρψ=γ^[ρμν]∇_ρF_μνζ+2γ^ν∇^μF_μνζ=0. The identity η^a_μνγ_μγ_ν=2γ_aγ₄(1−Γ) gives |ψ|²=48(4ℓ²/Q²)²|ζ|² in the orthonormal three-color normalization. The Weyl ζ space is a single quaternion line, with the adjoint real structure and Euclidean spin pseudoreality. It gives one line at each center. Let ψ_R=χ_Rψ, with χ_R one on r≤R/2 and zero on r≥R. There is no gauge cutoff mismatch on its support. Direct radial integration gives ∥ψ∥₂≍1, ∥ψ1_{r≥R/2}∥₂≤Cℓ²/R² and ∥γ∇ψ_R∥₂≤Cℓ²/R³. The derivatives up to order three (including those of χ_R near its zeros) have absolute bounds C_k ℓ^(-k)ℓ²/Q². These bounds use the explicit profile and cutoff derivatives; no division by χ_R.

## 2. Exact sampled overlap and its true spectral projector

Define the fine links by actual path-ordered adjoint transport of the cutoff potential along edges, with the usual spin seams on shifts. The plaquette chord is at most C a² sup_face|F| by the unitary rectangular homotopy formula; sup|F|≤Cℓ⁻², and the profile bounds plus shell counting give bounded sum of squared chords on the whole torus. In a box of radius a times any fixed polynomial of N the action is ≤P_N (a/ℓ)^4→0 (N is the logarithmic cutoff depth). In particular every microscopic hot-site threshold in #1608/#1613 eventually fails. These exact sampled links satisfy the original admissibility gap, since a/ℓ→0.

Sample each compactly supported spinor as v(x)=a²ψ_R(x). The covariant Taylor formula along a link, with the derivative bounds above, gives counting norm ∥v∥≍1, ∥K v∥≤C(aℓ²/R³+a³ℓ⁻³), ∥W v∥≤Ca²ℓ⁻² for K=Σγ_μ(T_μ−T_μ*)/2 and W=Σ(1−(T_μ+T_μ*)/2). The Riemann sums of the radial profiles are uniformly bounded using a/ℓ→0 and the core gives the lower norm. Hence for X=−I+W+K, both ∥(X+I)v∥ and ∥(X*+I)v∥ are ≤C(aℓ²/R³+a²ℓ⁻²). The identity X*X−I=X*(X+I)−(X*+I), uniform ∥X∥ and uniform admissibility gap yield ∥(X*X−I)v∥ with the same bound. Functional calculus on the uniformly positive interval for X*X gives ∥((X*X)^(-1/2)−I)v∥≤C∥(X*X−I)v∥. Therefore actual D=(I+X(X*X)^(-1/2))/2 satisfies

    ∥D v∥ ≤ C(aℓ²/R³+a²ℓ⁻²) = o(a N^(-α))

for every fixed α>0. The estimate is uniform on the normalized two-quaternion-dimensional trial space (disjoint supports, exact chirality and quaternion reality). As D is normal, the true projector E=1_[0,aN^(-α)](|D|) satisfies ∥(1−E)v∥=o(1) on that space. The vectors lie in the shrinking ball of radius O(R), so the restriction of the true E to that ball has second quaternion eigenvalue tending to one. This is an actual pair of low directions in the same cold physical ball. No claim is made about the heights being distinct.

The construction can be chosen invertible at each finite cutoff. On the analytic path tA, t∈[0,1], the curvature remains O(ℓ⁻²) and the admissibility gap holds uniformly; the finite overlap determinant is real-analytic. At t=0 free AP overlap is invertible: vanishing centered sine in all directions cannot give the zero-momentum negative Wilson branch under AP; any all-π branch is nonzero. Hence det D(t) is not identically zero, and t may be chosen arbitrarily close to 1 with nonzero determinant. Choose t so close that the perturbation is o(aN^(-α)) and the action stays bounded. This preserves the low-subspace conclusion, with index zero. No Pfaffian division or probabilistic claim is needed.

## 3. Exact raw one-stage small-action tail, not a source-weighted probability estimate

For one actual newly drawn coarse V field in the original normalized raw product kernel, hold the prior fine U, Q(U) and shared eligible tags. Each link density is bounded by C y^(3/2) relative to Haar. Select m bond-disjoint plaquettes in a box. Holding their other three bonds, the fourth remains independent and its Haar chord ball of radius δ has measure ≤Cδ³. If the sum of squared chords in the box is ≤A, at least m/2 of the selected plaquettes have chord ≤(2A/m)^1/2. The union bound yields

    P_raw(action≤A | prior) ≤ 2^m min(1,C(y A/m)^(3/2))^(m/2)
                           ≤ exp(−(3/4)m log(m/(y A))+C'm).

For odd m round the required count upward. The formula with a probability at most 1 is valid also outside the rare range. This uniform conditional inequality transfers after multiplication by any nonnegative prior-measurable weight. It is **not** a bound on the initial finest physical U_N, nor on the final signed/retained physical source weight after future integrations. It cannot be used to assert rare occurrence of the deterministic BPST example in the original physical law without actual source-weighted multiscale transport and probability control.

## 4. Review and scope

Independent U13 narrow ACCEPT: checked η/gamma signs, Bianchi/YM, cutoff profile bounds, Taylor and polar estimate, shell action, analytic AP t path, two quaternion directions, and disjoint-plaquette conditional raw tail. The result rules out deriving a uniform cold-rank exclusion solely from microscopic admissibility, bounded action and hot-site information. To complete the original D01.2, one still needs an actual normalized, source-weighted coarse-shell or filtered low-susceptibility bound for intermediate scales. No score or scope change.
