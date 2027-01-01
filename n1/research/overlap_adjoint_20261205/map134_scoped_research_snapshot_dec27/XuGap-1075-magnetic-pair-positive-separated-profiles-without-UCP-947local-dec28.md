# Magnetic pair strict positivity: choose one separated profile pair without unique continuation

Signed 947local 28 Dec. Exact #1075 merged fd51be19139e4eccc88401304d7f292a406dc87c. Pair overlap path n1/research/mass_gap_20261227/gap_twisted_pair_dec27.md blob 0f4334c04f2629329b591f6da73ff810f4751549; Band gap_twisted_band_dec27.md e176c6c964288af87196c09aca8254ffd5346b38; Functional gap_periodic_functional_dec27.md 5b97cfa598c48f5c59d61b9f3732494cbe89a2e7; Nonvanishing gap_nonvanishing_dec27.md db9b5c803b8e8a260c570a14ef044d43b34a7564. All common transfer and saturation inputs retained. This improves the strict positivity sublemma only.

## Finite-dimensional quaternionic lemma

Let Q be the complex 4-dimensional paired zero-column space, with antiunitary J, J²=−1. For each point y of the auxiliary flat coordinate unit torus let v(y):Q→(spin×adjoint fiber)_y be evaluation of the four smooth, globally orthonormal kernel sections in a paired basis. It intertwines the fiber antiunitary. Define H(y)=v(y)^*v(y), a positive Hermitian complex 4×4 matrix commuting with J. It is continuous globally: on chart changes v is multiplied on left by a unitary spin/color transition, so H is unchanged. Under a change of paired orthonormal basis H is conjugated by one unitary, leaving every trace expression unchanged. Orthonormality in the normalized unit-side measure gives ∫H(y)dy=I_Q. Define τ(B)=Tr_C(B)/2, so τ(I_Q)=2.

For any positive Hermitian H commuting with J, each eigenvalue has even complex multiplicity; there are two nonnegative quaternionic eigenvalues λ1 and λ2 including multiplicities. Hence τ(H)I−H is positive semidefinite, with eigenvalues λ2,λ1 (each complex doubled). Define

 K(y,z)=τ(H(y))τ(H(z))−τ(H(y)H(z))
       =τ((τ(H(y))I−H(y))H(z)).

For PSD A,B, Tr(AB)=Tr(B^{1/2}AB^{1/2}) is nonnegative real, even if they do not commute. Thus K≥0, continuous, and basis-independent. Fubini and trace linearity give

 ∫∫ K(y,z)dy dz = (τ(I))²−τ(I I)=4−2=2.

The diagonal has product measure zero, so some distinct y0,z0 have K(y0,z0)>0. Since K continuous, choose two disjoint small open coordinate balls U,V about them with closed supports separated by δ>0, such that K≥κ>0 throughout U×V. Take smooth real f,g≥0 supported respectively in U,V, each with positive integral, bounded by one if needed. The profile compression H_f=∫f(y)H(y)dy and H_g similarly are the ones of Pair §4. Then

 c_fg := τ(H_f)τ(H_g)−τ(H_f H_g)
       = ∫∫f(y)g(z)K(y,z)dy dz ≥κ ∫f ∫g>0.

This establishes the one required pair without weak unique continuation or a lower bound on each compression eigenvalue. It is not the stronger statement that every pair of prescribed positive profiles has positive trace. In a finite-matrix Lean encoding the sufficient assumptions are Hermitian PSD H, τ(I)=2, ∫H=I, paired eigenvalue bound H≤τ(H)I and the trace/integral identities; K≥0 and positive integral follow immediately. A basic compact-space continuous bump lemma plus diagonal-null product measure produces f,g. Scalar specialization: if ∫∫K=2 and K nonnegative with the diagonal null, K positive at an off-diagonal point; continuity makes its positive neighborhood a separated rectangle, so any nonzero nonnegative bump pair there gives c_fg>0. No identity theorem for Dirac sections enters.

## Chart and exact Pair scope

Pair §1 asks for f,g supported in disjoint balls inside the same short chart. The above chosen off-diagonal point pair always admits a common nonwrapping product-coordinate chart: in each circle choose a cut distinct from both coordinates and then a proper interval containing both; shrink both balls to lie inside their product. More explicitly one may perturb the positive pair slightly inside the positive open set to avoid exact antipodal coincidences in every circle and choose a single minimizing Euclidean lift with coordinate displacements strictly below 1/2. The distance of the lifted pair is strictly below 1, so its midpoint ball of radius slightly larger than half the distance and strictly below 1/2 is an injective coordinate chart in the unit flat torus. The two balls can be arbitrarily small within it. If 'short chart' is interpreted as imposing a still smaller specified radius, the same proof applies with each ball in its own short chart: Pair §2 single-label comparison and root-cell profile tests are local to each support separately, and Pair §3's two-label connected-cover estimate depends only on their positive torus distance. The terminal frame change in Pair §4 is independently radial at EACH root, not a shared frame across the two support balls. Its constant readings are the invariant color contraction; exact real seam signs on each chosen lift. Functional §3 explicitly permits general separated words by a partition of unity per slot in separate charts, and its unmarked comparison is local to the individual support. Thus no hypothesis used in Pair (4),(9),(10) requires a small upper bound on the DISTANCE between f and g in a single chart. This is a harmless extension to a pair of distinct local charts if needed, not an unproved new locality estimate.

## Actual normalization and use in #1075

Choose f,g once using the fixed smooth magnetic reference connection, before choosing x sufficiently large and hence fixed n and fixed physical d by Pair (1). Pair (2) finite pure chirality normalization, four missing plus column coercivity and graph estimate Band (10), common A fits, scalar and profile root conversions are unchanged. In Pair (9) replace the parenthesis lower bound 2 λ_f λ_g by c_fg>0. Its error e_{x,N,U} tends to zero uniformly in actual depth, A period and specified terminal patch for these fixed shapes. Choose x large enough for |e|≤c_fg/2. Pair (10) lower bound becomes

 e^{-u_0^P} Z_P(f,g) ≥ e^{-C(1+x)n^4}(c n^{-12})^{4n^4}
                         (c/n)^{6n^4−4} a_0^8 h^{-4} (c_fg/2)>0.

No relabeling of the original field or separate scale fit; exact pure-plus coefficient and quaternionic nonnegativity outside the patch remain essential. Divide by the already proved uniform compensated P vacuum upper bound C_x. Functional (8) and Nonvanishing (6)–(7) give the normalized separated constant ξ_P>0. The common functional coefficient/physical quotient comparison, transferred Ward, neutral scalar exactness and gap arguments still require their original written estimates. This removes one external analytic unique-continuation input from the dynamical nonvanishing lane. It does not formalize those estimates, prove unconditional lattice existence or close any original score gate.

Signed /root/947_breaking_local.