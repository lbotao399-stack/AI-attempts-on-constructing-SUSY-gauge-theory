# Local products from different factors

## 1. Why they exist

Use the hypotheses and notation of [Connected groups](connected_groups.md), and the energy graph norms $\|\cdot\|_k$ of [Point fields](simple_operators.md) for the sum $H$ of the energies. A homogeneous local letter $V_j$ in a simple factor is one of its physical separated-quotient fields (derivatives allowed). In the Maxwell factor it is a Wick polynomial in $F,\chi$ and their derivatives in the physical quotient. Use the identity in any omitted factor. Give $V_j$ a top $w_j$, and put $w=\sum_j w_j$, $V=(V_1,\ldots,V_{l},V_T)$ in fixed factor order.

There is a covariant field $\Phi_V$ at **one** spacetime argument in the Hilbert space of (5) there. At a point it is a form between bounded-energy vectors, and for $0<h\le1$, any $\eta>0$,
$$
    \|e^{-hH}\Phi_V(0)e^{-hH}\|\le C_\eta h^{-w-\eta}.                 \tag{1}
$$
For $k\ge0$ and $f\in\mathcal S(\mathbb R^4)$ there is an $N$ such that
$$
    \|\Phi_V(f)\psi\|_k
       \le C_{k,\eta}(\|f\|_1+\|\partial_t^N f\|_1)\,
                                      \|\psi\|_{k+w+\eta}.           \tag{2}
$$
There is also the version for a time test at a fixed spatial point. These are real-time assertions. They imply that the fields are continuous on $\mathcal D_\infty=\bigcap_k D((1+H)^k)$ with its graph topology. The domain is common to products of arbitrary fixed length. The same limits hold for the translated point forms in (1) and for the adjoint fields. At a single spacetime point no vacuum vector of finite norm is asserted.

The idea is that bounded **total** energy controls every factor energy, even on either side of a point insertion. The two operators being multiplied belong to independent factors. For instance if $V_1$ and $V_2$ are distinct gluino mass fields, the top in (1) is six. There is no need for a relative-time distribution on the diagonal to be evaluated between arbitrary states of infinite energy.

## 2. A massless Wick bound

Here are the details for the abelian factor. Use ordinary $d^3\mathbf p$ one-particle normalization, with physical polarizations as in [Maxwell](maxwell.md). Put $\omega=|\mathbf p|$. A single creation or annihilation wave function $u$ at a point for a field of weight $v$ satisfies
$$
                  |u(\mathbf p)|\le C\omega^{v-3/2}.                \tag{3}
$$
For curvature this follows from the two powers of momentum over $2\omega$ in a squared wave function, for spin from one power. Each derivative adds a power. Or take a measurable square root of the positive polarization matrix at each momentum in Maxwell section 2. There are finitely many components and the estimates are independent of the choice of frame.

For a string of annihilators $a(p_m)\cdots a(p_1)$ in boson or fermion polarizations write $a(\mathbf p^{(m)})$ for that string, suppressing discrete indices. The bound
$$
   \sum_{\rm indices}\int
        \prod_{\nu=1}^m\big(\omega_\nu\,d^3\mathbf p_\nu\big)
        \|a(\mathbf p^{(m)})\psi\|^2\le \|H^{m/2}\psi\|^2             \tag{4}
$$
follows by summing ordered distinct particles with weight the product of their energies, bounded by the $m$th power of the sum. To verify it first use finite particle wave functions in the graded symmetric tensor representation. Fermionic signs disappear in the norm and the descending factorials count the ordered choices. A restriction of the species or summing over only some indices can only decrease the left hand side.

On each side of a normal-ordered monomial place $e^{-hH}$. Apply the annihilators on that side to the corresponding vector, the creations acting as annihilators on the left. With $\sum_\nu\omega_\nu=\Omega_m$, multiplication of $a(\mathbf p^{(m)})e^{-hH}\psi$ by $e^{h\Omega_m/2}$ costs no more than replacing the heat by $e^{-hH/2}$ in (4). This follows by retaining the other half of the heat on the unselected particles. Cauchy–Schwarz on these variables gives the bound
$$
    C_m h^{-m/2}\|\psi\|
      \prod_{\nu=1}^m
          \left(\int |u_\nu(\mathbf p)|^2 \omega^{-1}
                                  e^{-h\omega}\,d^3\mathbf p\right)^{1/2}
         \ \le\ C'_m h^{-\sum_\nu v_\nu}\|\psi\|.                   \tag{5}
$$
The radial integral in each squared factor is bounded by a constant times $\int_0^\infty \omega^{2v_\nu-2} e^{-h\omega}d\omega$. The exponent is greater than $-1$. Multiply the two estimates and sum over the finitely many normal-ordered terms. This proves the factor version of (1) with $\eta=0$ and defines the point form by removing all frequency truncations. The estimates remain valid for different real displacements of each elementary leg of a Wick label. Domination and convergence with fixed external heat hold by (5). Thus Wick point splitting and spacetime covariance work on the indicated common graph domains. The estimate avoids any bound on the total number of soft photons by the energy.

## 3. A diagonal limit in real time

Work first on the untwisted graded tensor product. A point insertion in factor $j$ has the parity string on previous factors. Write $\Phi_V^{\mathbf y}(x)$ for the graded product in fixed order of the factor forms at $x+y_j$, $y_j\in\mathbb R^4$. A product of the heat sandwiches is well defined as a bounded tensor product with those parity strings. It specifies consistent forms between spectral cuts of the total energy by removing the invertible heat on such cuts. Using $e^{-hH}=\bigotimes_j e^{-hH_j}$, the simple-factor bound of Point fields (1) with the loss $\eta$ divided among the nontrivial factors, and (5), proves (1) uniformly in all these real displacements. Put $\Phi_V=\Phi_V^{\mathbf0}$. The heat sandwiches and band forms commute with the projection of Connected groups (5).

For explicit control write $E_n=\mathbf1_{[2^n,2^{n+1})}(1+H)$, $R=2^{\max(m,n)}$ and $\sigma=w+\eta$. For two neighboring or equal bands the norm of the $m,n$ block of $\Phi_V^{\mathbf y}(f)$ is at most $C R^\sigma\|f\|_1$, taking the heat time $R^{-1}$. For $|m-n|\ge2$ invert $H_m X-XH_n$ between the bands by the convergent Laplace integral of Point fields section 4. After $N$ integrations by parts the bound is $C_N R^{\sigma-N}\|\partial_t^N f\|_1$. The displacements are fixed through these common-time integrations. Multiplying on the left by $(1+H)^k$ and on the right by $(1+H)^{-k-\sigma}$ proves (2), with $N>k+\sigma+1$, by summing the far bands and using three bounded diagonals. These estimates allow a compactly supported finite spatial measure times a smooth time test.

In fact one has an operator norm estimate for point splitting with a little extra energy. For $0<\theta\le1$,
$$
   \|(\Phi_V^{\mathbf y}(f)-\Phi_V(f))\psi\|_k
        \le C_{k,\eta,\theta}
        \left(\max_j |y_j|\right)^\theta
        (\|f\|_1+\|\partial_t^{N'}f\|_1)
                                  \|\psi\|_{k+w+\eta+\theta}.       \tag{6}
$$
The product at the origin with displacements is conjugation of the product with zero displacements by the product of the independent translations. These translations commute with $H$ and on both bands their differences from the identity have norm bounded by $C\min(1,R\max_j|y_j|)$ by the cone for every factor. The same bound multiplies the far-band estimate since the translations commute with the inverse commutator. Majorize the minimum by the power $\theta$ and use $N'>k+\sigma+\theta+1$. In particular the loss in (6) can be made arbitrarily small.

For compact smooth approximate identities $\rho_{j,\epsilon}$ with bounded $L^1$ norms and supports of radius $O(\epsilon)$ one obtains
$$
    \Phi_V(f)=\lim_{\epsilon\downarrow0}
         \int f(x)\prod_j\phi_{V_j}\big(\rho_{j,\epsilon}(\,\cdot-x)\big)
                                                            \,d^4x. \tag{7}
$$
To prove (7), work first on bounded bands of the total energy. An individual factor changes only its own energy, so with a fixed input and output band every intermediate energy of the product is bounded by the sum of the two upper band bounds. Equivalently insert separate cutoffs at that bound in **each** factor and use the tensor product. Ordinary Fubini then applies before removing band restrictions. Integrate (6) over the displacements. The approximants converge on $\mathcal D_\infty$ in every energy norm. Products of finitely many approximants converge there by telescoping with (2), even at different rates of removal. These formulas include the signs for odd factors. Taking the adjoint reverses the order then gives the sign of the graded permutation back to factor order.

## 4. Locality and the supersymmetry action

For spacelike separated compact supports, the expanded supports in (7) still have a strict spacelike margin for all sufficiently small $\epsilon$. Factor locality and the parity strings give graded locality of the approximants, hence of the limits. For a fixed proper orthochronous Lorentz transformation the transformed approximate identities are again of the allowed type. Each energy graph norm is bounded after the transformation in terms of the same norm before it by the cone. This proves the tensor spin and spacetime covariance with **one** transformed argument. The translation derivative is the sum of the derivatives on the individual factors.

On $\mathcal D_\infty$ the supercharges satisfy
$$
    [Q_\alpha,\Phi_V(f)\}
       =\sum_j(-1)^{\sum_{i<j}|V_i|}\sqrt{A/a_j}
         \ \Phi_{(V_1,\ldots,\mathsf q^{(j)}_\alpha V_j,\ldots)}(f) . \tag{8}
$$
There is the same identity for the barred action of Connected groups (7)–(8). For the simple factors use Point fields (10). For Maxwell, the one-particle rule and graded sum on Wick words of Maxwell section 3 give (8) on finite wave functions, extended using (2) and the square-root energy bound. On Wick monomials this uses invariance of the pairings, or the derivation on creation and annihilation operators and their normal order. Now use (7) and $\|Q\psi\|_k\le C\|\psi\|_{k+1/2}$. Equation (8) is independent of the point-splitting shapes. Squaring gives just the common derivative, since terms changing two different factors cancel. All fields and identities restrict to the range projection in Connected groups (5).

## 5. The fluxes on a bounded region

Use the local currents of Connected groups section 5 and take the **sum** of translation currents. In the Maxwell factor a convenient representative for the latter is
$$
    \Theta_{\mu\nu}^{(T)}
         =\sum_i :\!F^i_{\mu\lambda}F^i_{\nu\lambda}
                   -\tfrac14\delta_{\mu\nu}F^i_{\kappa\lambda}F^i_{\kappa\lambda}
                   -\tfrac12(\chi^i)^T C\gamma_\mu\partial_\nu\chi^i
                   +\tfrac12\delta_{\mu\nu}(\chi^i)^TC\slashed\partial\chi^i\!: .
                                                                   \tag{9}
$$
All repeated four-indices in contractions are summed over the full range. No symmetry of the canonical spin term is required here. For one displacement direction use the local variations $\delta F=d(\rho\,\iota_\nu F)$ and $\delta\chi=\rho\partial_\nu\chi$. In the boson exponent $-F^2/4$, Bianchi gives the derivative term $-\rho\partial_\nu F^2/4$ and the additional $-(\partial_\mu\rho)F_{\mu\lambda}F_{\nu\lambda}$. For spin the term differentiating $\rho$ has coefficient $+\chi^T C\gamma_\mu\partial_\nu\chi/2$ and the rest differentiates the spin exponent in direction $\nu$. Integration by parts therefore gives $-\int(\partial_\mu\rho)\Theta_{\mu\nu}^{(T)}$. To justify the variation use the finite mode calculation of Maxwell section 1 with projections of the varied potential $\rho\,\iota_\nu F$ and spinor back to their modes. In the exponent the projection drops out against a mode of the same field. The linear change has a constant trace canceled by subtracting the vacuum term, equivalently by Wick ordering. The finite Gaussian identities on smeared slots converge by rapid test decay, or check the two-leg identity first. For a plateau constant on each split Wick vertex, the derivatives of internal contractions sum to zero. This proves the required enclosing law for separated Wick vertices on removing their splitting. Away from the vertices it proves conservation. The spin currents already have this law by Maxwell (2) with the sign of Connected groups section 5.

For the real-time local brackets use [Localized charges](simple_local_charges.md) (3) on each factor. Its proof in section 2 applies also to the free fields just given. They have the enclosing laws, spacelike graded locality, and the same continuations on the two sides of the spacelike gap, here also immediate from Wick contractions of the analytic free kernels. For a product in (7) the supports of the displacements can all be placed inside a **fixed** enlargement of the support. Thus the same $R$ suffices throughout and the limit gives (3) there on $\Phi_V(f)$ by (2) and (8). Leibniz then treats arbitrary local polynomials.

Moreover the localized charge products (2) there converge in every energy norm on these polynomials with the same $O(R^{-L})$ error for every $L$. Here the vacuum small-energy estimate for the Maxwell currents follows by (3) of this note. On the vacuum only the all-creation Wick terms remain. Restrict each momentum to $\omega\le\lambda$ to bound the projection to total energy $\le\lambda$ by $C\lambda^w$ in norm. The weights are $7/2$ and $4$. In the tensor product, the untwisted vacuum of the other factors has zero energy. The passage to (5) of Connected groups commutes with spectra and currents, so the estimate with exponent at least one remains true by boundedness. The energy bounds for currents have exponent less than five. Thus (10) of Localized charges follows with the same proof, and its sections 5–6 use only these bounds, the exact local brackets and the graph estimates (2). In particular the mixed ghost cancellation of (9)–(11) of Connected groups is realized on local polynomials by currents of one common spatial radius.

## 6. The Euclidean origin, domains and generation

For each mixed vertex with coordinate $x$, at first give its nontrivial factor labels independent Euclidean coordinates $x_j$. Use a joint test with the kernel $\prod_j \rho_{j,\epsilon}(x_j-x)$ integrated in $x$. Use the same operation at every mixed vertex. Take disjoint compact supports for the **different vertices**, with positive distances. This is an allowed lattice calculation of Connected groups (3), first at fixed $\epsilon$ small compared to the separations. Use its two limits, then let $\epsilon\to0$. The result is the ordinary diagonal value **between factors** at each vertex, with the graded sign, of the separated smooth functions in each summand of (3). In fact within each simple factor the point values exist smoothly on separated configurations after projection to zero energy by [Vacuum multipliers section 2](vacuum_multipliers.md). Pairing this projection with $T_{j,\gamma}^*\Omega_j$ gives the prescribed summand. For the free factor the result follows by Wick contraction. There is no integration across a same-factor collision in this last limiting step. The limit works with smooth joint tests of the different vertices, and for a countable family it can be taken on a single diagonal of cutoffs, periods and shrinking split radii by successive approximation. No power relation between $\epsilon$ and the lattice spacing is asserted.

For strictly ordered Euclidean times the same functions are the vacuum matrix elements of the tube continuation of the real-time fields (7). Indeed between successive mixed vertices the total translation factors into the individual translations. In each factor, omitting a letter composes the two adjacent gaps. The inserted multipliers in (5) commute with all translations, fields and parities. With interior gaps take the heat sandwiches and then use [Local relativistic fields (1)–(2)](simple_wightman.md) or the free kernels. This proves the identification with (7), including after restriction to (5). For arbitrary distinct Euclidean points use simultaneous rotation and continuation. The projected values have the full rotation law by Vacuum multipliers section 2. Taking the real boundary in the common gaps is justified by (1) and the band argument of Local relativistic fields section 2. Thus the split compact lattice prescription does produce the indicated real-time products.

A finite set already generates the space locally. Take all individual simple-factor generators through their respective bounds in [Generation](simple_generation.md), and the elementary Maxwell fields in each torus color. With tests supported in any fixed nonempty open spacetime region, the span of the polynomial vectors is a core in every energy graph norm. The time-line statement also holds with all spatial derivatives and any one nonempty bounded open time interval. For simple factors use Local relativistic fields section 3. For the free factor the elementary Wick states generate Fock space by Maxwell section 2. Their point words with strictly increasing positive Euclidean times are dense since smeared elementary vectors for any one open time interval and all spatial smears are total on the one-particle space by the nonzero exponential $e^{-t\omega}$ and the ranges of the polarization matrices. Take disjoint ordered time intervals and Wick products. Subtracting numerical contractions expresses these vectors through ordinary ordered words. This supplies precisely the density needed in the tube and spatial derivative proof of Local relativistic fields section 3, which gives the graph cores for the free factor by (1)–(2). For tensor products truncate each energy at a large common value. Finite sums of elementary tensors are dense on these cuts, where graph norms are bounded by constants times the Hilbert norm. Approximate each factor in its own graph norm using
$$                 (1+\textstyle\sum H_j)^k\le\prod_j(1+H_j)^k . $$
Finally apply the bounded class map $T^{1/2}/\sqrt c$ with dense range on each cut of the restricted space. This proves the claim, including for a nonproduct vacuum.

The fields $\Phi_V$ themselves are local limits in (7) of products of individual smeared fields. This construction proves neither an unrestricted pointwise multiplication within one interacting factor nor an identification of the mixed, time-ordered contact terms by real-time restriction alone.
