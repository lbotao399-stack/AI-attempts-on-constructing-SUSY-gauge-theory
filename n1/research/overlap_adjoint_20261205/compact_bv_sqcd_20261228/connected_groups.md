# Pure theories for compact connected gauge groups

## 1. Construction and hypotheses

Let $G$ be an arbitrary compact connected Lie group. Here are the group, action and parameters of one construction, including cases where a diagonal subgroup of several centers is divided out. This extends [Products](products.md) to all the simple factors and all six fluxes. The nonabelian part is a **conditional transfer**. We assume the integration, stability, reconstruction and insertion estimates used in [Start](simple_start.md), through [Selection](simple_energy.md), [Local relativistic fields](simple_wightman.md), [Physical BV](simple_bv.md) and [Flux transfer](flux_transfer.md), on their indicated arrays at the reference revisions of Start. In particular the results below do not give an independent proof of the November input or of the parent estimates for a single interacting factor. The torus-only case uses the direct [compact torus theorem](torus.md).

Use a surjection
$$
      \pi:\widetilde G=S_1\times\cdots\times S_l\times T^r\to G,\qquad
      \Gamma=\ker\pi,\quad \Gamma_0=\ker(\Gamma\to T^r).              \tag{1}
$$
Indeed the Lie algebra is the orthogonal sum of its center and compact simple ideals. Integrate the latter from their simply connected compact groups, use the identity component of the center for the torus, and multiply. The commuting images give a homomorphism with isomorphic differential, hence open, surjective and with finite kernel by connectedness and compactness. Conjugation on the kernel is trivial by connectedness upstairs. One may change the finite covering of the torus. A simple factor here can be of **any** type and distinct isomorphic factors can have different couplings.

Take the **local** folded action (1) of Products with zero theta angles, faithful representations upstairs and caps as in [Central backgrounds](flux_blocks.md) for the finite images $\Gamma_j\subset Z(S_j)$ of $\Gamma$. Impose Products (2) also with the torus caps. Take one massless adjoint Majorana, in the block order of (1), with all four antiperiodic signs. Normalize on the full Haar integral downstairs. There is a common choice of spacings $a\downarrow0$, then physical sides $D\to\infty$, and one fitted coupling per simple factor, for which the following assertions hold along selected subsequences.

* Local neutral fields of **every** factor, including the full simple-factor completed products and the torus Wick prescription below, have joint limits. Use any finite sums of exterior products in their independent position variables with arbitrary joint compact smooth tests, graded by their fermion parities. Internal coincidences use each factor's own specified prescription. No projection onto the liftable bundles is made in the regulator.
* The Hilbert space and state are given by (5) below. In particular, all the factor fields survive with the same short-distance tests of nonzero classes. Their real-time mixed local products at one point are constructed in [Mixed fields](mixed_fields.md). The spectrum is in the forward cone, with the local Poincaré covariant fields, and there is a common pair of complex supercharges with the physical adjoints. The global spinor and translation ghosts admit **one** differential on states and one source master action on the external products.
* The simple factors retain the running correlations of [Running](simple_running.md) on the same windows. The $r$ abelian multiplets are free in canonical units. In the untwisted case the state is a graded product. More generally the common vacuum can correlate the simple factors. The construction does not assume a unique vacuum for any of them.

## 2. Fitting once per factor

Use $D=3^i$, $n_s=3^i n_0 M_{0,s}$ with the second choice $n_0$ of [Vacuum](simple_vacuum.md), and depth $N$ so $a=D/n_N$. At each of the finitely many lower-bound choices at any one order take common sufficiently large parameters before placing the plateaus. Use this also for the flux comparison and all the cap conditions. The sequence is constructed recursively in the order in Flow and Periodic comparison. In particular a maximum over an infinite future of constants is never needed. Choose $x$ large for the finite list, and take the initial real parameters $\delta_j$ in nonempty interior intervals of Selection section 7. One may take a common subinterval and a common parameter, or independent parameters. Take the same normal-family subsequence and the fixed-period countable selections there. Along increasing $i$ arrange summability of the integrals of $\sum_j|e_{i,j}^{[0]}|$ by Selection (16). On the product of normalized parameter intervals this uses just Fubini. On a common interval it uses the individual bounds. Apply Fatou to the **sum** of the nonnegative exponential deficit controls in Selection (5). At almost every parameter tuple one can now take a common increasing sequence of periods with all deficits bounded and all limiting vacuum energies zero. Exclude the indicated countable exceptional sets as in Selection. Take further simultaneous limits at fixed period and then in these periods as required for all the other simple-factor constructions. This is possible on the same sequence for the finite sets $\Gamma_j^6$, since the bounds for each use only the **trivial-flux** parameter choices. There is no requirement that a twisted massless integral be nonzero.

On the torus take the coupling, for a fixed reference length $\ell$, for instance
$$
                        e=\exp[-\log^2(\ell/a)].                       \tag{2}
$$
A faster trajectory may be used. The symbol $e$ here denotes a coupling, unrelated to the energy in Selection. Use the principal corrected plaquette fields and the spin fields of Torus section 1. For elementary smears take the stated covariances, and for Wick labels take the indicated discrete Wick order followed by [the extensions](wick_products.md) for coincident products in this free vector sector. Concretely use the vector block at zero mass with the Bianchi curvature, no matter slots and no scalar parameter, and, for off-shell sources, one independent real white $B$ per color. The proof there uses only the free torus Fourier kernels with differences, their local continuum limits, the derivative bounds off the diagonal and the Taylor recursion. Those kernels are exactly Torus (1) with the discrete symbols of Torus section 5 and the optional white delta. For the zeroth Fourier coefficient of the curvature use zero throughout. In particular no inverse scalar zero mode occurs.

Here are details of the replacement of the compact boson in this prescription. At fixed $D$ every **fixed finite** Wick calculation including all its subtractions is a finite sum over sites with cost at most $C_D a^{-b}$ in absolute coefficients and a fixed test seminorm. Indeed each discrete kernel or its differences cost powers of $1/a$ by the bounded dimensionless site contractions, each sum a power of $n_N$, and each Taylor operation uses finitely many test derivatives with a fixed smooth cutoff. The recursive subtractions use these operations on strictly smaller graphs. Expand in the dimensionless site fields before applying the cost bound. Torus (2) and its proof for a fixed number of probes give $O(e^2)$ absolute errors at each tuple of sites, including repeated sites, with the spin and white moments unchanged. Thus (2) removes the total error. This argument also works with the finite white pushforward of [Auxiliary contacts](white_transfer.md). It does not require a positive measure on a continuum gauge potential.

## 3. The sum before the limits

For a word $F$ grouped into the $l+1$ factors write $\varepsilon$ for the Koszul sign. Denote by $p_j$ the projections on the centers, also used on six-tuples, and by $p_T$ the torus projection. Within a factor use the common corrected-plaquette prescription with the couplings and subtraction coefficients just fixed. Each exterior product descends because a relift is a central one-cochain, the assigned face corrections change by its inverse coboundary, and the adjoint transport is unchanged. Locally on a finite contractible patch, a primitive of the correction may equally be absorbed into the lifted links. Two such choices differ by a central vertex change. This also treats the local transported labels in the construction. Denote a sector numerator divided by the **untwisted** empty integral in its own factor by $w^{(j)}_{\gamma,N}$. These conventions give exactly, by Products (3), the numerator relative to the untwisted product empty term after cancellation of the common counting factor,
$$
      \varepsilon\sum_{\beta\in\Gamma^6}
          \prod_{j=1}^l w^{(j)}_{p_j\beta,N}(F_j)
                    \ w^{(T)}_{p_T\beta,N}(F_T).                    \tag{3}
$$
Use the same expression at $1$ for the denominator. The common compensated scalars cancel. In particular (3) is an identity on the original local law, including noninjective projections. If using undivided weight derivatives, retain the corresponding smooth lifted summands at cap boundaries. The same support and relifting argument applies to them.

At fixed $D$, all simple-factor terms in (3) are bounded on a fixed test support in a finite distribution seminorm uniformly at large depth, by Flux transfer. The fixed-volume bound can depend on $D$. For $p_T\beta\ne0$, at least one of the six torus shifts has a positive distance from the integer lattice. The absolute torus bound in Products (4)–(5) with the cost in section 2 gives
$$
           C_D a^{-b}\exp[-c_\Gamma/e^2]                            \tag{4}
$$
for such a term. The proof needs no injectivity, only this nonzero image. In particular the extensive lower-bound loss in Products (7) is unnecessary **under** the fixed-period comparison here. For $p_T\beta=0$ take the representative from the six sheets with values in $\Gamma_0$. The torus factor is then the untwisted one. Its ordinary integral still retains every allowed integer sheet. The right side of (4) tends to zero at the first limit before the volume is changed. For joint tests use a product of enclosing boxes and the absolutely dominated Fourier expansion of Products section 3. The factor seminorms after multiplying by smooth box cutoffs cost only polynomials in the frequencies. For the terms with (4) this also retains that bound with a new constant. For the remaining fluxes first take the individual distribution limits at fixed volume and then use the four-space bounds as in Flux transfer section 6. The empty denominator is at least one at finite cutoff and in both limits by positivity of the empty numerators. This proves convergence on the stated tests.

## 4. The central operator for a diagonal quotient

Write $\mathcal H=\widehat\bigotimes_{j=1}^l\mathcal H_j\ \widehat\otimes\ \mathcal H_T$ for the untwisted graded tensor product, $\Omega$ for the product vacuum and $T_{j,\gamma}$ for the operators of [Vacuum multipliers (2)](vacuum_multipliers.md). Define
$$
 \begin{split}
   T &= \sum_{\beta\in\Gamma_0^6}
                  \bigotimes_{j=1}^l T_{j,p_j\beta}\otimes 1_T,
    & 0&\le T\le|\Gamma_0|^6,\\
   c &=\langle\Omega,T\Omega\rangle,
    & 1&\le c\le|\Gamma_0|^6,\\
    \mathcal H_G&=\mathbf1_{(0,\infty)}(T)\mathcal H,
    &\Omega_G&=c^{-1/2}T^{1/2}\Omega.                                \tag{5}
 \end{split}
$$
All multipliers are even. For example reversal followed by regrouping cancels the two permutations past different odd factors on a nonzero factor pairing. This identifies (3) on the reflection products with the form of $T$. To prove positivity write $\beta=(m,e')$ in magnetic and temporal triples for one axis. For fixed $m$ use the factor Fourier operators $Z^{(j)}_{p_jm,\chi_j}\ge0$ of Vacuum multipliers (7). Then
$$
      T=|\Gamma_0|^3\sum_{m\in\Gamma_0^3}
          \sum_{\substack{\chi_j\in\widehat{\Gamma_j^3}\\
                            \prod_j p_j^*\chi_j=1}}
           \bigotimes_{j=1}^l Z^{(j)}_{p_jm,\chi_j}\otimes 1_T.       \tag{6}
$$
Indeed summing over $e'$ keeps exactly the indicated characters. The projections $p_j$ restricted to $\Gamma_0$ need not be surjective. Removing the character condition gives an upper bound by positivity, with each inner sum then bounded by the identity. Empty positivity and the term $\beta=0$ give the lower bound for $c$. This proof would fail if one replaced the inner condition by individual triviality.

The normalized class map is multiplication by $T^{1/2}/\sqrt c$ on untwisted word vectors. Its closed span is (5), since the separate positive words give a dense algebraic tensor product. Time translations, spatial translations, Lorentz transformations and the charges restrict to (5) by commutation. Every spectral cut, energy graph topology and local polynomial argument in Vacuum multipliers section 5 still applies. The kernel of the total energy is the restriction to (5) of the tensor product of the individual kernels by nonnegativity. For any single simple factor, taking the matrix element of $T/c$ in all other vacua gives a positive bounded multiplier of expectation one in its own vacuum algebra. Thus section 6 of Vacuum multipliers applies verbatim to this marginal, including the lower-rank test on a complement of the null fields and the running witness. The torus tensor component is unaffected. If every simple vacuum space has dimension one, (5) agrees with the untwisted product in all these local tests.

For example, $U(n)$ uses $(S,T)=(SU(n),U(1))$ with $\Gamma=\{(z,z^{-1})\}$ for $z^n=1$, so $\Gamma_0=1$. For $PSU(n)$ the kernel $\Gamma_0$ has order $n$. For $SO(4)$ take the two spin doublets and the diagonal order-two subgroup. The allowed triples of characters in (6) then agree between the doublets and the magnetic triples agree. Both statements are meaningful even if the corresponding nonzero entries of the Fourier sum vanish dynamically. For an adjoint group of type $D_{2s}$ one uses all characters of the two-generator center in each slot. For $G_2,F_4,E_8$ there is no center sum. The finite group calculation applies as well to a simultaneous diagonal quotient among several of these groups and a central torus.

## 5. One supersymmetry and one BV equation

Use $S=(C\gamma_4)_{+\,-}$, $t^\nu=(\gamma_\nu C^{-1})_{+\,-}$. In the explicit real spin identification $S^2=-1$. The abelian [Maxwell](maxwell.md) generators $q_\pm$ have a different index convention. Use
$$
     Q^{(T)}=S q_+,\qquad \overline Q^{(T)}=-S q_- ,
       \qquad S(C\gamma_\nu)_{+\,-} S^T=t^\nu .                     \tag{7}
$$
Indeed $q_+^*=S q_-$ in Maxwell section 3, so $(Q^{(T)})^*=-S\overline Q^{(T)}$ as in [Charges](simple_charges.md). The minus on the right-handed generator changes the minus from Maxwell (3) to the plus in Flux (3), with coefficient $a_T=2$. In the convention using $\int\partial_\mu f\,J_\mu$ for an enclosing insertion, take the **negative** of the Maxwell current in (2) there and then transform both indices as in (7). This sign follows from the positive Grassmann exponent. For the source identity with a white $B$ use the same change of generators on [Off-shell sources (1)](off_shell_sources.md). The white term vanishes on separated physical classes. Equation (7) aligns the spatial Pauli symbols as well as the time coefficient.

Put $A>0$ for the desired algebra coefficient (e.g. $2$), $a_j$ for the individual coefficients. On the ordinary tensor presentation use
$$
     Q_\alpha=\sum_{j}\sqrt{A/a_j}
             \left(\prod_{h<j}(-1)^{F_h}\right)Q_\alpha^{(j)},\qquad
      \overline Q=-S^{-1}Q^* .                                      \tag{8}
$$
Include the torus when present. On a total energy cut each term is bounded with norm at most a constant times the square root of the cut. Distinct terms anticommute with one another and with one another's adjoints. Thus on $D(H)$
$$
       \{Q_\alpha,Q_\beta\}=0,\qquad
       \{Q_\alpha,Q_\beta^*\}
           = A\big(\delta_{\alpha\beta}H+\sigma^b_{\alpha\beta}P_b\big),
                  \qquad \sigma^b=i t^b S^T .                        \tag{9}
$$
Here $H,\mathbf P$ are the restricted sums. The closed spectral extensions, common invariant smooth domain and Hilbert adjoints are obtained by truncation as in Products section 3. The total current has coefficients $\sqrt{A/a_j}$ in the graded presentation. The physical state complex in [Rigid ghosts](physical.md) uses these charges and momenta on (5). Its reduced cohomology is supported on the indicated zero-energy space.

For the source statement use the direct sum of the simple-factor lists of Physical BV and the free vector list of Off-shell sources, with any needed white auxiliaries. Use independently marked arguments and take graded symmetric products. Allow separate unit labels if needed for their multiplicities. For each factor let the source-list operations act on subsets consisting entirely of that factor, including the signed permutation past other entries. The odd operations have the coefficients of (8), translations have coefficient one. The free operations act on a single vertex, using formal jet derivatives as in Off-shell sources (4)–(5). In the absence of a torus these extra slots are absent. No white variable is required for the interacting master action on physical sources. Denote the resulting coderivations by $r,\bar r,r_\nu$. They act on disjoint arguments across factors, so their mixed graded commutators across factors vanish, including when an output is numerical. The same-factor bracket gives
$$
             \{r_\alpha,\bar r_{\dot\beta}\}
                  = A t^\nu_{\alpha\dot\beta} r_\nu .                \tag{10}
$$
The translations commute and same-chirality brackets vanish. Let $Z_G$ be the normalized generating functional of (3) in the limit with these conventions. The expectation after any one of the operations vanishes. For the simple factors, use the half-space identity of Vacuum multipliers section 5 before summing with $T$. Equivalently multiply the full class identity by $T^{1/2}$ and use annihilation of $\Omega_G$. For the torus this follows directly from the Wick edge Ward identity with the white delta. Thus $Z_G$ need not factor for the argument to work.

With $L_X F=-(-1)^{|X||F|}F\circ r_X$ on formal sources, take two commuting spinors $x,y$ and one odd four-vector $\tau$, all of ghost number one. On sources and ghosts $j$ put
$$
  \begin{split}
       s&=x^\alpha L_\alpha+y^{\dot\beta}\bar L_{\dot\beta}
                 +\tau^\nu L_\nu
              - A x^\alpha t^\nu_{\alpha\dot\beta}y^{\dot\beta}
                                                \partial^L_{\tau^\nu},\\
       S_G&=\log Z_G+\sum_i(-1)^{|j^i|}j_i^*s j^i .
                                                                  \tag{11}
  \end{split}
$$
Then $s^2=0$, $s\log Z_G=0$ and $(S_G,S_G)=0$. The bracket is coefficientwise in the sense of Physical BV (8). In particular the mixed ghost term is used **once**. For [finite-dimensional source actions](finite_source_bv.md), the finite-jet construction applies to these lists. Each output acts in a finite span on a finite set of input tests, multiplicity is additive, and the same weight bound holds for the free linear transformations. A derivative label there carries its increment in degree. Thus a prescribed finite set of coefficients is realized by a finite QME with the same ghosts. This statement does not take a trace of a distribution-valued matrix at coincident points.

## 6. Domain

This is a construction for a specified folded action, coupling trajectory, choice of limits and local observable algebra. It does not prove equivalence with a Wilson action in a faithful representation downstairs, uniqueness of the selections, or the spectrum of nonlocal line defects. Equation (11) concerns the independent-variable products, with all the **internal** contacts described here. Moving several source positions onto a common diagonal needs its own definition. The real-time result for that operation in Mixed fields does not evaluate an unextended time-ordered distribution on a diagonal. Matter transforming simultaneously in several factors changes both the action and the vacuum argument.
