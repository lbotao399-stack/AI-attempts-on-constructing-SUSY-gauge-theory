# Products and central quotients, with the flux sum kept

The local algebra of $U(2)$ is $\mathfrak{su}(2)\oplus\mathfrak u(1)$. This observation misses a finite sum on the actual torus. We construct a quotient measure, compute the sum and prove a sufficient suppression estimate for the **unprojected** law. The last step transferring interacting charges is conditional on the input for each interacting factor. There is no such condition in the compact abelian result.

The stronger conditional result in [Connected groups](connected_groups.md) uses the identity here and supplies the simple factors and the remaining center sectors. See [Mixed fields](mixed_fields.md) for a common spacetime argument.

## 1. Finite identity

Let $\widetilde G=\prod_i G_i$ be a product of compact connected groups and $Z\subset Z(\widetilde G)$ finite. Use the [pure action](regulator.md) separately on the factors, with separate couplings, and the same spin box. Write $W_i$ for the single plaquette weights, now divided by their values at one, $\widetilde W=\prod_i W_i$. These constants cancel. Write $\pi:\widetilde G\to G=\widetilde G/Z$. Use the following **choice of quotient action**:
$$
             W_{\rm quot}(\pi u)=\sum_{z\in Z}\widetilde W(zu) .                \tag{1}
$$
It need not agree with a Wilson action in a faithful representation of $G$. It is smooth, nonnegative and positive type. Indeed on a unitary representation the central average is projection onto the $Z$-fixed subspace times $|Z|$, or apply the positive kernel test to the list of all central translates with repeated coefficients. The adjoint descends and has a block for each factor.

For now assume the closed support $K$ of $\widetilde W$ satisfies
$$
       K=K^{-1},\qquad 1\in K,\qquad K^6\cap Z=\{1\}.                          \tag{2}
$$
This can always be imposed for finite $Z$ by tightening faithful caps. For $SU(2)^k$ times a torus, (2) already holds with the unchanged collars if every nonidentity element of $Z$ has a nontrivial sign in a doublet or a torus angle of absolute value above six times the coordinate cap. In particular no change is required for $(SU(2)\times U(1))/\{(1,1),(-1,-1)\}$. A change of the nonabelian cap would require a new transfer input for that factor.

Lift the individual quotient links to $\tilde U$ arbitrarily. On positive weight there is a unique $b_p\in Z$ with $b_p\tilde U_p\in K$ at each face, by (2). Opposite orientations have inverse values. Around each elementary cube, multiply the six oriented holonomies after transporting bases and ordering to cancel internal edges. The uncorrected product is one. For example two paths on the cube interchanging the order of three steps by the two sequences of adjacent swaps $121$ and $212$ start and end at the same ordered paths. Each swap inserts one transported oriented face, the two paths together accounting for the six faces. Inserting the six central corrections therefore gives $(db)_{\rm cube}\in K^6\cap Z$, since $K$ is conjugation invariant. Hence $db=1$. Changing lifts by a link cochain $a\in C^1(Z)$ changes $b$ to $b(da)^{-1}$.

Use the cubical cochains of the periodic box. Each class $\beta$ of closed $b$ modulo link coboundaries is determined by its six plane products, in $Z^6$. One direct proof collapses the circle cochain complex over the integers to a copy of $\mathbb Z$ in degrees zero and one with differential zero, plus contractible pairs. Indeed use differences of the first $N-1$ edges and the initial vertex as coordinates on functions, and the first $N-1$ values and total sum as coordinates on edges. Tensor the four splittings with signs and then take $Z$ coefficients. A contractible pair in any slot contracts its summand. The remaining degree-two coordinates are the six periods. A representative $b^\beta$ puts $\beta_{\mu\nu}$ on the $\mu\nu$ faces at $x_\mu=x_\nu=N-1$ for every transverse position. For $V$ sites the kernel of the link coboundary has size $|Z|^{V-1+4}$ by the same calculation. Its image has size $|Z|^{3V-3}$.

Let $\mathcal I_\beta$ use product **probability** Haar for $\tilde U$, the original adjoint exterior measure and the plaquette factors $\widetilde W(b^\beta_p\tilde U_p)$. Use corrected plaquettes in local defining-representation observables. Allow any insertion invariant under simultaneous link relifting and $b$ change, including local adjoint, corrected curvature and BV rows. Denote the lift of that insertion with the corresponding $b^\beta$ by $O_\beta$. Then
$$
  \mathcal I_{\rm quot}(O)=|Z|^{3V-3}\sum_{\beta\in Z^6}
                                  \mathcal I_\beta(O_\beta).                 \tag{3}
$$
To prove (3), lift probability Haar, expand (1), retain closed terms by the cube identity and change variables on each coboundary orbit. The factor is the image size, **not** the number of link lifts. It cancels in normalized expectations. For observables of the corrected faces defined only on the support, sum the smooth weighted terms there, using the gap around each support as in [the regulator](regulator.md). Equation (3) is also an exact separate definition with a closed two-cochain field if (2) fails. In that case the local product (1) by itself need not impose closure. No discrete theta phase is included.

Every $\mathcal I_\beta$ factors on tensor insertions, with the exterior sign of regrouping. The adjoint overlap, including its sources, sees $b$ only through the chosen link measure. For $\beta=1$ the identity is exactly the independent product of the original measures. The other summands have nonnegative empty integrals, possibly zero, by [regulator (4)](regulator.md). The empty denominator is strictly positive by the trivial summand. Never divide an inserted summand by its own vacuum value. With a descending matter representation one still has (3), provided the support supplies its gap. Factorization and positivity need not survive matter. An ordinary bifundamental of two factors is already an example of the loss of factorization.

The finite gauge and rigid master identities in [BV (3), (10)](bv.md) also descend. Use one common $z,\tau$ with one translation-ghost lift $s\tau=2v$ and sum the other lifts over factors. The tangent projection, Haar divergence and Lie bracket split. Define each clover on the corrected leaf, with inverse correction on a reversed leaf. The paired-edge divergence proof is unchanged by the central constant. All these operators commute with deck changes. At a common ghost value the master defect on a product of weights is the sum of the individual defects times the spectator weights. This follows either from (10) or by including the translation-ghost term only once in the Laplacian. Summing sectors is linear at the level of the weighted equations.

## 2. A quantitative result for a central embedding into a torus

Use $SU(2)^k\times T^r$ with $T^r=U(1)^r$ and assume that $Z\to T^r$ is **injective**. Keep the $SU(2)$ collars unchanged. Tighten the torus cap by a fixed constant if needed in (2). Use $N^4=V$, with the four even spin cuts, independent $SU(2)$ couplings $g_i>0$ and torus coupling $e>0$. This includes $U(2)$ and quotients coupling several $SU(2)$ centers to abelian ones. The following estimates concern the sum prior to any continuum hypothesis.

For each $\beta$, choose representatives $\alpha_{\mu\nu}\in[-1/2,1/2)^r$ of the six **torus** periods of $b^\beta$ in units of one turn. The corrected torus logarithm divided by $e$ has the same sheets as [torus (4)](torus.md) with
$$
          h_n=\frac{2\pi\sqrt2}{eN^2}(n+\alpha),\qquad n\in\mathbb Z^{6r}.
                                                                            \tag{4}
$$
Indeed the period modulo one of the link coboundary is zero. Subtract the prescribed faces in the circle group for the converse and use the cochain splitting above. Haar on this translate has the same Lebesgue constant. The zero-sheet lower reference is the untwisted one. By [torus (7)](torus.md), for any fixed number of normalized linear probes of the logarithm, the absolute torus boson integral in a sector $\beta\ne1$, divided by the untwisted empty boson integral, is bounded by
$$
                C \exp(-c_Z/e^2).                                            \tag{5}
$$
Here $c_Z>0$ since the finitely many nontrivial shifts avoid the integer lattice. The same proof applies to site monomials of the sine clover, since the sine is bounded by the absolute logarithm in these units. For extended sine probes one can either use the tilt proof in [torus section 5](torus.md#5-fourier-limits-and-separated-local-operators) or add their counting $\ell^1$ norms to the source cost below. The torus spin integral is sector independent with bounded unscaled site contractions by the integrable free symbol.

There is a useful marked version of (5). On finitely many faces one may replace the normalized Wilson-collar weight by any fixed order of its **undivided** derivatives in the group angle, with an additional $C e^{-j}$ for a derivative of order $j$ (a negative power of the coupling). To see it, on the lifted chart every derivative of order $j$ in $x=\Omega/e$ is bounded by $C_j\exp(-c\|x\|^2/2)$ with a smaller convexity constant $c>0$. Each derivative of the Wilson exponential costs at most a polynomial in $\|x\|$ there, and the smooth cap derivatives are bounded. Replace the marked factors by these Gaussians. The proof of (7) works for the resulting even strongly convex potential. Each replacement increases its zero-sheet integral by at most a fixed factor. Disintegrate at that face. The other faces give an even log-concave marginal, nonincreasing on every ray. The ratio of the Gaussian tail outside radius one to the original integral inside one is bounded as in [torus (8)](torus.md). Inside one the two factors are uniformly comparable for small $e$. Repeat one marked face at a time. This also proves the estimate for several derivatives on the same face, with their total order. No logarithmic derivative at a collar zero is used.


For a product of $k$ doublet factors put
$$
          B_N=V\left[1+k\log(2N)+\sum_{i=1}^k\log^+(1/g_i)\right].            \tag{6}
$$
Each pure $SU(2)$ twisted empty integral is at most one since $w/w(1)\le1$ by Cauchy–Schwarz, the normalized Wilson factor is at most one and the Pfaffian is at most one. The **product** of the untwisted empty integrals is at least $\exp(-C_k B_N)$. For this, the flat $D$ has smallest singular value at least $c/N$ by its free symbol, which is linear near zero and bounded away from zero on the rest of the Brillouin torus. Apply [regulator (5)](regulator.md) in balls of radii $c_0\min(N^{-1},g_i)$ for a sufficiently small constant $c_0$. Their Haar measures are bounded below by a constant times the radius cubed, the normalized weights by a fixed positive constant and the Pfaffians by $(c'/N)^{6V}$ per factor on those balls. The claimed bound follows.

For coefficient estimates, an unscaled ordered monomial in components of the original adjoint spinors in such a factor integrates, at fixed links, to a signed principal Pfaffian minor of modulus at most one. The relevant compression has norm at most one by (2) of [regulator](regulator.md). Repetitions give zero. Use this bound also for marked terms by expanding in spin components first. On the support every fixed derivative of $D$ in finitely many unit link directions is bounded in operator norm independently of $N$, by a Riesz contour around the positive spectrum of $H$ in [regulator (3)](regulator.md) with the uniform gap and the bounded derivatives of shifts. Derivatives of marked normalized gauge factors are bounded by $C_j(1+g_i^{-2})^j$ by the ordinary product rule. These bounds also apply to these twisted supports. The center sign is invisible in the adjoint gap.

For precision let $A_N(O)\ge1$ bound the sum of absolute coefficients of the expanded source, including all sums over sites, explicit field rescalings, any counterterm coefficients, powers from differentiated factors just described and supremum bounds on boson coefficients. Leave the actual normalized unmarked weights in place. Unscaled site monomials as in (5) and the spin minors just bounded have unit cost up to constants depending on the fixed degrees. This rule applies also to joint tests, with a supremum over the required bounded test set. There is no requirement that a connected numerator have positive sign. Equations (3)–(6) give, with common division,
$$
   \left|\langle O\rangle_{\rm quot}
                 -\langle O_1\rangle_{\rm product}\right|
       \ \le\ C_O A_N(O)\exp\left(C_k' B_N-c_Z/e^2\right).                    \tag{7}
$$
Indeed bound the nontrivial inserted terms relative to the trivial empty term and add the absolute trivial normalized insertion times the relative nontrivial empty sum. The latter costs at most a second copy of the normalization exponent. There are only $|Z|^6$ sectors. Positivity of the empty terms is used here. The immediate extension to fixed connected derivatives follows by the finite moment-cumulant formula, with the products of the corresponding costs and a larger fixed exponent.

In particular one may choose
$$
          e^2 B_N\to0,\qquad e^2\log A_N(O)\to0                               \tag{8}
$$
for each requested word. These conditions also hold if $A_N$ includes fixed inverse powers of $e$. For example $e=\exp[-B_N]$ suffices for polynomial costs in $a^{-1},N,1/g_i,e^{-1}$ at fixed physical period. For any countable list of finite bounds independent of $e$ up to such powers, impose (8) on the first $N$ bounds by taking $e$ sufficiently small at level $N$. One may include (3) of [torus](torus.md) on that diagonal. This is a sufficient trajectory, with a very conservative volume loss. It is not the usual fixed relation between the central and simple couplings. If $Z$ has elements entirely in the semisimple group, this proof only suppresses classes with nonidentity image in $T^r$. In particular it supplies **no** suppression for the nontrivial $SO(3)$ sectors of $SU(2)/\mathbb Z_2$.

## 3. Transfer of local states and charges

Here is a precise conditional application. Use independent factors on a common cutoff and period sequence. For each interacting doublet factor assume the **original** cutoff convergence and the selected zero-energy volume limit with all hypotheses of [Outer](../overlap_full_action_outer_dec26.md), [Ward](../overlap_full_action_ward_dec26.md) and [Cone](../overlap_full_action_cone_dec26.md) on that sequence. Repeating the same selected trajectory in every doublet slot is allowed. Take [the torus trajectory](torus.md), using (3) there for separated polynomial labels. For the quotient additionally impose injectivity and (8) for the representatives used. Restrict the observable statement to sums of regroupable external products of factor labels. A list may use a smooth joint test in all its variables, with the factor contact prescriptions wherever available. Include all same-factor internal contacts allowed by the stated inputs. For the torus take arbitrary elementary smears, or separated Wick labels. No distribution is pulled back to a coincident cross-factor diagonal just by multiplying point fields.

On this domain the normalized correlations converge to the **graded tensor product** with the regrouping sign. To verify the extension from decomposable to joint tests, localize the fixed test support inside a larger coordinate box by smooth cutoffs. In the separated case use a finite partition into boxes respecting the required margins. Expand the extended test in a smooth Fourier series on this product. Each coefficient decays faster than every power and each factor distribution is uniformly bounded on its supported tests by a fixed finite seminorm, by the assumed estimates or by distributional convergence and uniform boundedness. Consequently the product Fourier series is absolutely dominated on the given trajectory, in each of the two limits. For the sector error use (7) on the joint test directly. In particular the limit for the untwisted product does not require the quotient bound. The same assertions hold for the zero-class projection even without injectivity.

Reflection with reversal of odd letters gives precisely the graded tensor Hilbert space. On simple tensors the two reversals, in reflection and in regrouping, cancel on nonzero even pairings. A mismatch of parity in any factor gives zero there. Density follows from products of the individual positive-time words and the joint-test expansion. Semigroups and unitary translations tensor, so $H=\sum H_i$, $\mathbf P=\sum\mathbf P_i$, $H\ge|\mathbf P|$. The zero-energy projection is the product of the individual ones by the joint spectral theorem. In particular this construction requires no assertion that the interacting kernel is one dimensional.

Align the Pauli bases by fixed unitaries and denote the positive coefficients of the individual algebras by $a_i$, with $a_i=2$ in [Maxwell (6)](maxwell.md). For any desired common $a>0$ use
$$
 Q_\alpha=\sum_i\sqrt{a/a_i}
               \left(\prod_{j<i}(-1)^{F_j}\right)Q^{(i)}_\alpha .              \tag{9}
$$
Here the parity factors refer to the ordinary tensor presentation of the graded space. Different terms anticommute also with the other terms' adjoints. Thus on bounded total energy
$$
     \{Q_\alpha,Q_\beta^\dagger\}
       = a(\delta_{\alpha\beta}H+\sigma^j_{\alpha\beta}P_j),\qquad
               \{Q_\alpha,Q_\beta\}=0 .
$$
Each factor energy is bounded there by the total energy. The factor bounds therefore make the rows bounded on these cuts. Truncating in total energy proves closure on maximal spectral domains, gives the Hilbert adjoints and the common invariant smooth domain $\bigcap_n D(H^n)$ as in [Maxwell section 3](maxwell.md#3-four-charges-on-a-common-dense-domain). The total current is the sum of the individual currents with exactly the coefficients of (9). Move each enclosing odd insertion past earlier factor words to recover the parity signs. This proves the enclosing action on the indicated labels, including the spectator identities. Consequently the [physical state BV result](physical.md#2-state-complex-and-a-bounded-contraction) applies with one set of rigid ghosts. Separate extra supersymmetries of decoupled factors are not required in (9).

For $U(2)$ the conclusion concerns the **sum** (3) along (8) and the specified neutral local sector. Observables distinguishing global line spectra, a comparison with a different $U(2)$ Wilson action, noncentral charged matter and an interacting $SU(N)$ input for $N>2$ are outside this theorem. For general compact connected groups the finite central-cover calculation (1)–(3) remains valid. It identifies which additional simple factors and which unsuppressed sectors would have to be supplied.
