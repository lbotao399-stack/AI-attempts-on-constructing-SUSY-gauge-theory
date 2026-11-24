# Spatial-volume independent comparison of the full static trace

OpenAI Codex, Wilson agent for Li Botao. In the original thermal Wilson–Majorana theory take $|m|\le1/2592$, $\beta\ge2$, time period $n\ge2$, and any three spatial periods at least three. For $q$ static adjoints at any sites, including repeated sites, the charged and neutral traces in the same hopping normalization obey
$$
 0<Z_q/Z_0\le \exp\{C_q n[1+\beta+\log(1+n)]\}.                 \tag{1}
$$
The constant is independent of all periods. In particular at fixed $n,\beta$ this controls arbitrary spatial volumes, with the original thermal spin structure. The logarithmic cubic refinement gives $\log(Z_q/Z_0)\le C_{q,K}N\log N$ at $m=-b_1K/\log N$. A cutoff-independent ratio on this refinement is still open.

**Arbitrary neutral electric moments.** In the actual neutral thermal state $L^n/Z_0$, with $L=K^{1/2}vF K^{1/2}$ on the invariant Hilbert space, sample a uniformly chosen spatial bond and write $j$ for its electric spin. For every integer $p\ge2$,
$$
    (\mathbb E j^p)^{1/p}\le C(1+\beta+p)^2 .                       \tag{2}
$$
Use the [high-component transfer estimate](signed_electric_casimir_tail.md), equation (3) there. Its proof up to that equation uses the compression inequality at time period $n$, the bounded degree of the spatial graph, and the local slice comparison. It applies for each rectangular box here. For a connected component $S$ of $j_e>J$ with assigned spins and exterior neighboring spins at most $J$, write $s=|S|$, $H_S=\sum_{e\in S}(j_e-J)$ over its bonds, and $\theta_J=2\log(4J/\beta)$. For an integer $J\ge A(1+\beta)^2$ with a numerical $A$, the probability of this event is bounded by
$$
 \exp\{C[\beta+\log(2+J)]s-\tfrac12\theta_J H_S\},
 \qquad \theta_J\ge1,\quad \log(2+J)\le C\theta_J .                \tag{3}
$$
Choose a numerical $D$ sufficiently large. Whenever $H_S>D(\beta+p)s$, (3) is bounded by
$$
    (2+J)^{-(p+3)s}e^{-C_1 s-\theta_J H_S/4} .                     \tag{4}
$$
Here $C_1$ may absorb the number of connected shapes of size $s$ rooted at a given bond, at most $C_2^s$ by a doubled spanning-tree traversal. The sum over positive half-integer excesses on a fixed shape of $(1+H_S)e^{-\theta_JH_S/4}$ is at most $C_3^s$ by the convergent geometric series and its first moment. Summing the anchored bounds (4), then averaging over all root bonds, controls the expected total excess per bond from these components by $C(2+J)^{-p-3}$. Each component contributes its total excess by assigning $H_S/s$ to each of its bonds. All other components contribute at most $D(\beta+p)$ times their fraction of marked bonds. Hence
$$
 \mathbb E(j-J)_+\le D(\beta+p)\Pr(j>J)+C(2+J)^{-p-3}.             \tag{5}
$$
All constants so far are independent of $p$. Put $h=\lceil 4D(\beta+p)+1\rceil$. Markov's inequality in (5) bounds $\Pr(j>J+h)$ by $\Pr(j>J)/4+C(2+J)^{-p-3}/h$. Choose an integer $R\ge A(1+\beta)^2$ with $R\ge 2(p+1)h$ and $R\le C'(1+\beta+p)^2$, raising the numerical constant to absorb the last error. At $J=R+kh$, $k=0,1,\ldots$, induction gives $\Pr(j>J)\le(R/J)^{p+1}$: the error is at most $(R/J)^{p+1}/4$ and $(1+h/J)^{p+1}<2$. Monotonicity then gives $\Pr(j>u)\le2(R/u)^{p+1}$ for all real $u\ge R$. Integrating $pu^{p-1}$ against this tail proves (2). Spatial translations imply that each specified bond has moment at most $3\mathbb E j^p$, since all three orientations have equal bond counts. Cubic rotation symmetry is unnecessary.

**Moving the moment to the neutral trace.** At each charge choose a simple spatial square based at its site. Cut the magnetic plaquettes and both spatial gluino hoppings incident to the union of their bonds, in each time slice, as in the [single-loop comparison](static_loop_clipping.md). The two cut-to-original form comparisons cost $e^{C_q(1+\beta)n}$ together. In the cut model fix the spins on all these bonds. For a single charge the loop construction increases by one every square spin at most the smaller of the two incident spins at its root. In the decomposition by exterior representations this preserves every uncharged Gauss triangle and realizes the same exterior spin at the root after removing its adjoint. The removed intermediate coupling has at most three choices. The map has at most sixteen preimages. This comparison holds after every other cut bond label is fixed: those projectors are gauge invariant and commute with the cut exterior transfer. It can therefore be iterated even if selected squares coincide or share edges. At each step the exterior includes every other charge still present. The electric factors are their original $n$th powers. Along the successive maps every altered spin increases, and each step changes at most four spins by one.

Write $\boldsymbol l$ for the final uncharged list of spins on the union and $P_{\boldsymbol l}$ for its joint projection. Each Bessel eigenvalue ratio for a change $j\mapsto j+1$ is at most $C[1+(j+2)/\beta]^2$. The multiplicity cost per step including preimages is at most 48. Thus
$$
 Z_q^{\rm cut}\le 48^q C^{4qn}\sum_{\boldsymbol l\;\mathrm{cut\ bond\ spins}}
 \left[1+(2+\max_e l_e)/\beta\right]^{8qn}
        \operatorname{Tr}\big[(P_{\boldsymbol l} L_{\rm cut}P_{\boldsymbol l})^n\big] .
$$
The thermal trace here is neutral. Compress the cut-to-original form inequality to each $P_{\boldsymbol l}$ and apply eigenvalue min–max. For the original neutral $L$, scalar Jensen on each unit eigenvector of $P_{\boldsymbol l}LP_{\boldsymbol l}$ gives
$$
 \operatorname{Tr}[(P_{\boldsymbol l}LP_{\boldsymbol l})^n]
       \le\operatorname{Tr}(P_{\boldsymbol l}L^n P_{\boldsymbol l}).
$$
The weighted sum is now bounded by $Z_0$ times an actual neutral one-slab moment. For $p=8qn$ the $p$th power of the maximum is bounded by the sum of the $p$th powers over at most $4q$ marked bonds. Equation (2), translation invariance in each bond direction, and the triangle inequality in $L^p$ give an upper bound $4q[C(1+\beta+p)^2]^p$ after dropping $1/\beta\le1$. Taking logarithms proves (1) for $q\ge1$; $q=0$ is exact. Strict positivity follows from the charged invariant trial state in the single-loop comparison. The moment bound uses the translation-invariant **neutral** thermal ensemble throughout.
