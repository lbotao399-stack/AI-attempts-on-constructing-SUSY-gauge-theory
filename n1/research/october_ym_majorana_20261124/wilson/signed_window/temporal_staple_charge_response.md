# The exact temporal-link mass response in a physical local color sector at arbitrary vanishing sea mass

Human operator Li Botao. Calculation by OpenAI Codex. Use the temporal-axis version of the [partial Wilson link integration](one_link_axial_scalar.md) on the even thermal cubic torus, so the marked links have even *spatial* parity. Work at $\beta=4/g^2=4\log N/K$ and any real sea mass $m_N\to0$. At one marked temporal link $e$ let $t_e$ be $\beta$ times the length of its six-staple quaternion sum. Let $P_j$ be the projector onto local color spin $j=0,1,2$ in the six-mode canonical Fock fiber at its vertex, on the original physical electric cut. Use the signed thermal trace for every expectation. Then for the literal adjoint-hop attenuation $1-\kappa(t_e)=1-I_3(t_e)/I_1(t_e)$ of the integrated quadratic Wilson action,
$$
 \lim_{N\to\infty}\beta\,
 \frac{\langle P_0[1-\kappa(t_e)]\rangle}{\langle P_0\rangle}=\frac23,
 \qquad \liminf_{N\to\infty}\langle P_0\rangle\ge\frac18 .       \tag{1}
$$
This uses the full unquenched sea, also at the negative one-loop mass beyond the accretive interval. Both endpoints receive half this attenuation in the local Dirac scalar. The local projector here is a specified physical insertion in the canonical trace.

**Exact identity with a positive transfer.** For the spin-$j$ channel define $\kappa_j(t)=I_{2j+3}(t)/I_{2j+1}(t)$ by continuity at zero. It is the ratio of the Haar multipliers in the top spin $j+1$ of an added adjoint hop and the input spin $j$. In particular $\kappa_0=\kappa$. In the [canonical physical transfer and local color rotation](physical_running_force.md) leave the local Gauss integral at this temporal link explicit on the electric cut. This follows by inserting the local Haar projector in the thermal trace, which is already on the physical subspace, and changing the spatial link variables at this vertex. The local projector $P_j$ commutes with Gauss, all electric convolutions and their independent stiffness changes. At fixed exterior the only dependence on this group variable $h$ is $e^{t_e\operatorname{Re}(hQ_e^{-1})}$ times the local Fock rotation, up to the common Wilson constant $e^{-6\beta}$. Orientation reversal takes both matrices to their inverse and does not change the following scalar factors. On $P_j$ its Haar integral is $k_j(t_e)\rho_j(Q_e)$ with $k_j(t)=2I_{2j+1}(t)/t$ and with multiplicity copies kept. The polar staple $Q_e$ is as in the spatial calculation; at zero staple the original integral supplies its continuous value. Inserting the gauge-invariant exterior multiplier $1-\kappa_j(t_e)$ therefore replaces $k_j$ by $k_j(1-\kappa_j)$.

The modified Bessel recurrence and its integrated derivative give the exact identity
$$
 k_j(t)(1-\kappa_j(t))=4(j+1)\int_0^1 r^{2j+3}k_j(rt)\,dr,
 \qquad \int_0^1r^{2j+2}I_{2j+1}(rt)\,dr=I_{2j+2}(t)/t.
$$
Scaling all six original temporal plaquette stiffnesses to $r\beta$ preserves $Q_e$ and makes precisely this radial substitution. Restoring each Wilson additive constant contributes $e^{-6\beta(1-r)}$. Thus, writing $\omega_{\rm el}$ for the positive original electric thermal state and $d_i$ for the six incident spatial-link representation dimensions, one has the genuine normalized identity
$$
 \langle P_j[1-\kappa_j(t_e)]\rangle
 =4(j+1)\int_0^1 r^{2j+3}e^{-6\beta(1-r)}
 \omega_{\rm el}\!\left(P_j\prod_{i\ {\rm star\ bonds}}
 \frac{\lambda_{d_i}(r\beta)}{\lambda_{d_i}(\beta)}\right)dr,
 \qquad \lambda_d(x)=2e^{-x}I_d(x)/x .                              \tag{2}
$$
All marked spin projectors and electric multipliers commute and have nonnegative product. In particular the right side is nonnegative even when the original Euclidean Pfaffian takes both signs. No bound on the absolute gauge measure is involved. To interpret the top-spin claim directly, attach an adjoint row to $\rho_j(h)$ and project $V_j\otimes V_1$ to its spin-$j+1$ summand at one end. Multiply the adjoint output by $\rho_1(Q_e)^{-1}$ and take its partial trace. After Haar integration this equals $k_{j+1}(t_e)\rho_j(Q_e)$ times the factor $(2j+3)/(2j+1)$ from the partial trace of the spin projector. Thus these are exact upper-channel coefficients. For $j>0$ the upper-channel observable differs from the gauge-only attenuation of the quadratic action.

**Asymptotic coefficient without a background inverse.** For $0\le r\le1/2$ the product of ratios in (2) is bounded by $C(1+\beta)^9$: each bond ratio is maximal at $d=1$ by monotonicity of successive Bessel ratios, $\lambda_1(r\beta)\le1$, and $\lambda_1(\beta)\ge c(1+\beta)^{-3/2}$ by its Haar radial integral. This part is exponentially small. For $1/2\le r\le1$ the same [reduced-coupling bound](temporal_plaquette_transfer.md) gives each ratio at most $2^{3/2}$. With $z=\beta(1-r)$ the [electric logarithmic-derivative and energy estimates](physical_running_force.md) give
$$
 \omega_{\rm el}\left|\frac{\lambda_{d_i}(r\beta)}{\lambda_{d_i}(\beta)}-1\right|
 \le C z\,[1+(N^{-1}+N^{-4})\log\beta]/\beta .
$$
Indeed integrate the derivative bound on $[r\beta,\beta]$, use the common upper bound on the ratio to convert log difference to absolute difference, and take the positive electric mean. Telescoping six factors permits multiplication by $P_j$ of norm one. Hence, uniformly for all $j$ and sufficiently small signed bare masses on the cubic sequence,
$$
 \left|\beta\langle P_j[1-\kappa_j(t_e)]\rangle
    -\frac{2(j+1)}{3}\omega_{\rm el}(P_j)\right|\le C/\beta .      \tag{3}
$$
This uses $\int_0^\infty e^{-6z} dz=1/6$ and the error from $(1-z/\beta)^{2j+3}$ is $O(z/\beta)$. It in particular measures the sum of all three upper-channel responses divided by their respective $j+1$, with limiting coefficient $2/3$ on the complete Fock space.

**The singlet has nonvanishing weight.** With $X=K_{\rm el}^{1/2}A$, $A=(vF)^{1/2}$, the electric and spatial transfers are $XX^*$ and $X^*X$. Cyclicity and $[P_0,K_{\rm el}]=0$ give $\omega_{\rm el}(P_0)=\omega_{\rm sp}(F^{1/2}P_0F^{-1/2})$. The spin projector is a finite local canonical polynomial. The [equal-time canonical convergence](signed_slice_gluino_hierarchy.md) and its [bounded conjugated-row approximation](signed_multitime_gluino_singlets.md) apply at every vanishing bare mass. In the flat vacuum the free transfer leaves the state invariant under this conjugation. Equivalently the identity holds in each finite free thermal trace and then in the local vacuum limit. Thus its limit exists and is the singlet probability in the reduced free quasifree state on the six local coherent modes.

For clarity this probability has a universal lower bound. The real Majorana covariance on the twelve local canonical generators commutes with the common adjoint $SO(3)$ action, and hence is the identity on the three real colors tensored with a real skew $4\times4$ matrix on the two coherent modes and their two real halves. Real orthogonal normal form of that matrix (allow either sign of each $2\times2$ block) gives two independent occupation probabilities $p_1,p_2\in[0,1]$, each repeated across the three colors. The same orthogonal change on every color commutes with rotations; the quasifree Wick rule gives the independent number distributions. For each of the two triplets its vacuum and filled state are singlets with combined probability $q_i=p_i^3+(1-p_i)^3\ge1/4$, and its one- and two-particle spaces are two copies of spin one. The reduced state on those spaces is scalar within each copy by the independent equal occupations. The product of two spin-one multiplets has one singlet in dimension nine. The singlet probability is thus exactly
$$
 q_1 q_2+(1-q_1)(1-q_2)/9\ge(1/4)^2+(3/4)^2/9=1/8 .
$$
The inequality follows by monotonicity in each $q_i$ throughout $[1/4,1]$.
In particular (3) at $j=0$ proves (1) with an actual finite denominator in the interacting theory. This establishes one nonvanishing physical insertion at every vanishing signed sea mass. The other Fock sectors of the literal quadratic mass $1-\kappa_0$, and the remaining gauge integrations in a fixed-physical-distance Ward mass condition, require further estimates.

## Both incident links, an exact negative scalar zero and a physical-time insertion

Choose a spatial site of the selected parity. Write $e_-,e_+$ for its two temporal links incident at one chosen time and put $P_0$ at both adjoining electric cuts. The two projectors are inserted in their original time order, denoted below by brackets with a subscript $00$ after division by their joint expectation. The actual residual scalar of the partially integrated quadratic action at this site is
$$
 \delta m(x)=\tfrac12[1-\kappa(t_{e_-})]+\tfrac12[1-\kappa(t_{e_+})].
$$
For **every** $m_N\to0$,
$$
 \lim_{N\to\infty}\beta\langle\delta m(x)\rangle_{00}=\frac23 .   \tag{4}
$$
There is a real finite-cutoff solution of $m_N+\langle\delta m(x)\rangle_{00,m_N}=0$, and its bare parameter can be chosen with $\beta m_N\to-2/3$, equivalently $m_N/g^2\to-1/6$. This is a local renormalization condition on the actual partial-action scalar. Its order-$g^2$ cancellation persists in its projected axial Ward insertion at fixed physical time separation in the following sense.

Let $D_j$ be the bounded positive electric operator given by the right side of (2) before taking the state (including its $P_j$). In the original trace this is exactly the electric-cut representative of the projected observable, with other bounded insertions in their own positions. This follows from the same one-link Haar integration with all remaining matrix factors held fixed. The six-bond ratios and the large-$\beta$ bounds used to prove (3) give
$$
 \|\beta D_j\|\le C,\qquad
 \omega_{\rm el}\!\left[(\beta D_j-\tfrac23(j+1)P_j)^2\right]\le C/\beta .
 \tag{5}
$$
Here the second expression denotes the mean of the **operator square**. On $r\ge1/2$ the ratio product is bounded uniformly and its difference from identity therefore has mean square at most a constant times its mean absolute difference, at most $Cz/\beta$ by (3)'s proof. Integrating with $e^{-6z}dz$ and Cauchy–Schwarz gives (5). The integral from $r<1/2$ is exponentially small in operator norm. The deterministic difference from $r^{2j+3}$ gives an $O(\beta^{-1})$ operator error. These estimates retain the actual interacting electric thermal density $\rho$ normalized to trace one.

For a bounded selfadjoint electric error $E$ and $0<h\le1/2$, one-sided Schatten interpolation gives
$$
 \|\rho^h E\|_{S_{1/h}}
 \le \|E\|^{1-2h}\,[\operatorname{Tr}(\rho E^2)]^h.
$$
Interpolate $\rho^{z/2}E$ between the operator norm and its Hilbert–Schmidt norm, or use finite spectral truncation first. The adjoint gives the same result for $E\rho^h$. Thus (5)'s replacement in the cyclic trace has error at most $C\beta^{-h}$ times the product of the norms of the other physical insertions whenever *one* empty adjacent transfer gap has length at least $hN$. Assign the remaining transfer powers their usual Schatten exponents, whose reciprocals sum to $1-h$. With spatial and electric cuts interleaved, the polar factor of $K_{\rm el}^{1/2}A$ gives the same empty half transfers and unitarily conjugates the electric operators, preserving (5) in its corresponding thermal state. Any harmless half-step can be absorbed by decreasing a fixed $h$ once.

Both adjacent-cut markers have a long empty gap on their respective exterior sides. Their unweighted joint expectation is bounded below by $\omega_{\rm el}(P_0)^2$. Indeed in an eigenbasis of the positive thermal density their two-point trace is $\operatorname{Tr}(\rho^{1-1/N}P_0\rho^{1/N}P_0)$, a sum of nonnegative terms, with diagonal at least $[\operatorname{Tr}(\rho P_0)]^2$ by scalar Jensen. Its limit inferior is at least $1/64$. Substituting (5) once for the $e_-$ term and once for the $e_+$ term proves (4). The joint expectation and the numerator are continuous functions of the real bare mass at fixed finite cutoff, by the original positive canonical transfer and bounded kernel integrals. On compact subsets of $\beta m$ the convergence in (4) is uniform by the arbitrary-sequence statement. The intermediate value theorem at any two endpoints bracketing $-2/3$ in those units gives the stated root and forces that limit for every zero in this bracket.

More explicitly, put the genuine on-site pseudoscalar $P(x)=\bar\lambda(x)\gamma_5\lambda(x)/2$, with its joint coherent map, between these cuts. Let $O_1,\ldots,O_l$ be any bounded physical transfer insertions with both empty gaps exterior to the two-cut cluster at least $\epsilon N$ for fixed $\epsilon>0$. Apply the preceding one-sided bound to each scaled error in the two summands. The unchanged local pseudoscalar is a bounded physical insertion at its specified position, independently of the spatial volume. Thus, at the above bare zero, in the physical measure with the two projectors inserted,
$$
 \left|\left\langle\beta\,2[m_N+\delta m(x)] P(x)
             \prod_i O_i\right\rangle_{00}\right|
 \le o(1)\prod_i\|O_i\| .                                           \tag{6}
$$
The sum uses one changed cut at a time and retains the other projector. Its denominator is the bounded-below physical joint weight. In particular (6) controls this part of the original local axial variation against bounded probes at positive physical time separation. The higher-fermion vertices of the partially integrated action, the variation of its weighted covariant differences and the unprojected two-source Ward denominator have independent contributions. Equation (6) controls the stated scalar insertion, without identifying this bare zero with the complete physical critical mass.
