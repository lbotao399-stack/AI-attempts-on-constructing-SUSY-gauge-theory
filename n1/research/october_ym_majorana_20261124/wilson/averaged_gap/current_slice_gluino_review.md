# Independent check of the physical-current gluino cut

Issue 149, B08.3. For the [slice gluino calculation](current_slice_gluino.md), I checked the canonical pressure normalization, the placement of the matter spin relative to the electric square roots and the coefficient of the first force correction. The fixed positive mass uses its own massive free state. On the strict negative running strip the limiting free state is massless.

Write $T=A K A$ in the potential cut with $A=(vF)^{1/2}$, the spatial gauge weight $v$, original positive canonical Fock density $F$ and electric convolution $K$. At each spatial field put $q=\|F\|$ and $D=qF^{-1}$. Both $D$ and $D^{1/2}$ preserve the physical space. In a potential midpoint column pull half an ordinary neutral step from each side of $D$. The positive full-step insertion $T^{1/2}DT^{1/2}$ has exactly the same nonzero spectrum as
$$
 D^{1/2}TD^{1/2}=(qv)^{1/2}K(qv)^{1/2}.
$$
Thus its Schatten-$N$ norm is the $N$th root of the canonical partition $Z(qI)$, including the original gauge projection and Fock trace. If $p(s)=v_0^*G_\sigma(s)v_0$ is the unmodified Gram in a Euclidean unit plane direction $v_0$, the [complete-current rectangular bound](positive_current_electric_casimir.md) and Jensen give
$$
 0\le N^{-3}\mathbb E_{s,v_0}(\log q-\log F)
 \le N^{-3}\log(CN^{C_K}/p(s))
      +N^{-4}\log[Z(qI)/Z(F)]=o(1).
$$
The first term uses the physical directional floor at $s=t+O(1)$. In the second, the extra static Fock trace of the scalarized model costs at most $6\log 2/N$ per four-volume. The [canonical pressure proof](../signed_window/signed_slice_gluino_hierarchy.md) gives the free massless cancellation as $m\to0$. At fixed $m=1/2592$ the [positive hopping comparison](../signed_window/positive_mass_pressure_hopping_review.md) gives the free *massive* original pressure. The tilted $q$ law has intensive mean gauge defect $O_m(1/\beta)$ by stiffness halving. A uniform finite-word approximation of the canonical formula for $N^{-3}\log q$ gives its flat limit at that mass. For the finite flat slice, $q(I)^N\le\operatorname{Tr}F(I)^N\le 2^{6N^3}q(I)^N$ with the same canonical normalization. These facts dispose of both pressure terms without an extensive Fock eigenvector normalization.

Translation in the projected zero-momentum column makes each site's summed annihilator cost $N^{-3}\mathbb E(\log q-\log F)$ by the [canonical sum of squares](../signed_window/signed_slice_gluino_hierarchy.md). Its positive spatial marginal has mean plaquette defect $O(1/\beta)$ by the [one-plane potential tilt](current_incident_electric_magnetic.md). A fixed rooted tree filling makes the finite canonical rows converge to their flat values in mean square. Uniform functional calculus first approximates $\sqrt{(\log S)_+}$ in row norm, where $S$ is the finite-dimensional linear-row action of conjugation by $F$. The positive spectral rows of $\log S(I)$ then annihilate each limiting cyclic vector. At either limiting mass the determinant of $S(I,p)-I$ is real analytic in spatial momentum and nonzero at $(\pi,0,0)$, where the occupancy factors are $3+m,(3+m)^{-1}$. Its zero set has measure zero. The adjoint rows therefore span the orthogonal complement. The CAR fix every moment by vacuum reordering. For any sequence of whole-slice multipliers $0\le w_N\le1$ their weighted rooted states are dominated by this pure vacuum state in the subsequential limit, since gauge multiplication commutes with the rooted canonical words. The limit is its mass times that vacuum. This yields uniformity in the spectator and plane direction by the subsequence criterion. The bounded row approximations for $S^{\pm1/2}$ retain the original coherent contacts. This whole-slice total-variation conclusion is for **potential-slice gauge spectators**.

**Moving the actual kinetic matter spin.** Let $O$ be one of the bounded local spin projectors or its Casimir $j(j+1)$, acting only on the original six canonical modes at the vertex. It commutes with $K$ and with $v$. The full kinetic slab with this mark is precisely
$$
 A K^{1/2} O K^{1/2} A=A K O A
       =T Q,qquad Q=F^{-1/2}O F^{1/2}.
$$
The order matters because $Q$ need not be Hermitian. Let $h_L,h_R$ be the numbers of ordinary slabs on either side of this marked slab on the long arc at separation $u$, so $h_L+h_R+1=N-u-2$. Its potential word is $T^{h_L+1}Q T^{h_R}$. For the potential column $\Phi_s(z)=T^{(N-s-2)/2}T_z^*T^{(s-2)/2}$ define
$$
 s_L=N-2-2(h_L+1),\qquad s_R=N-2-2h_R .
$$
Their sum is $2u$. In Hilbert–Schmidt units with the original spin sum and $N^3 Z(F)$, the marked form in directions $z,w$ is $\langle\Phi_{s_L}(z),Q\Phi_{s_R}(w)\rangle$. The outside short powers now add to $u-2$ exactly. At the centered odd long arc $u=t\pm1$ the two lags are $u-1,u+1$. At $u=t$ the two possible placements give $t,t$ or $t-2,t+2$. All are true integer potential cuts. The transfer-ratio estimate gives
$\|e^{kM/2}\Phi_{t+k}(z)-\Phi_t(z)\|=o(1)\|\Phi_t(z)\|$ for these fixed displacements, with $M=\log(2593/2592)$ at positive mass and zero on the negative strip. The two scalar factors match the unmarked lag because $s_L+s_R=2u$.

Conjugation in $Q$ acts on a fixed finite local canonical polynomial by a bounded, uniformly row-local matrix $S^{-1/2}$. Thus $\|Q\|$ stays bounded although the full many-mode condition number of $F$ may grow with the spatial volume. The free local expectation is invariant under the conjugation: in the flat finite free trace $F(I)$ commutes with its own thermal density. Pass to the local limit with the same row approximations as above. Polarization and the column estimate give the scalar free value in relative Gram operator norm, also for distinct source directions.

**Color normalization.** In the reduced free local six-mode state the real Majorana covariance is the identity on adjoint color tensored with a real $4\times4$ skew matrix. Its orthogonal normal form gives local occupation probabilities $p_1,p_2$, each repeated across a color triplet. The weight of spin one in triplet $i$ is $h_i=3p_i(1-p_i)$. The three probabilities in the two-triplet product are
$$
 (1-h_1)(1-h_2)+h_1h_2/9,\qquad
 h_1(1-h_2)+(1-h_1)h_2+h_1h_2/3,\qquad 5h_1h_2/9 ,
$$
since two spin-one multiplets contribute dimensions $1,3,5$. This gives $\mathbb E[j(j+1)]=2(h_1+h_2)$. Using the six actual plaquette price limits $3/4$ and the factor $-4j(j+1)$ of the unit-three-sphere Laplacian, the limiting coefficient of the [first force correction](current_force_cumulants.md) is
$$
 \frac{3}{6}\,6\,\frac34+
   \frac{4}{6}\,2(h_1+h_2)
   =\frac94+4\big[p_1(1-p_1)+p_2(1-p_2)\big].
$$
The local free covariance for $p_i$ is evaluated at the corresponding limiting mass. For the additional singlet attenuation, the six reduced-stiffness factors are jointly bounded on $0\le r\le1$ by $C\beta^9$: each $I_d(x)/I_1(x)$ increases with $x$ by the product of adjacent positive monotone ratios, and $\lambda_1(x)\le1$, $\lambda_1(\beta)\ge c\beta^{-3/2}$. Near $r=1$ the disk bounds for the spin-projected product imply a uniform first derivative. In the radial Haar integral the constant term costs $\beta\int_0^1e^{-6\beta(1-r)}dr=(1-e^{-6\beta})/6$ and the Lipschitz remainder costs $O(1/\beta)$. The original factor $4(j+1)$ thus gives $2(j+1)/3$. The free singlet probability is at least $1/8$, which permits division in the singlet sector eventually. [Exact noncommuting transfer and occupation replay](check_current_slice_gluino.py)

**Evaluating the free occupations.** The [flat canonical row symbol](../signed_window/signed_slice_hierarchy_and_propagation_review.md) has diagonal two-spin blocks $(B+s^2/B)I_2$, $B^{-1}I_2$, where $B=1+m+\sum_{i\;\rm spatial\ axes}(1-\cos k_i)$ and $s^2=\sum_{i\;\rm spatial\ axes}\sin^2 k_i$ at spatial momentum $k$. Its off-diagonal block is odd under $k\mapsto-k$ and its square with its adjoint is $s^2 I_2/B^2$. The strict contracting spectral subspace gives the creating component of an original annihilator row, hence its squared length is the site occupation. By the two-eigenvalue spectral projector formula both diagonal spin entries of this projection are identical:
$$
 p_1=p_2=\frac{1-H(m)}{2},\qquad
 H(m)=\int_{[-\pi,\pi]^3}
    \frac{B^2+s^2-1}{\sqrt{(B^2+s^2-1)^2+4s^2}}\,
                          \frac{d^3k}{(2\pi)^3}.
$$
The off-diagonal block of the projector integrates to zero by oddness, so no anomalous local covariance remains. The massless ambiguity at $k=0$ has zero measure. Changing a canonical pair's occupation convention to its complement preserves $p_i(1-p_i)$. Writing $A(m)$ for the scalar force coefficient of (3) in the [two-source calculation](current_slice_gluino.md), this gives
$$
 A(m)=\frac{17}{4}-2H(m)^2,\qquad
 \frac{2364}{1000}<A(1/2592)<A(0)<\frac{2378}{1000},\qquad
 \frac{64}{10^6}\le A(0)-A(1/2592)\le\frac{88}{10^6}.
$$
The derivative in $m$ of the integrand of $H$ equals $8B s^2/[(B^2+s^2-1)^2+4s^2]^{3/2}$ and is strictly positive almost everywhere for $0\le m\le1/2592$. The displayed rational bounds use $128^3$ equal boxes on $[0,\pi]^3$, exploiting coordinate symmetry. With $x_i=1-\cos k_i$, the numerator is $m(2+m)+2(2+m)\sum_i x_i+2\sum_{i<j}x_i x_j$, monotone in every $x_i$. The normalized integrand increases in this numerator and decreases in $s^2$. Each $\sin^2 k_i$ has its extrema at the endpoints of each grid cell since $\pi/2$ is a grid point. Midpoint-free interval evaluation thus encloses both $H$ integrals by integer square roots and dyadic half angles. For their difference the same boxes bound the derivative over $0\le m\le1/2592$ and multiply by the mass interval, using the trivial bound one on the difference in the single box containing the origin. Multiplication by $2[H(0)+H(1/2592)]$ gives the last bounds. [Integer Brillouin enclosure](check_free_force_coefficient.py)
