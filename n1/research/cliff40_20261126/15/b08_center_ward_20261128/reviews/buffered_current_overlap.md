# A seven-site test for the complete physical current

Fix an original spatial site $x$. Let $P$ project onto configurations with all six canonical modes filled at $x$ and at its six nearest neighbors. Let $J$ insert this filled state on the seven sites into an arbitrary exterior Fock vector, so $JJ^\dagger=P$. Both maps respect local gauge transformations since each filled color triplet transforms by the determinant of an adjoint rotation. All gauge links remain variables. All statements below hold for $N\ge36$, $3\mid N$, $|m|\le1/2592$, and $\beta>0$.

## An isolated hole

Let $F_m^{\rm can}$ be the original Gaussian slice density. Write $F_{\rm ext}$ for the density given by the same finite Gaussian formula on the complete exterior Fock space, using the principal exterior submatrices of $B_m$ and $A_{\rm can}$. The Wilson formula gives $B_m=(m+4)I-\sum_{i\text{ spatial}}(T_i+T_i^\dagger)/2$ and $A_{\rm can}=i\sum_{i\text{ spatial}}(\epsilon\sigma_i)(T_i-T_i^\dagger)/2$. Both have range one. For any central canonical mode $r$,
$$
J^\dagger F_m^{\rm can}J=F_{\rm ext},
\qquad J^\dagger F_m^{\rm can}c_r J=0.                                      \tag{1}
$$
In the fixed hole basis built by successive annihilations on the filled state, the middle factor $\det B_m\,\Gamma(B_m^{-1})$ acts on $k$ holes by $\bigwedge^k B_m^T$. This is Jacobi's complementary minor identity with the canonical hole signs. The right pairing exponential annihilates pairs of holes. On $J$ it can use only exterior pairs. On $c_r J$ the isolated hole $r$ has no exterior partner in range and survives every term of that exponential. The same reasoning on the filled bra leaves only exterior pairs. A middle minor connecting this bra to the ket with hole $r$ then has an entire zero column $B_m^T[\mathrm{exterior},r]$. This proves (1), including arbitrary superpositions of spectator occupations.

For any original mode $s$, the two ordered source coefficients consequently obey
$$
J^\dagger c_s F_m^{\rm can}c_r J=0,\qquad
J^\dagger F_m^{\rm can}c_s^\dagger c_r J
=\delta_{sr}F_{\rm ext}.                                                    \tag{2}
$$
Inside the star, the first bra vanishes, and the CAR give the second identity. Outside the star, $c_s^\dagger$ maps a filled-star spectator into that same subspace. Apply (1) on the bra for the first order, and use $c_s^\dagger c_r=-c_r c_s^\dagger$ on the ket for the second. Thus (2) applies to the full spatial sum, including the original zero-momentum projection.

## Positive local overlap

Use the full middle differential expression in [the complete-current theorem, equation (5)](../../b08_complete_current_energy_20261128/integrated/complete_current_short_time_lower_bound.md). For every output spinor component $\alpha$, take its original magnetic CAR adjoint at $x$ on $J\psi$ as the one-hole test, exactly as in that theorem, equation (10). Here $\psi$ is any smooth gauge-covariant exterior wavefunction. The complete spin/color contractions make the resulting tests physical for a physical $J\psi$. Sum the real parts of the four pairings of the full middle expression between the filled bra $J\psi$ and those tests. By (2) the only surviving magnetic and electric sites are $x$. The original spin traces are $2$ for matching magnetic planes and colors, and $-2\epsilon_{ik\ell}$ for matching color and electric direction $\ell$ paired with magnetic plane $(i,k)$.

For a surviving real clover coefficient $f=F_{ik}^j(x)$, the direction $\ell$ differs from $i,k$, and $D_\ell^jf=0$ by the actual four paths. With $D=D_\ell^j$ the outgoing-left plus incoming-right Haar derivative, the product rule gives
$$
\operatorname{Re}\langle\psi,f\{D,vF_{\rm ext}\}\psi\rangle
=\int f\,D\!\left(v\langle\psi,F_{\rm ext}\psi\rangle_{\rm Fock}\right)dU=0.   \tag{3}
$$
The last equality uses Haar integration by parts. If the derivative hits the magnetic multiplier in the one-hole ket, its term is zero by $Df=0$. The derivative of the full density was included before compression. The complete real overlap is therefore
$$
2\int v(U)\sum_{\substack{1\le i<k\le3\\\text{spatial planes}}}
              \sum_{\substack{1\le j\le3\\\text{orthonormal colors}}}
 [F_{ik}^j(x;U)]^2
 \langle\psi(U),F_{\rm ext}(U)\psi(U)\rangle_{\rm Fock}\,dU.                 \tag{4}
$$

Take the spatial link $e=(x+\widehat{2},1)$ and any $\psi$ independent of $U_e$. Its endpoint $x+\widehat{2}$ belongs to the star, so $F_{\rm ext}$ is independent of $U_e$. In the $(1,2)$ clover exactly one leaf uses $e$, once. Conditional on the other links, its holonomy is Haar under independent normalized Haar integration of $U_e$. In the original color generators $-i\sigma_j/2$, that leaf contributes the components of $-(q_1,q_2,q_3)/2$ for its holonomy $q_0I+i\sum_{j\text{ color}}q_j\sigma_j$. On the unit three-sphere the coordinates have zero mean and squared mean $1/4$. The other three leaves contribute a fixed vector. Hence the Haar integral of the sum of the three squared color components is at least $3/16$.

Exactly four spatial plaquettes meet $e$. Their product of Wilson weights lies between $e^{-8\beta}$ and $1$. All other plaquette factors are constant in $U_e$. Applying these bounds respectively to (4) and to the unmarked form gives
$$
\boxed{\text{(4)}\ \ge\ \tfrac38 e^{-8\beta}
\int v(U)\langle\psi(U),F_{\rm ext}(U)\psi(U)\rangle_{\rm Fock}\,dU.}       \tag{5}
$$
At $\beta=4\log N/K_0$ the factor is $3N^{-32/K_0}/8$. This estimate retains every exterior fermion and integrates all exterior links in the same form on both sides.

## Original thermal powers

There is a nonzero physical off-diagonal block across the star boundary. Let $z$ be a star site adjacent to an exterior site $y$, with spatial bond from $z$ to $y$. On the complete one-hole states of any fixed spin, both outer pairing factors drop out of their matrix elements and the off-diagonal density block is $-\operatorname{Ad}(U_{zy})/2$ in the orientation transporting $y$ to $z$. Take the color profile at $z$ to be any nonzero spatial clover vector based at $z$, and the profile at $y$ its parallel transport from $z$. The colored one-hole row contracted with each profile is a physical vector. The first lies in $(I-P)$, the second in $P$, and their $vF_m^{\rm can}$ matrix element is
$$
-\frac12\int v(U)\,\|F_{12}(z;U)\|_{\rm color}^2\,dU<0.                   \tag{6}
$$
The strict sign follows from the single-link Haar variance above. The injection and dense range of the Wilson convolution $K^{1/2}$ hold in both invariant test subspaces, since it commutes with $P$ and with gauge rotations. Consequently the kinetic transfer $T=K^{1/2}vF_m^{\rm can}K^{1/2}$ also has $(I-P)TP\ne0$ on the physical space. In particular,
$$
PT^2P-(PTP)^2=((I-P)TP)^\dagger((I-P)TP)\ne0.                           \tag{7}
$$
Equation (7) rules out substituting the compressed transfer at every temporal slice by equality. The separated denominator still contains the full powers $T^{(s-2)/2}$ and $T^{(N-s-2)/2}$ flanking both complete marks. Estimate (5) controls a normalized central-slice form. A comparison for these powers and the original thermal partition $Z_N$ remains open.

[Original Gaussian density and shifts](../../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) · [Original clover paths and normalization](../../b08_complete_current_energy_20261128/integrated/sources/current_and_ward.md) · [Original physical trace](../../b08_current_comparison_20261128/temporal/complete_current_absolute_normalization.md)
