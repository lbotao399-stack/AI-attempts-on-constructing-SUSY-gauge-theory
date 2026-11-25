# Signed source normalization at the exact spatial Dirac threshold

On the original thermal Wilson lattice with $V=N^4$, $\beta=4\log N/K$, $K>0$, use the spatial coefficient $b_*$ of [the spatial Dirac–Maxwell calculation](critical_mass_spatial_dirac_signed_cost.md). Let $m\le0$, $t>0$ be any real sequences satisfying $\limsup\beta(t-m)\le b_*$. Then the full original signed vacuum $Z_m$ and its degree-$2k$ undivided source comasses satisfy
$$
 0\le\log\frac{\displaystyle\int e^{-\beta E}
            \max_{0\le k\le6V}t^kF_k(m)\,dU}{Z_m}
                           =o(V/\beta^{5/2}).
$$
In particular the sea mass $m=-b_*/\beta+o(\beta^{-1})$ is included at every $t=o(\beta^{-1})$, such as the original physical row-pair scale $N^{-1}$. If $b<b_*$ and $m=-b/\beta$, one can take the exact endpoint source amplitude $t=(b_*-b)/\beta$.

**Polar lift at a time slice.** Write $D_m=K-U_t$ where $K=I+D_s+m$ is the time-diagonal spatial Wilson block and $U_t$ is the unitary sum of its two oppositely directed, complementary temporal-spin shifts with the original seam. Thus $\operatorname{Re}K\ge(1+m)I$ and each slice block has a unitary polar decomposition $K=V_s|K|$. On that slice put
$$
 A=2(1+t-|K|)_+,\qquad K_\theta=V_s(|K|+\theta A),\quad 0\le\theta\le1 .
$$
Use the corresponding direct sums on spacetime. Since every spatial singular value is at least $1+m$, $\|A\|\le2(t-m)$. For $D_1=K_1-U_t$, left multiplication by $V_s^*$ gives
$$
  A+2tI\le2\operatorname{Re}(V_s^*D_1),\qquad
  V_s^*D_m=V_s^*D_1-A .
$$
Indeed $V_s^*U_t$ is unitary and $|K|-1-t+(1+t-|K|)_+\ge0$. Apply the [bordered contraction](critical_mass_contractive_cofactors.md) as a determinant inequality to the rotated matrices. Its proof only requires the displayed Hermitian inequality for the rotated comparison and the positive channel $A$. At unrestricted left and right singular frames it bounds $t^kF_k(m)$ by $|\det D_1|^{1/2}$ simultaneously for all $k$; unitary left rotation preserves the singular amplitudes and determinant modulus. Their pairing is needed only on the original Majorana matrix. This is valid also at its kernels.

**The modified local quadratic is a positive transfer insertion.** For the original spatial block, $K^*=\gamma_0 K\gamma_0$ and $K^\#=K$, where $X^\#=C^{-1}X^T C$ is charge transpose. The same real Wilson symmetries hold for $K_\theta$. For example $|K|^\#=|K^*|$ and $f(|K^*|)V_s=V_sf(|K|)$ for every real continuous $f$. Thus $(V_sf(|K|))^\#=V_sf(|K|)$, and its conjugation by $\gamma_0$ gives its adjoint by the same polar identity. Conjugation by $\gamma_5$ also gives its adjoint. These calculations show gauge covariance and the original reality and skew charge form at each slice. For fixed gauge history $|K|+A\ge(1+t)I$, so $K_1-sU_t$ is invertible for $0\le s\le1$. At $s=0$ the spatial blocks have positive real part, since $K_1-K=O(\beta^{-1})$ and $\operatorname{Re}K\ge1+m$. Straight interpolation to the identity fixes the positive Pfaffian there. Following the real Majorana path in $s$ proves $|\det D_1|^{1/2}=\operatorname{Pf}(CD_1)$ in the physical orientation.

To compare with the original signed vacuum, substitute the original coherent variables $\psi=v$, $\bar\psi=u^T\epsilon$ for the two temporal spin halves $u,v$. Charge skewness gives two skew pairing matrices and one mixed occupation matrix. The reflection involution $\Theta\psi=\bar\psi^T$, $\Theta\bar\psi=\psi^T$ with graded reversal fixes the spatial quadratic because $\gamma_0K_\theta^*\gamma_0=K_\theta$. Hence its exponent has the canonical form
$$
 -\bar\psi B_\theta\psi-\tfrac12\psi^T A_\theta\psi
              -\tfrac12\bar\psi A_\theta^*\bar\psi^T ,
 \qquad B_\theta^*=B_\theta,\quad A_\theta^T=-A_\theta .
$$
These coefficient matrices are obtained by fixed unitary spin changes, block compression, transpose and finite sums. Thus $\|B_\theta-B_0\|+\|A_\theta-A_0\|\le C\|A\|$ and $\|\partial_\theta B_\theta\|_1+\|\partial_\theta A_\theta\|_1\le C\operatorname{Tr}A$, with $\|\cdot\|_1$ the trace norm. The original $B_0=1+m+W_s$ on occupation slots is at least $1+m$, so all $B_\theta$ have a common positive gap and upper norm. The coherent Gaussian integration [in the original normalization, (2)](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) gives the full positive local Fock density $F_\theta=C_\theta C_\theta^*$ with
$$
 C_\theta=e^{-c^T A_\theta c/2}
            (\det B_\theta)^{1/2}\,\Gamma(B_\theta^{-1/2}).
$$
Here $c$ is the canonical annihilation column and $\Gamma$ is the full exterior second quantization. The same coherent integral applies to this general Hermitian $B_\theta$ and skew pairing: commute the annihilation pair on the left and the creation pair on the right out of the coherent integral, then evaluate the remaining positive number-conserving Gaussian by a unitary diagonalization.

The relative derivative obeys $\|C_\theta^{-1}\partial_\theta C_\theta\|\le C\operatorname{Tr}A$. In the pair exponential any two annihilation quadratics commute. Conjugating its derivative by $\Gamma(B_\theta^{-1/2})$ changes its one-particle coefficient by bounded left and right factors. A pair with trace-class coefficient has Fock norm at most the coefficient trace norm by a rank-one singular expansion. For the occupation factor the logarithmic derivative is the scalar half-trace of $B_\theta^{-1}\partial_\theta B_\theta$ plus $d\Gamma(B_\theta^{1/2}\partial_\theta B_\theta^{-1/2})$. The inverse-square-root resolvent integral and the common positive gap bound its one-particle trace norm by $C\|\partial_\theta B_\theta\|_1$; $d\Gamma$ costs at most that trace norm on full Fock space. It follows that $-C(\operatorname{Tr}A)F_\theta\le F_\theta'\le C(\operatorname{Tr}A)F_\theta$. After common electric conjugation and neutral restriction, differentiating the positive thermal trace gives $|\partial_\theta\log Z_\theta|\le C N\mathbb E_{\theta,\rm slice}\operatorname{Tr}A$. This estimate allows the original pair shears to vary.

**The depth at the spatial edge.** At each slice
$$
 \tfrac12(K^*K-I)=(1+m)W_s+\tfrac12D_s^*D_s+m+\tfrac12m^2 .
$$
Let $G=W_s+D_s^*D_s/2$. If $|K|\le1+t$, its spectral subspace has Rayleigh quotient for $G$ at most $[t-m+(t^2-m^2)/2]/(1+m)$. Thus min–max and the heat trace of $W_s$ bound its rank deterministically by $C(1+N^3\beta^{-3/2})$. Since the depth per retained singular value is at most $t-m$, the per-site log pressure between any two interpolations differs by at most $C\beta^{-5/2}$. The same bound holds after any common bounded real spatial gauge tilt. The original convex pressure secants and trace-defect test consequently give the true finite-box spatial Maxwell law at every interpolating sequence $m,\theta$.

For each fixed $b'<b_*$ the rank of the full spatial projection of $G$ up to $b'/\beta$ has expectation $o(N^3\beta^{-3/2})$ uniformly in those positive slice marginals. The constrained spatial box calculation in [the signed strip proof](critical_mass_spatial_dirac_signed_cost.md) applies at $q=1/2$ itself: the stationary minimization and dual bounds only require $0<q<\infty$. Equivalently compare $G\ge W_s+qD_s^*D_s$ to any strict $q<1/2$ whose coefficient exceeds $b'$. Its finite-box Markov and heat-projection argument gives the asserted expected count.

Fix $\eta>0$. The even smaller spatial singular subspace $|K|\le1+t-\eta/\beta$ has the preceding Rayleigh upper with $t$ decreased by $\eta/\beta$. Its scaled value is at most $b_*-\eta/2$ at large $N$; a negative upper gives zero dimension. Its contribution to $\operatorname{Tr}A$ is therefore $o(N^3\beta^{-5/2})$. Every remaining depth is at most $\eta/\beta$, and their number has the deterministic bound just obtained. The limiting scaled mean trace is at most $C\eta$. Send $\eta\downarrow0$ and integrate the transfer derivative to get $\log(Z_1/Z_m)=o(V\beta^{-5/2})$. The fieldwise maximum is bounded by the comparison Pfaffian, and retaining degree zero gives the signed lower. The cutoff-independent C14 normalization at the Ward-selected mass remains open.
