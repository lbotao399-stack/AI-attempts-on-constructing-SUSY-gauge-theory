# Conditional massless box comparison with directional inverse moments

Issue #305, adjoint overlap, C14. Li Botao, operator. OpenAI Codex, derivation. Integration input `9c31e6a2c85e06c1147e337a1ae940f5971ff019`.

Use the original thermal box and product Haar fiber of the [massless box theorem](massless_box_source_normalization.md). For a box of side $L$, include every closed-box edge in the mark and the terminal tree cut. The supported reference $U_0$ agrees with the frozen data and has invertible overlap $D_0$. Write $R_0(z)=(z-H_0)^{-1}$ for its Hermitian Wilson resolvent. Use the contour $|z-4|=7/2$, the endpoint projection $P_e$ and the cut-tree projection $P_{\mathcal W}$ from the [directional comparison](directional_massless_source_moments.md). Fix $1/2\le p\le1$ and $A\ge1$. The hypotheses are
$$
 \sup_{\substack{e\ \mathrm{closed\ box\ edge}\\z\in\Gamma}}
 \|\,|D_0|^{-p}R_0(z)P_e\|_{\rm HS}\le A,\qquad
 \|\,|D_0|^{-p}P_{\mathcal W}\|\le AN^p .
$$
The absolute value is the positive square root of $D_0^*D_0$. For sufficiently small $c_A>0$ independent of $L,N$, require
$$
 E_{\rm box}(U_0)\le\tfrac14c_A L^{-2-4(1-p)/p},\qquad
 L^{6+4(1-p)/p}\log\beta=o(\beta).
$$
Then the full terminal source integral is at most $C_{A,r}$ times the ordinary massless vacuum integral on this exterior, where $r=12\cdot32^4$ is the terminal rank. The original comparison takes $N=32b$, $b=3^j$, $j\ge1$, and $\beta/\log N$ in a fixed compact positive interval. The width exponent is ten for first inverse moments and six for second inverse moments.

## Estimate on the closed box

Set $q=1-p$ and let $P$ be the projection onto the union of endpoints of the $M\le C L^4$ box edges. Summing squared columns gives $\||D_0|^{-p}R_0(\bar z)P\|\le A\sqrt M$. For a unit input vector supported on these endpoints, apply Hölder to the spectral measure of its image under $R_0(\bar z)$. Taking the adjoint yields
$$
 \|P R_0(z)|D_0|^{-q}\|
 \le \|R_0(\bar z)P\|^{1-q/p}
       \||D_0|^{-p}R_0(\bar z)P\|^{q/p}
 \le C_A M^{q/(2p)}.
$$
The endpoint cases use the zeroth or full moment directly. For any changed filling put $\Delta H=H(V)-H_0$ and let $\|\delta\|_2^2$ be the sum of squared fundamental link chords from $U_0$. In each input site column of $\Delta H$ there are at most eight hops, each bounded by twice its edge chord. Each edge occurs twice. Since chirality commutes with $|D_0|$,
$$
 \||D_0|^{-p}\,\mathrm{chir}\, R_0(z)\Delta H\|_{\rm HS}^2
 \le 8\cdot 4\cdot2 A^2\|\delta\|_2^2 .
$$
This is the column estimate of the [relative axial gauge proof](relative_axial_box_source_bound.md) with the stated power on the left. The two resolvent identities for $\Delta D=D(V)-D_0$ give
$$
 |D_0|^{-p}\Delta D|D_0|^{-q}
 =\frac1{2\pi i}\int_\Gamma |D_0|^{-p}\,\mathrm{chir}\,R_0(z)\Delta H
 [1+(z-H(V))^{-1}\Delta H]P R_0(z)|D_0|^{-q}\,dz .
$$
Here $\Delta H=P\Delta H P$, the admitted Wilson resolvents are uniformly bounded on $\Gamma$, and $\|\Delta H\|\le C$ by the finite stencil. The integrand therefore gives
$$
 \||D_0|^{-p}\Delta D|D_0|^{-q}\|
 \le C_A M^{q/(2p)}\|\delta\|_2 .
$$

Write $k=2+4q/p$. If $E_{\rm box}(V)\le c_A L^{-k}$ and $c_A\le1/20$, the sum of the two box energies is at most $1/(16L^2)$. The boundary-fixed relative axial gauge $g$ then gives
$$
 \|\delta\|_2^2\le70 L^2[E_{\rm box}(V)+E_{\rm box}(U_0)] .
$$
Use $V^g$ in the preceding operator estimate. Its right side is at most $C_A L^{1+2q/p}\sqrt{E_{\rm box}(V)+E_{\rm box}(U_0)}\le1/2$ upon decreasing $c_A$. This gauge comparison uses all closed-box edges, including frozen ones. The polar unitary $U$ of the normal operator $D_0$ commutes with $|D_0|$. Hence the exact inverse, in its required order, is
$$
 D(V^g)^{-1}
 =|D_0|^{-q}[U+|D_0|^{-p}(D(V^g)-D_0)|D_0|^{-q}]^{-1}|D_0|^{-p}.
$$
Every column of the actual terminal mean adjoint $Q_b(V^g)^*$ is in $\mathcal W$ by the tree cut. Spectral Hölder gives $\||D_0|^{-q}P_{\mathcal W}\|\le(AN^p)^{q/p}$. Coisometry and the inverse identity give
$$
 \|Q_b(V^g)D(V^g)^{-1}Q_b(V^g)^*\|
 \le 2 A^{1+q/p}N .
$$
Gauge covariance and the rank-$r$ determinant lemma bound the ratio of the original densities by $(c_b+64 A^{1+q/p})^{r/2}$, since $c_b=(1-b^{-1})/2$ and $t=(bc_b)^{-1}$. This controls the low-energy integral on the original fiber.

## Complement in vacuum units

For each normalized endpoint column $v$, spectral Hölder gives
$$
 \||D_0|^{-1/2}R_0(z)v\|
 \le\|R_0(z)v\|^{1-1/(2p)}
      \||D_0|^{-p}R_0(z)v\|^{1/(2p)}.
$$
The endpoint rank is fixed. On the terminal subspace the same argument gives $\|P_{\mathcal W}|D_0|^{-1}P_{\mathcal W}\|\le A^{1/p}N$. Thus the arbitrary-filling upper bound and the real-ray vacuum denominator bound in the [directional comparison](directional_massless_source_moments.md) apply, with the summed mark at most $C_A L^4$. All affected plaquette chords on the reference are inside the positive inner collar upon decreasing $c_A$. The lower product balls cost $C L^4(1+\log\beta)$ in Haar and collar factors. On those balls the Wilson action changes in the exponent by at most $C\sqrt{\beta L^4 E_{\rm box}(U_0)}+C L^4$. Above the threshold the energy difference from the reference is at least $3c_A/(4L^k)$. The logarithm of the high-energy integral in vacuum units is consequently at most
$$
 -\frac{3c_A\beta}{4L^k}
 +C_{A,r}(1+L^4\log\beta)
 + C\sqrt{\beta L^4 E_{\rm box}(U_0)} .
$$
After division by $\beta/L^k$, the two positive terms vanish by $L^{k+4}\log\beta=o(\beta)$ and $L^{(k+4)/2}/\sqrt\beta\to0$. This proves the conditional estimate, including singular high-energy fillings. At zero common gauge weight both raw integrals vanish. The fixed terminal algebra comparison transfers the estimate to its coordinate words with bounded spectators. A positive lower probability of the qualifying exteriors under the complete terminal measure remains open.
