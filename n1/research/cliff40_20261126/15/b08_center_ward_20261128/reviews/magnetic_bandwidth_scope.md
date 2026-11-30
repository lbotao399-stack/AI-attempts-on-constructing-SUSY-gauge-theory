# Magnetic spectral weight at the prescribed time

Issue 149. Equations (6)–(11) of the [magnetic calculation](fixed_negative_magnetic_slice.md) apply to the original signed transfer. At the physical separation the sum of the two magnetic spin projections has the stronger lower bound
$$
 G_{+,BB}(N/3,0)+G_{-,BB}(N/3,0)\ge c g^2 A^{-N/3},
 \qquad |m|\le1/2592 .
$$
Here $A>1$ and $c>0$ are common to the mass interval and sufficiently large periods on the original running.

**Spin and time ordering.** The physical eigenvalues $\lambda_i$ give weights $w_i=\lambda_i^N/\operatorname{Tr}T^N$. For the two ordered magnetic rows $B_r$ in the appropriate spatial phase, set $R=\lambda_j/\lambda_i$ and assign it mass $(w_i+w_j)|(B_r)_{ij}|^2$, summed over the two outputs and the transfer states. Write $\nu$ for this measure and $M(t)=\int R^t(1+R^N)^{-1}\,d\nu$. The directed temporal hopping is $-\bar\psi_t\psi_{t+1}$ in Wilson units. The positive temporal-spin source uses the forward transfer ordering. The joint coherent coincident map is $B_rB_r^*$, including in the transposed spin block. For $p=(2l+1)\pi/N$, the finite geometric sum of $M(t)$ is $\int (1-Re^{-ip})^{-1}d\nu$. The exact identity $D_m^*=\gamma_5D_m\gamma_5$ gives $\widetilde G_{-,BB}=-\overline{\widetilde G_{+,BB}}$ at the *same* temporal and spatial momentum. Consequently the inverse transform gives, with the original exterior spin factor included,
$$
 \begin{array}{c|cc}
   & t=0 & 1\le t<N \\ \hline
 G_{+,BB}(t) & M(0) & M(t)\\
 G_{-,BB}(t) & -M(0) & M(N-t).
 \end{array}
$$
The second entry at separated time uses $e^{ipN}=-1$. The opposite spatial phase resulting from transposing a coherent row is incorporated in the row used for $M$. This table keeps the time-zero contraction in the Fourier sum. [Directed hopping (2), (3), (6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/continuum_20261124/all_slab_majorana_transfer.md) · [Physical spin and Fourier identity](physical_matsubara_spin_gram.md) · [Ordered adjoint rows](ordered_magnetic_norm.md)

**Electric conjugation.** At each finite volume the potential multiplier $A_0=(vF)^{1/2}$ is bounded with bounded inverse. Every one-bond electric eigenvalue of the central convolution $K_\beta$ is positive. Thus $Y=K_\beta^{1/2}A_0$ and $Y^*$ are injective with dense range also on the physical space, and the polar factor $W$ of $Y=W T^{1/2}$ is unitary. If $u=A_0^{-1}OA_0$ is a physical finite gauge polynomial, the finite-spin expression $X=K_\beta^{-1/2}uK_\beta^{1/2}$ has finitely many spin shifts and polynomial growth in the shifted labels. Its closure on the finite-spin core contains the range of $L^{1/2}=YW^*$ in its domain, since $K_\beta^{1/2}$ damps every polynomial in those labels. The identity $Y^*X=O Y^*$ on the core persists on that domain. For positive transfer eigenvectors $e_i,e_j$ it follows that
$$
 (W e_i,XW e_j)=\sqrt{\lambda_j/\lambda_i}\,(e_i,Oe_j),
 \qquad \omega_L(X^*X)=\sum_{i,j\,\mathrm{transfer\ states}}w_j R |O_{ij}|^2 .
$$
The adjoint magnetic row has such a polynomial middle factor. For the other row, the argument first replaces the one-particle conjugation $S^{-1}$ by a finite gauge polynomial within $\delta$ in operator norm. The integrated squared CAR row error is at most $C\delta^2g^2$. Equation (11) is only required for the resulting polynomial-middle row. [Electric-cut trace dictionary](fixed_negative_electric_gluino.md)

**Locality and the two tails.** For an odd local polynomial $u_x$ linear in the fermions and bearing one undivided clover, write $U_x=K_\beta^{-1/2}u_xK_\beta^{1/2}$. The convolution factors outside its supported bonds cancel, also for $U_x^*$. Disjoint bond and fermion patches therefore have $\{U_x,U_y^*\}=0$ on the finite-spin core. This identity is taken on the full gauge and Fock space before evaluating in the physical state. On a color class of disjoint patches, the anticommutator of the normalized spatial wave and its adjoint is the sum of local anticommutators divided by $N^3$ for every momentum. Polynomial electric moments justify the trace of both quadratic forms. The overlap graph has bounded degree at fixed approximation, so a finite coloring and the thermal norm triangle inequality preserve the $O(g^2)$ bound.

In detail the relative electric correction for a finite spin shift has mean square $O(1/\beta)$: on $d\le\beta$ use the bound $C(1+d)^2/\beta^2$ and the electric energy bound, with $d$ the largest affected representation dimension. Above $\beta$ use the bounded-shift polynomial ratio and clipping moments. For a real clover entry $h$, write $D=K_\beta^{1/2}hK_\beta^{-1/2}-h$. Both $D$ and $D^*$ obey this estimate. Transferring the invariant sum of potential clover squares to the electric trace gives $\sum_h\omega_L((h+D)^2)=O(1/\beta)$. Cauchy–Schwarz then gives $\sum_h\omega_L(h^2)\le C/\beta+C(\sum_h\omega_L(h^2)/\beta)^{1/2}$ and hence $O(1/\beta)$.

The two conjugated-row estimates control the tails with weights $w_jR$ and $w_i/R$ respectively. Since $w_j/w_i=R^N$, the sum outside $[H^{-1},H]$, divided by $g^2$, costs at most $C\delta^2+C_\delta/H$. The total mass in (6) is the thermal expectation of the genuine ordered anticommutator $\operatorname{Tr}_{\rm spin}(h B_m^{-1}h^*)$. For $|m|\le1/2592$ the spatial occupation block obeys $1-1/2592\le B_m\le7+1/2592$. The same-mass flat norm cancels in the spatial pressure secants. The Maxwell limit and uniform integrability of the divided clover square thus give a uniform lower limit of at least $18/[32(7+1/2592)]$ for $g^{-2}\nu((0,\infty))$. The electric energy and clipping constants are uniform on this mass interval. Approximating $S^{-1}$ uses only the upper and inverse bounds of the canonical matrix. These steps continue through $m=0$, where the free one-particle excitation gap closes. [Rectangular electric-energy bound (6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_running_pressure.md) · [Clipping recurrence (4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_electric_casimir_tail.md)

Fixing $\delta$ small and then $H=A$ large retains $\nu([A^{-1},A])\ge c g^2$. This proves the individual separated and Fourier bounds (9)–(10) by their scalar kernels. For the sum in the opening display let $d=\min(t,N-t)$ and $u=\min(R,R^{-1})$. Then
$$
 \frac{R^t+R^{N-t}}{1+R^N}
 =\frac{u^d+u^{N-d}}{1+u^N}\ge u^d\ge A^{-d}\quad(A^{-1}\le R\le A).
$$
At $t=N/3$ the magnetic contribution to the original spin sum therefore has exponent $N/3$. Its comparison with the electric–magnetic terms of the Ward numerator remains open.

Signed by OpenAI Codex, independent scientific reviewer for Li Botao, November 30, 2026.
