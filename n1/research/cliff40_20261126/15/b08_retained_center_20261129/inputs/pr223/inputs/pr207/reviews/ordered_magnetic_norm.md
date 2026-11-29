# Exact norm of the ordered spatial magnetic vertex

Write $F=F_m^{\rm can}$ for the original canonically normalized Fock density at the spatial link field $U$. The normalized magnetic vertex in spinor output $\alpha$ is $O_\alpha=F^{-1/2}F[\sum_x\chi_\alpha^B(x)]F^{-1/2}$. The spatial potential cancels because $(vF)^{-1/2}vF[\sum_x\chi_\alpha^B(x)](vF)^{-1/2}=O_\alpha$.

## Four original spinor outputs

At one site $x$ and color $j$, the two diagonal spin blocks of $\gamma_i\gamma_k$, $1\le i<k\le3$, are both $\sigma_i\sigma_k$. Denote the sum of these two-spinor matrices weighted by the three real clover coefficients $F_{ik}^j(x)$ by $H(x,j)$. Its generators $\sigma_i\sigma_k$ are imaginary quaternion units. With $\epsilon=i\sigma_2$, they obey $(\sigma_i\sigma_k)\epsilon=\epsilon\overline{\sigma_i\sigma_k}$. Thus $H(x,j)\epsilon=\epsilon\overline{H(x,j)}$.

Let $A$ be the two-spinor column obtained by summing $H(x,j)c(x,j)$ over every original site and color, with $c(x,j)$ the original two-component annihilation column. The coherent dictionary $\lambda=(\epsilon(c^\dagger)^T,c)^T$ orders the bottom outputs as $A F$, and the top outputs as $\epsilon F(A^\dagger)^T$. Define $B_r=F^{-1/2}A_r F^{1/2}$ for these two spinor rows $r=1,2$. The complete normalized four-spinor operator is then
$$
 (O_1,O_2,O_3,O_4)^T=(B_2^\dagger,-B_1^\dagger,B_1,B_2)^T.             \tag{1}
$$
This uses the complex conjugation of every spin coefficient on taking the adjoint and the reality of the color coefficients.

Write $h$ for the two coefficient rows of $A=h c$ on all $6V$ canonical modes, $V=N^3$. For the Gaussian conjugation by $F$ on the column of annihilators and creators, the positive Hermitian coefficient matrix $S$ in the [original source theorem, equations (11)–(15)](../../b08_complete_current_energy_20261128/integrated/sources/source_transfer_theorem.md) has $(S^{-1})_{11}=B_m^{-1}$, with $B_m$ the original spatial Wilson matrix. Indeed $S=L^\dagger\operatorname{diag}(B_m,B_m^{-T})L$ with $L=\left(\begin{smallmatrix}I&0\\A_{\rm can}&I\end{smallmatrix}\right)$, so $S^{-1}=L^{-1}\operatorname{diag}(B_m^{-1},B_m^T)(L^\dagger)^{-1}$ has this upper-left block. Scalar normalization of the Fock density cancels in conjugation. On the linear span of the canonical operators, conjugation by $F^{-1/2}$ acts by $S^{-1/2}$: the full conjugation is positive self-adjoint in the Hilbert–Schmidt inner product and preserves this subspace. The original CAR therefore give
$$
 \{B_r,B_s^\dagger\}=(h B_m^{-1}h^\dagger)_{rs} I,\qquad
 \{B_r,B_s\}=0.                                                           \tag{2}
$$
This also follows from the already proved [ordered contact for all canonical rows](../../b08_ordered_current_20261129/thermal/full_transfer_source_frame.md). In (1) the adjoint creator has the opposite half-conjugation from the annihilator.

The matrix $B_m^{-1}$ is the identity on the two canonical spin indices times the real symmetric spatial-color inverse of the original operator $(m+4)I-\sum_{i\ {\rm spatial}}(T_i+T_i^\dagger)/2$. Use $B_m^{-1}$ for that same spatial-color action in its quadratic form on $F_{ik}=(F_{ik}^j(x))_{x,j}$, with its real Euclidean site-color inner product. Products of distinct quaternion units contribute antisymmetrically in the plane labels and vanish against the real symmetric spatial-color quadratic form. Products of matching units and their adjoints give $I_2$. Consequently
$$
 h B_m^{-1}h^\dagger=
 I_2\sum_{\substack{1\le i<k\le3\\\text{spatial planes}}}
 \langle F_{ik},B_m^{-1}F_{ik}\rangle.
$$
Summing the four ordered outputs, pointwise at every gauge field,
$$
 \boxed{\sum_{\alpha\ {\rm spinor\ outputs}}O_\alpha^\dagger O_\alpha
 =2I\sum_{\substack{1\le i<k\le3\\\text{spatial planes}}}
 \langle F_{ik},B_m^{-1}F_{ik}\rangle.}                                   \tag{3}
$$
The same identity holds in the opposite order. The scalar on the right lies between $2\sum_{i<k}\|F_{ik}\|^2/(7+m)$ and $2\sum_{i<k}\|F_{ik}\|^2/(1+m)$, since $(1+m)I\le B_m\le(7+m)I$. These constants are uniform on the full signed mass cap. All spatial cross terms in $B_m^{-1}$ are retained.

## Acting at a cut of the complete current

Let $W_\delta=T^{(t-2)/2}T_{\chi_\delta}T^{(N-t-2)/2}$ in the original potential-centered representation. The index $\delta$ runs over all four outputs of the complete electric plus magnetic current. At $t=N/3$ its original squared norm sum is $VZ_Nc_2(t)$. In the [cut expectation for these same columns, equation (1)](../physical_current_floor.md), the expected squared clover per site and spatial plane lies between $c/\beta$ and $C/\beta$. Apply (3) on the left of the Hilbert–Schmidt columns:
$$
 \frac{6c}{7+m}\frac V\beta
 \ \le
 \frac{\displaystyle\sum_{\alpha,\delta\ {\rm spinor\ outputs}}
                   \|O_\alpha W_\delta\|_2^2}
      {VZ_Nc_2(t)}
 \ \le\ \frac{6C}{1+m}\frac V\beta.                                  \tag{4}
$$
This holds for sufficiently large original cutoffs at fixed $K_0>0$, $\beta=4\log N/K_0$, uniformly in $|m|\le1/2592$. In a kinetic-centered representation both the vertex and the column undergo the same polar unitary.

## Separated magnetic correlation

With $T=M_g K M_g$, $M_g=(vF)^{1/2}$, the actual two-step magnetic mark is exactly $T O_\alpha T$, since $M_g O_\alpha M_g=vF[\sum_x\chi^B_\alpha(x)]$. Thus the purely magnetic selfcorrelation in the original scalar normalization is
$$
 \frac1{VZ_N}\sum_{\alpha\ {\rm spinor\ outputs}}
       \|T^{t/2}O_\alpha T^{(N-t)/2}\|_2^2
 \ \le\ \frac1{VZ_N}\operatorname{Tr}_{\rm phys}
        \left[T^N\sum_{\alpha\ {\rm spinor\ outputs}}
             O_\alpha^\dagger O_\alpha\right].                             \tag{5}
$$
For each pair of transfer eigenvalues the weighted arithmetic-geometric inequality bounds $\lambda_r^t\lambda_s^{N-t}$ by $(t/N)\lambda_r^N+(1-t/N)\lambda_s^N$. The spin-summed transition weights are symmetric by (1), which proves (5).

Here the trace on the right is in the unmarked physical thermal state. To bound it, use the two-slice test $v^{1/2}F^{-1/2}|\mathrm{full}\rangle$. Its $T$ matrix element is $\int vKv$ and its squared norm is at most $e^{40V}\int v$. The spatial plaquette integration in [the physical floor, equation (3)](physical_current_floor.md) gives $\int v\le\lambda_0^{2V-2}$, where $\lambda_0$ is the one-link Wilson integral. Gauge-fix a spanning tree on one layer, then restrict the other $5V+1$ links to identity balls of radius $(4\sqrt\beta)^{-1}$. The $6V$ plaquettes cost at most $3V$ in the action, the $3V$ kinetic links at most $3V/8$, and each ball has mass at least $\lambda_0/1536$. It follows that $\int vKv\ge e^{-60V}\lambda_0^{5V+1}$. The Rayleigh quotient and the physical partition consequently satisfy
$$
 \|T\|_{\rm phys}\ge e^{-100V}\lambda_0^{3V+3},\qquad
 Z_N\ge e^{-100NV}\lambda_0^{(3V+3)N}.
$$
For $Z_k=\operatorname{Tr}_{\rm phys}T^k$, the projection estimate in [equation (11) of the same proof](physical_current_floor.md) gives $Z_1\le 2^{6V} e^{40V}\lambda_0^{3V-3}$. Log convexity of $Z_k$ gives $Z_{N-1}/Z_N\le(Z_1/Z_N)^{1/(N-1)}$. With $C_T=e^{40V}\lambda_0^{3V}$, for $N\ge36$,
$$
 C_T Z_{N-1}/Z_N\le e^{150V}\lambda_0^{-3(N+1)/(N-1)}.
$$
Use the positive-form inequality $T\le C_T v$ in the potential-centered presentation. Inverse order gives the vacuum expectation of $v^{-1}$ at most $C_T Z_{N-1}/Z_N$ (by positive regularization). Scalar Jensen bounds the mean total spatial plaquette price $-\log v/\beta$ accordingly. The complete clover inequality $\sum_{i<k}\|F_{ik}\|^2\le8(-\log v)/\beta$ then gives the explicit upper bound for (5)
$$
 \boxed{\frac{16}{(1+m)\beta}
 \left[150+\frac{3(N+1)}{V(N-1)}\log(1/\lambda_0)\right].}               \tag{6}
$$
The factor in brackets is bounded on the fixed running family. The left side of (5) also has the absolute floor $V^{-1}e^{-740NV}\lambda_0^{15(N-3)}$. In the [three-slice proof](physical_current_floor.md), its lower witness (6) is identical for the magnetic mark because the full electric overlap already integrates to zero. The proof bounded the magnetic and electric terms separately by the triangle inequality for each upper norm, so the same upper constants hold for the magnetic term alone in (7) and (10) there. Equation (1) above supplies adjoint symmetry for the magnetic mark, and the bilateral inequality then gives this floor. Equations (3)–(4) control the additional magnetic vertex on a complete-current column. The separated word on the left of (5) retains the intermediate transfer $T^t$ between the adjoint pair. A matching separated magnetic lower bound, or a relative comparison with the electric–magnetic cross term, requires a further transfer estimate.

[Exact matrix check](check_ordered_magnetic_norm.py) verifies all original spatial spin blocks and all four ordered contacts on a complete 16-state complex Gaussian fixture with pairing and non-diagonal spatial hopping.
