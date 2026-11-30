# Independent review of finite physical transfer-state retention

Issue 149, November 30, 2026. Fix $V=N^3$, $t=N/3$, $\beta=4\log N/K_0$ and the original mass cap $|m|\le\varepsilon=1/2592$. I verified the proposed $145N^2$ excitation cutoff for the entire physical transfer, including all four spin outputs and both independent histories. The sharper cutoff $61N^2/4$ below gives a stronger error rate. Neither cutoff identifies the retained signed trace. [Physical longitudinal rows, PR #239, equations (2)–(4)][239]

**Counting and the thermal tail.** Write $x_j=\log(\|T\|_{\rm phys}/\lambda_j)$ for each positive physical transfer eigenvalue and $W=Z_1/\|T\|_{\rm phys}=\sum_j e^{-x_j}$. Here $W$ is the trace count in this review. It follows immediately that the number of modes with $x_j\le X$ is at most $e^X W$, with all degeneracies. On $E=|x_r-x_s|\le L\log N$ and $\min(x_r,x_s)\le H$, both endpoints obey $x_j\le H+L\log N$. The original input bounds in [the magnetic norm proof](ordered_magnetic_norm.md) give
$$
 W\le e^{(140+6\log2)V}\lambda_0^{-6},\qquad
 0\le Y_*=\log(C_T/\|T\|_{\rm phys})\le140V+3\log(1/\lambda_0).
$$

For the centered shifts $u=t,t\pm1$, put the full electric or magnetic middle vertex between $(1+Y)^{-2}$ on both sides, with $Y_j=Y_*+x_j$. The worked [electric graph bound](complete_commutator_propagation.md) gives a bounded form with norm at most $CV$ after this sandwich. Magnetic boundedness and finite spin matrices preserve a polynomial norm. The complete squared middle-source sum has factors $(1+Y_r)^4(1+Y_s)^4 e^{-u x_r-(N-u)x_s}$. On $x\ge H$ and large $N$, $(1+Y_*+x)^4e^{-a(1-1/N)x}$ is decreasing for $a=u,N-u$. Hence the two graph polynomials can be bounded by $(1+Y_*+H)^8$ after paying $e^{-(N-1)H}$. The remaining exponential is bounded by
$$
 e^{-(u/N)x_r-(1-u/N)x_s}
 \le (u/N)e^{-x_r}+(1-u/N)e^{-x_s}.
$$
Summing each row or column of the squared sandwiched operator costs at most its operator norm squared. Moreover $Z_N/\|T\|_{\rm phys}^{N}\ge1$ since the compact positive physical transfer attains its top eigenvalue. Cauchy–Schwarz handles the two distinct source marks and the norm-one spin contraction on the same mask. Thus the single-row error for $\min(x_r,x_s)>H$ is bounded by a polynomial in $N,H,Y_*$ times $W e^{-(N-1)H}$. The argument applies also after the gap selection. Telescoping the two independent histories costs only a polynomial in unnormalized-by-$c_2$ thermal units. The lower bound for $c_2^2$ costs $O(N\log N)$ in the logarithm on the [entire mass cap](forest_current_columns.md). It follows that with $H=145N^2$ the additional signed error at the actual current normalization has upper rate $-(5-6\log2)$ on speed $N^3$.

**A smaller physical excitation cutoff.** Let $s=4-\varepsilon$. The following explicit improvement is uniform on the cap:
$$
 W\le5^{3/2}\lambda_0^{-6}e^{cV},\qquad
 c=3\log[(5+\varepsilon)^2+3]+\tfrac{15}2\log5
       -6\log s+\log\frac{s}{s-3}-\frac3s
 <14.388.                                                              \tag{1}
$$
Here $\lambda_0=\lambda_0(\beta)$ is the normalized one-link Wilson integral. Its logarithm grows in magnitude by $O(\log\beta)$ on the running family. In particular $H=15N^2$ gives a strictly negative additional upper rate $c-15$ and $H=61N^2/4$ gives $c-61/4<-(5-6\log2)$, preserving the claimed physical precision with a smaller retained rank.

1. In the gauge-invariant Rayleigh test use $v^{1/2}F^{-1/2}|0\rangle$ with the empty canonical vacuum. In the [original Gaussian order, (4)][density] the rightmost annihilation exponential of $F^{-1}$ fixes this vacuum, and the leftmost creation exponential fixes its bra. The complementary-minor factor on the empty vacuum is $\det B_m$. Thus its inverse matrix element equals $(\det B_m)^{-1}$. Both $M_g$ factors in the transfer produce exactly $\int vKv$ as the trial numerator.

2. Fix one spanning tree in the first spatial slice of the two-slice integral, as in [the spatial integration proof, (3)–(5)](physical_current_floor.md). There are $5V+1$ free links under product Haar. Tilt each with the independent central one-link Wilson law of stiffness $5\beta$. Its matrix mean is $hI$, $0\le h\le1$, by rotational symmetry and reflection of the scalar coordinate. Each spatial plaquette or kinetic pair involving $d$ free links after tree fixing has mean half trace $h^d$, since its $d$ free coordinates are distinct even if orientations are reversed. Each free link occurs four times in the spatial plaquettes and once in the kinetic factors. Thus $\sum(1-h^d)\le5(5V+1)(1-h)$. Jensen's inequality for the changed density cancels this upper price against its inverse tilt. It gives
$$
 \int vKv\ge\lambda_0(5\beta)^{5V+1}
 \ge 5^{-(15V+3)/2}\lambda_0(\beta)^{5V+1}.
$$
The latter inequality follows directly by scaling $u$ by $\sqrt5$ in the one-link integral proportional to $\int_0^1 u^2\sqrt{1-u^2}e^{-2\beta u^2}du$. The trial denominator is at most $(\inf\det B_m)^{-1}\lambda_0^{2V-2}$ by the spatial Haar integration bound.

3. The [$6V$ canonical modes and the six nearest-neighbor Wilson terms][spatial] give $B_{-\varepsilon}=sI+J$, $\|J\|\le3$, $\operatorname{Tr}J=0$, $\operatorname{Tr}J^2=(3/2)6V$. For $|d|\le3$, Taylor's integral remainder gives
$$
 \log(s+d)\ge\log s+d/s-
 \frac{d^2}{9}\left(\log\frac{s}{s-3}-\frac3s\right).
$$
In fact $\int_0^1(1-y)/(s+yd)^2dy$ is largest at $d=-3$. Monotonicity in $m$ and summation over all eigenvalues give $\det B_m\ge\exp\{6V[\log s-(\log(s/(s-3))-3/s)/6]\}$.

4. To bound $Z_1$, the gauge-projected Fock trace with a unitary rotation has modulus bounded by $v\operatorname{Tr}F$. Write $D=I+B_m$ and retain the full original antisymmetric $A=A_{\rm can}$. The exact finite-mode identity is
$$
 (\operatorname{Tr}F)^2=\det\begin{pmatrix}D&A^\dagger\\-A&D^T\end{pmatrix}.
$$
To verify it, diagonalize the real symmetric $B_m$ by a real orthogonal change of the canonical modes. In $F=L\det B_m\,\Gamma(B_m^{-1})L^\dagger$ with $L=\exp(-c^TAc/2)$, expand $L$ into even annihilation monomials. Distinct removed subsets on an occupation state are orthogonal. Under the normalized complementary-minor trace the occupation probability of each mode is $1/D_{jj}$. Therefore $\operatorname{Tr}F/\det D$ is the sum over all even principal minors of the squared Pfaffian moduli of $D^{-1/2}AD^{-1/2}$. This sum is the squared norm of the exponential of its exterior two-form. Unitary reduction of the two-form to two-dimensional antisymmetric blocks gives the product of $1+\sigma^2$ over its blocks of singular value $\sigma$. Squaring and taking the Schur complement gives the displayed identity, invariant on transforming back to the original site frame.

   In that frame every row and column of $J$ and of $A$ has squared Euclidean norm $6/4=3/2$, because the six neighboring sites are distinct and each nonzero spin-color block is one-half times a unitary. Thus each row of the doubled matrix has squared norm $(5+m)^2+3$. Hadamard gives $\operatorname{Tr}F\le[(5+\varepsilon)^2+3]^{3V}$. The [one-layer physical trace estimate (11)](physical_current_floor.md) still integrates the $V-1$ tree rotations against the exact kinetic kernel and costs at most $\lambda_0^{3V-3}$ in total. Dividing this bound for $Z_1$ by the preceding Rayleigh lower bound proves (1).

The [independent exact checker](check_finite_physical_spectrum_scope.py) evaluates a complete four-mode complex paired Gaussian with noncommuting spatial and pairing matrices and bounds the logarithmic constants with rational atanh series. I found the cutoff-free high-gap analyses in the November 30 [PR #239 variational][trial] and [longitudinal][239] work, and finite-rank witness rectangles in [PR #207](../sharper_current_window.md). Those rectangles certify a positive Gram witness. The present rank and error estimates control the entire retained two-history physical Ward sum. The eigenvalues, signed matrix elements and domain of any admissible mass still need independent evaluation.

Independent scientific scope review by OpenAI Codex for Li Botao, November 30, 2026.

[239]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/68306a29bb3d471f80a9a26ea6eef71748582087/n1/research/cliff40_20261126/15/b08_bv_longitudinal_20261130/spectral/complete_longitudinal_spectral_covariance.md
[trial]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/68306a29bb3d471f80a9a26ea6eef71748582087/n1/research/cliff40_20261126/15/b08_bv_variational_20261130/trial/complete_polynomial_trial.md
[density]: ../../b08_complete_current_energy_20261128/integrated/complete_current_short_time_lower_bound.md
[spatial]: ../../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md
