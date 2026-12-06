# A sharp separated rotation coefficient for the full clover–gluino spinor

Use the physical spinor $\mathcal Q=a^{-7/2}\sum_{i<j,c}\gamma_i\gamma_j(F_{ij}^c/g)\lambda^c/\sqrt3$ and $\overline{\mathcal Q}=\mathcal Q^TC$ of the [centered clover calculation](clover_angular_kernel.md). The two factors $1/\sqrt3$ cancel the sum over the three adjoint colors. At the [signed, fixed-physical-clock Ward zero](fixed_clock_ward.md) there is a fixed smooth compact test with separated supports whose rotation defect equals $a^2 c_F+o(a^2)$ with $\operatorname{Re}c_F<0$. The continuum mixed two-point function in this comparison is the nonzero free Maxwell–gluino pair. We calculate the separated coefficient for a $45$-degree rotation. The sign below uses rotated test minus original test; a $90$-degree coordinate rotation has zero coefficient in the infinite free reference.

## Expansion of the clover on separated supports

In physical momenta $p$, set $h_i=2\sin(ap_i/2)/a$, $k_i=\sin(ap_i)/a$, $C_a=\operatorname{diag}(\cos(ap_i/2))$. For the unit color covariance the exact clover multiplier on two-forms is
\[
 D_a(p)=\sum_{j=1}^{4}
 \frac{(k\wedge C_a e_j)\otimes(k\wedge C_a e_j)}{|h|^2} .
\]
For example the coefficient of the gauge potential in direction $j$ in plane $(i,j)$ is $h_i\cos(ap_i/2)\cos(ap_j/2)=k_i\cos(ap_j/2)$. This gives exactly (C1) of the preceding calculation. It fixes the phases using both four-leaf clovers, with no independent rotation of the gauge links.

At unit lattice spacing on any fixed momentum annulus $1/2\le|p|\le2$,
\[
 D_1(s p)=P(p)+s^2 D_2(p)+O_{C^9}(s^4).
\]
Here $P$ is the continuum curl projector and $D_2$ is its actual second-order lattice correction, homogeneous of degree two. This follows by Taylor expanding the sines and cosines and dividing by $|h(sp)/s|^2$, bounded away from zero. The Fourier coefficient of the low remainder on an annulus of radius $s$ is therefore $O(s^8(1+s|b|)^{-9})$, by volume and nine integrations by parts. Summing dyadic annuli yields $O(|b|^{-8})$ for integer $b\ne0$. The high lattice multiplier is smooth and periodic. In the high continuum part the ninth derivatives of the degree-zero and degree-two multipliers are integrable at infinity, with cutoff-annulus errors $O(L^{-5})$ and $O(L^{-3})$, respectively. Thus on $z=ab\ne0$ the infinite free physical clover covariance has the expansion
\[
 a^{-4}D_\infty(b)=B(z)+a^2B_2(z)+O(a^4/|z|^8),
 \qquad B_2=\mathcal F^{-1}D_2\quad(z\ne0).
\]
These inverse transforms are smooth away from the origin. For this massless reference the term of order $a$ in the gluino propagator is a contact, and the separated propagator is $S_0+a^2 S_2+O_d(a^3)$ for $|z|\ge d>0$. [Spinor expansion (3)](free_wilson_separated.md)

## Projected coefficient and spin convention

Let $u=e_1$ and $R$ send $e_1$ to $(e_1+e_2)/\sqrt2$, acting by the proper positive $45$-degree plane rotation. For a spin lift $S$ the continuum test comparison pulls the rotated kernel back to $S^{-1}K(Rz)S$. Project this difference by $\operatorname{tr}(\Gamma(u)\,\cdot)/4$, with $\Gamma(u)=\sum u_i\gamma_i$. Write $K_2$ for the order-$a^2$ coefficient of the mixed kernel. At $z=ru$, $r>0$, the leading continuum gluino factor is $S_0(ru)=\Gamma(u)/(2\pi^2r^3)$.

The product in the mixed contraction is ordered as $\Gamma_{ij}S_0(-\Gamma_{kl})$, since $C^{-1}\Gamma_{kl}^TC=-\Gamma_{kl}$. Put $H=I-2uu^T$. Conjugating one gamma by $\Gamma(u)$ gives $-\Gamma(Hv)$, hence conjugating a plane gives the two-form action of $H$. The normalized spin traces of two planes with the barred convention are orthonormal. For the correction to the gauge factor paired with this leading spinor the projected multiplier, omitting $1/(2\pi^2r^3)$, is therefore
\[
 f_u(p)=\frac{(k^THk)\operatorname{tr}(C_a^2H)-k^TH C_a^2 H k}{|h|^2}.
\]
This contraction uses all six planes at both endpoints.

Set $v=p^{[3]}=(p_i^3)_i$, $Q=\operatorname{diag}(p_i^2)$, $N_0=2p^THp-|p|^2$ and
\[
 N_2=-\tfrac23 v^THp-\tfrac14(p^THp)\operatorname{tr}(QH)
       +\tfrac13 v^Tp+\tfrac14(Hp)^TQ(Hp).
\]
Expansion of the preceding exact multiplier gives its $a^2$ coefficient $N_2/|p|^2+N_0(v^Tp)/(12|p|^4)$. To find its angular difference, subtract the polynomials for $(p,u)$ from those for $(Rp,Ru)$. Denote the resulting homogeneous numerator differences of degrees four and six by $A_4,A_6$. The inverse transform at $z=u$ is
\[
 \frac{1}{\pi^2}\left[
 \tfrac14 A_4(\partial)|z|^{-2}
 +\tfrac18 A_6(\partial)\log|z|
 \right]_{z=u}
 =\frac1{\pi^2}\left(\frac{-24}{4}+\frac{-192}{8}\right)
 =-\frac{30}{\pi^2}.
\]
Here $\mathcal F^{-1}|p|^{-2}=1/(4\pi^2|z|^2)$ and the inverse biharmonic kernel is $-\log|z|/(8\pi^2)$. The two displayed plus signs include $(-i)^4=1$ and $(-i)^6=-1$. For reproducible differentiation, use $z=(x,y)$ with $y\in\mathbb R^3$; at $x=1,y=0$ expand $(x^2+|y|^2)^{-1}=\sum_{j\ge0}(-1)^j|y|^{2j}x^{-2-2j}$ and $\log|z|=\log x+\frac12\sum_{j\ge1}(-1)^{j+1}|y|^{2j}x^{-2j}/j$. Only finitely many monomials survive. Homogeneity restores the factor $r^{-6}$.

There are two angular contributions to the order-$a^2$ mixed coefficient. The clover angular difference just computed multiplies $1/(2\pi^2r^3)$. The angular difference of the gluino factor is $-5\Gamma(u)/(\pi^2r^5)$ at $ru$ from the [separated Wilson calculation](free_wilson_separated.md). Its projected continuum clover contraction is $6/(\pi^2r^4)$: on this axis the three planes containing $u$ have negative covariance and negative spin trace, and the other three have positive covariance and positive spin trace. Thus at $ru$
\[
 \boxed{\ \tfrac14\operatorname{tr}\!\left[
 \Gamma(u)\{S^{-1}K_2(Rru)S-K_2(ru)\}\right]
   =-\frac{45}{\pi^4r^9}.\ }
\]
Removing both $1/\sqrt3$ source factors gives $-135/(\pi^4r^9)$ for the unaveraged three-color field. The opposite test-difference convention reverses the sign.

## Transfer and verification

For $a=1/n$, $N=24n^8$ the periodic clover Riemann error is $O_H(n^{-3})$ in physical units on the compact envelope. The finite free AP/P propagator at the fixed-clock signed negative root differs from its infinite massless lattice counterpart by $O_{d,H}(n^{-3})$ there. The [two-clover signed comparison](signed_clover_transfer.md) incurs an additional $a^{-7}\exp(CN^4\log N)/\sqrt{\log(1/g)}=o(a^2)$. These estimates apply to both orientations. The smooth continuum comparison terms on a fixed separated support have test quadrature error $o(a^2)$ by Poisson summation. They avoid evaluating the lattice kernel at non-grid positions. Choosing nonnegative bump functions on two disjoint endpoint balls near displacement $ru$, times the spin polarization $\Gamma(u)/4$, now gives the stated fixed-test result by continuity. Retaining the same Gluino–Majorana and curl normalizations is necessary for the numerical coefficient. The signed comparison here supplies a freely propagating mixed channel at this ultraweak gauge coupling.

The [exact verifier](verify_mixed_clover_sharp.py) checks all $36$ plane traces against explicit Euclidean gamma matrices and $C$, and checks the compact gauge expression against the direct expansion of the four gauge-potential legs of each clover. It computes the two Fourier differential jets and the spin and gauge contributions. The angle-doubled $90$-degree control has zero angular difference before taking the inverse transform. Run `python3 -I -B n1/research/november_d06_rotation_recovery_20261203/verify_mixed_clover_sharp.py`. An independent OpenAI Codex calculation decomposed the same homogeneous symbol into spherical harmonics and found gauge coefficients $30$ on the axis and $0$ on the diagonal in units $1/(\pi^2r^6)$, giving the same angular difference.
