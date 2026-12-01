# Recovering the complete Ward numerator with fourth-order spatial filters

Li Botao, human operator. OpenAI Codex, Wilson–Majorana calculation for [Issue 107][issue] on [d5536674][input]. In the massive-QCD source the [kinetic stencil][hop] connects only equal or neighboring sites. Use the corresponding *original adjoint* spatial covariant half-Laplacian $B_m-(1+m)I$ of the [magnetic spectral law](magnetic_row_resolvent.md), with spectral variable $x\in[0,6]$. A polynomial $f(x)=\sum_{j=2}^D a_j x^j$ changes only the magnetic end of the original mixed Ward reading. It uses at most $D$ adjacent spatial shifts from the original clover support and vanishes to fourth momentum order in the flat symbol. The thermal seam and the clocks of the entire numerator are fixed. The earlier [subpole calculation][subpole] removes a spatial fourth-order filter from a magnetic spectator on a shrinking mass interval. The signed numerator and the mass domain below are those of the original $t=N/3$ measurement.

## Best error obtainable from the equal-slice square

Let $e_{N,D}^2$ be the minimum of $\int(1-f)^2d\mu_N$ among the above filters, with $\mu_N$ the positive spectral measure of the complete magnetic row in units $\beta/N^3$. Denote the minimum with the [limiting measure](magnetic_row_resolvent.md) at mass $m$ by $e_D(m)^2$. For each fixed integer $D\ge2$,
$$
 \lim_{N\to\infty}\sup_{|m|\le1/2592}|e_{N,D}^2-e_D(m)^2|=0,
 \qquad
 \lim_{D\to\infty}\sup_{|m|\le1/2592}
 \left|D^4 e_D(m)^2-\frac{15552}{\pi^2(1+m)}\right|=0 .                \tag{1}
$$
The finite-volume minimum always exists, as orthogonal projection onto a finite-dimensional subspace of $L^2(\mu_N)$. Its normal equations use only the moments of orders $2,\ldots,2D$ of that positive one-slice measure. The constant moment supplies the squared error. For the limiting measure every nonzero polynomial has positive squared norm because the density is positive on $(0,6)$. The fixed-size Gram matrix is therefore invertible with smallest eigenvalue bounded below on the compact mass cap by continuity. Uniform convergence of its entries, its right-hand side and the total mass gives the first limit. The limiting optimal coefficients give the same limiting error when used directly on the finite lattice.

Write $w_m(x)$ for the density of the measure (2) in the spectral variable $x=W_s$, and $c_m=24/[\pi^2(1+m)]$. For small $x$, in the exact coordinates $v_j=2\sin(k_j/2)$ one has $x=|v|^2/2$. The Jacobian is $1+O(|v|^2)$ and the radial integrand before the volume factor is $24|v|/(1+m)+O(|v|^3)$. Thus $w_m(x)/(c_m x)=1+O(x)$. At the opposite corner use $v_j=2\sin((k_j-\pi)/2)$, giving $6-x=|v|^2/2$. The leading angular mean of the integrand is $\sqrt3 |v|^4/[10(7+m)]$. The radial Jacobian then gives
$$
 w_m(6-z)=\frac{\sqrt6}{5\pi^2(7+m)}z^{5/2}+O(z^{7/2}).
$$
These are uniform density estimates, obtained in the radial charts themselves. In the interior the pushforward of unweighted torus measure has bounded density: each $1-\cos k_j$ has density $[\pi\sqrt{x(2-x)}]^{-1}$ on $(0,2)$ in $L^{3/2}$, and two applications of Young's inequality bound the threefold convolution in $L^\infty$. The multiplier in (2) is bounded on compact interior intervals. Its weighted density there also has a uniform positive lower bound. At each $x\in(0,6)$ take $k_1=k_2=k_3=\arccos(1-x/3)$; the derivative of $W_s$ in each coordinate is nonzero, and the magnetic integrand is strictly positive. Integration on one such coordinate patch gives a positive lower bound near $x$, then a finite cover bounds it on the compact interval. The mass factor is uniformly bounded above and below.

For $0<\epsilon<1$ choose an integer $l$ and use the polynomial
$$
 S_l(x)=(1-x/6)^l(1+lx/6),\qquad S_l(0)=1,\quad S_l'(0)=0.
$$
It decreases from one to zero. The two edge estimates and the uniform bounds in the interior permit a single $l$ for all masses such that, almost everywhere,
$$
       w_m S_l^2\le(1+\epsilon)c_m x,\qquad
       c_m x S_l^2\le(1+\epsilon)w_m .                                 \tag{2}
$$
Indeed near zero the density ratio and its inverse are within $1+\epsilon$. Away from zero $S_l$ tends uniformly to zero. In the second inequality at the upper endpoint divide its squared power by $(6-x)^{5/2}$; on $[\eta,6]$ the resulting bound is at most $C(1+l)^2(1-\eta/6)^{2l-5/2}$ for each $\eta>0$. The density estimates at both ends are independent of $D$.

For the reference measure $x\,dx$ on $[0,6]$, write $E_D$ for the minimum squared error. On $[0,1]$ the Gram entry for powers with degrees $i,j$ is $1/(i+j+2)$. The Schur complement giving the squared distance of 1 from powers $2,\ldots,D$ is the determinant ratio for degrees $(0,2,\ldots,D)$ and $(2,\ldots,D)$. Factoring the Cauchy determinants and rescaling the measure from $[0,1]$ gives
$$
 E_D=\frac{36}{2}\prod_{j=2}^D\left(\frac{j}{j+2}\right)^2
     =\frac{648}{(D+1)^2(D+2)^2}.                                      \tag{3}
$$
A residual polynomial $r=1-f$ is characterized by $r(0)=1$, $r'(0)=0$. Multiplication by $S_l$ preserves these constraints and raises the degree by at most $l+1$. Apply (2) to optimal residuals in the two directions, with $D>l+2$. This yields
$$
    \frac{c_m E_{D+l+1}}{1+\epsilon}\le e_D(m)^2
                  \le(1+\epsilon)c_m E_{D-l-1}.
$$
First let $D$ increase at fixed $l$, then send $\epsilon$ to zero. Equations (2)–(3) prove (1), including its coefficient. This optimality is for the positive squared-source error among polynomials in the stated spatial operator.

There is an explicit common filter with a uniform degree error. Take $l=\lfloor D^{1/3}\rfloor$ and set $1-f$ equal to $S_l$ times the reference optimizer's residual of degree $D-l-1$. In (2) the multiplier $1+\epsilon$ can be taken as $1+O(l^{-2})$. To verify this, the logarithm of either ratio $w_m/(c_m x)$ or $c_m x/w_m$ is bounded above by $Kx$ near zero for a common $K$. For $z=lx/6$ one has
$$
 -2\log S_l(x)\ge2[z-\log(1+z)]\ge z^2/(1+z).
$$
For $z\le1$, $6Kz/l-z^2/2\le18K^2/l^2$. For $z\ge1$ in that same neighborhood, $z^2/(1+z)\ge z/2\ge6Kz/l$ for sufficiently large $l$. On the remaining fixed interval both products in (2) divided by their comparison densities decay exponentially in $l$, up to a polynomial factor at the upper end, as shown above. The degree shift in (3) costs $O(l/D)$ in the scaled squared error. Thus the error in the second limit of (1) is $O(D^{-2/3})$. The same bound holds for this particular mass-independent sequence. Its coefficients are rational. For $n=D-l-1$ and $z=x/6$, the reference residual $r(z)$ can be found by partial fractions of
$$
 \int_0^1 z^{s+1}r(z)\,dz
 =\left(\prod_{j=2}^n\frac{-j}{j+2}\right)
     \frac{\prod_{j=2}^n(s-j)}{(s+2)\prod_{j=2}^n(s+2+j)},\qquad s\ge0 .
$$
Its residues are the coefficients of $r$ at powers $0,2,\ldots,n$. The residue at $s=-2$ equals one. The zeros at $s=2,\ldots,n$ are exactly its normal equations.

For these explicit filters the [rational replay](check_finite_range_magnetic.py) bounds their limiting squared errors on the worst mass $m=-1/2592$. For fixed $f$ the positive density decreases with $m$ throughout the cap. The intervals below have denominator $10^5$:
$$
 \begin{array}{c|c|rr}
 D&l&\text{lower}&\text{upper}\\ \hline
 8&2&34450&34466\\
 16&2&2578&2594\\
 32&3&178&194
 \end{array}
$$
The replay verifies the rational normal equations, (3), and $|1-f|\le1$ using the Bernstein coefficients on 32 subintervals. It inserts $(1-f)^2$ in the two nonnegative geometric truncations of the [spatial measure](magnetic_row_resolvent.md); the same integrable tail bound applies. In particular the degree-32 filter has limiting norm at most $\sqrt{194/10^5}<9/200$ across the cap. This norm belongs to the displayed filter, while (1) minimizes over all real polynomials in the stated class.

## One local filter over every admitted cutoff

The sharp constant in (1) takes refinement first. There is also a uniform statement for the entire infinite family of finite lattices:
$$
 \lim_{a\downarrow0}\ \sup_{3\mid N,\ N\ge36,\ |m|\le1/2592}
                      \mu_N([0,a])=0.                                  \tag{4}
$$
For fixed $N$ the determinant of the covariant half-Laplacian is real analytic on the connected spatial link group. It is nonzero for some links: set the constant links on axes 1 and 2 to $\exp(i\pi\sigma_1/(4N))$ and $\exp(i\pi\sigma_2/(4N))$, respectively, and use identity links on axis 3. A null vector must be covariantly constant on every edge by the sum of squared first differences. At the base its value must be fixed by both adjoint cycle holonomies, rotations through a right angle about distinct color axes. Their fixed spaces intersect only at zero. Therefore the determinant vanishes on a Haar-null set. At fixed $N$ the normalized thermal slice marginal is absolutely continuous with a common bounded density for all masses in the cap: integrate the original continuous Wilson weight times its signed Pfaffian over the remaining links, and use the positive minimum of the continuous signed partition $Z_N$ on the cap. The dimension, stiffness and spatial clover norm are finite here. For each spatial field off that null set the spectral projector onto $[0,a]$ eventually vanishes as $a$ decreases to zero; the half-Laplacian is independent of $m$. Dominated convergence and $\|B_m^{-1}\|\le(1-1/2592)^{-1}$ bound the supremum over mass at this fixed cutoff. For large $N$ the uniform cumulative limit of the [spatial spectral theorem](magnetic_row_resolvent.md) and the $O(a^2)$ limiting edge bound apply. For each tolerance first choose the large-$N$ threshold using uniformity in $a$, then decrease $a$ for the remaining finite set. This gives (4).

Consequently $f=1-S_l$ alone, of degree $l+1$ and divisible by $x^2$, approximates the original row in the positive square uniformly in *all* admitted cutoffs and masses. Indeed the error is at most
$$
 \mu_N([0,a])+\mu_N([0,6])(1+l)^2(1-a/6)^{2l}
$$
in squared norm. The total mass has a common bound by its uniform large-$N$ limit and compactness for each remaining $N$. Take $l\to\infty$ then $a\downarrow0$. This proves that $\sup_{N,m} e_{N,D}\to0$. Equation (1) gives a degree rate in the specified iterated limit. The finite-prefix argument supplies no rate for this stronger supremum.

## Error on the original signed determinant

In the integrated numerator retain its original full-current coefficients $G_+=-\partial_0^c c_2$ and $\partial_0^c c_1$. Write $P_f/Z_N^2=-G_+ b_2(f)-(\partial_0^c c_1)b_1(f)$ using the mixed rows of the [signed spectral identity](magnetic_filtered_ward.md). For an optimal finite-cutoff filter that identity gives
$$
 \frac{|P-P_f|}{Z_N^2}\le e_{N,D}
 \sqrt{\frac{2G_+}{\beta t}
    \left(G_+^2+\frac{(\partial_0^c c_1)^2}{3+2(1-t^{-2})/3}\right)} .   \tag{5}
$$
The denominator uses the same two errors. With $d=\partial_0^c c_1$, keep the original Wronskian $W=c_1d+c_2G_+$ and set $\widehat\delta_f/Z_N^2=W-c_1 b_2(f)+c_2 b_1(f)$. The native formula $\widehat\delta/Z_N^2=c_1\tau_2-c_2\tau_1$ then gives, for any two real coefficients $u,v$,
$$
 \frac{|u(P-P_f)+v(\widehat\delta-\widehat\delta_f)|}{Z_N^2}
 \le e_{N,D}
 \sqrt{\frac{2G_+}{\beta t}
    \left[(uG_++v c_1)^2+
       \frac{(u d-v c_2)^2}{3+2(1-t^{-2})/3}\right]} .                 \tag{6}
$$
Indeed both errors pair the single residual $1-f$ against the two densities in the [joint estimate](magnetic_filtered_ward.md). The same inequalities hold for any stated filter with its own measured positive squared error in place of the minimum. In particular (6) applies to the physical mass comparison $P-r\widehat\delta$ for any fixed trial $r$.

Thus a negative filtered reading exceeding this error in absolute value certifies the negative unfiltered numerator at that same cutoff and mass. This uses two independently integrated columns and the cutoff's true signed normalization. The cap-uniform leading coefficient of the positive-source error in units $D^{-2}$ is $72\sqrt3/(\pi\sqrt{1+m})$ after refinement. Neither the variational estimate nor the stencil replay evaluates the signed filtered reading. The negative-endpoint sign on the prescribed trajectory remains open.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d5536674f02d0409208b981d8e145311de30a35e
[hop]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/PCAC/Bare.lean#L43-L61
[subpole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_signed_ward_magnetic_time.md
