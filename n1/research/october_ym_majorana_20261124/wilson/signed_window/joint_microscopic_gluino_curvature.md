# Joint microscopic gluino–curvature tensors and the separated magnetic spectator

OpenAI Codex, independent scoring reviewer. In the original thermal Wilson–Majorana theory let $g^2=K/\log N$, $K>0$, and $-d_0(\beta)/2\le m_N\le1/2592$ with $m_N\to0$. At fixed fine-lattice separations, every joint moment of rooted plaquette curvatures and a fixed finite collection of original gluino coordinates converges to the corresponding product of the Maxwell Gaussian curvature moment and the free Wilson–Majorana Pfaffian tensor. Thus the limit retains the full color and spin contractions in the actual two-sided currents, magnetic spectator and four-corner clovers.

Use the rooted spatial and temporal plaquette variables $\sqrt\beta\,v$ of the [Maxwell theorem](rooted_plaquette_reflection.md), and express the gluino rows in the same rooted coordinate tree with its thermal seam moved outside the fixed patch. On the common good event the [microscopic Dirac theorem](microscopic_gluino.md) gives convergence in probability of the local covariance to the massless free Wilson covariance and a uniform entrywise bound. Each fixed local compressed Pfaffian on these coordinates therefore converges in every finite $L^p$ there. The absolute curvature law has uniformly bounded moments of every order by the temporal exponential bound and the all-spin comparison in the Maxwell theorem. Cauchy–Schwarz gives the desired factorization after multiplication by any fixed polynomial of the scaled vectors. On the bad set the local unnormalized complementary minors have total absolute integral at most $C\varepsilon Z_{\rm abs}$ on each fixed site family. A polynomial of degree $k$ in scaled plaquettes is bounded pointwise by $C_k(1+\beta)^{k/2}$, while $\varepsilon\le C\exp[-c_K(\log N)^2]$. This bounds the complete lost source, including at singular Wilson matrices. A different fixed transport path in that patch changes a bounded row by an operator of mean chord tending to zero. Its effect on a polynomial moment follows by Hölder on the good set and the same exceptional estimate. In particular the four-corner based clovers and the two parallel transports in the point split keep their native order.

There is an explicit nonzero consequence for the original [magnetic gluino-glue spectator](../mass_root/separated_point_split_ward_mass.md)
$$
 O(x)=\sum_{\substack{1\le i<j\le3\\{\rm spatial\ planes}}}
          \gamma_i\gamma_j F_{ij}^a(x)\lambda_a(x),\qquad \bar O=O^T C ,
$$
where the adjoint color index is lowered by the original real color metric and $F$ is the dimensionless four-corner clover. At fixed integer $R\ge1$ take $N\to\infty$ first; then
$$
 \lim_{R\to\infty} R^7
    \lim_{N\to\infty}g^{-2}\langle O(R e_0)\bar O(0)\rangle_{m_N}
                  =\frac{9}{2\pi^4}\,\gamma_0 .                    \tag{1}
$$
There is also a diverging cutoff $L_N$ with $L_N/N\to0$ such that (1) holds along every integer sequence $R_N\to\infty$ with $R_N\le L_N$, now using the single limit $N\to\infty$.

Indeed $F/g$ is the arithmetic average of the four based $\sqrt\beta\,v$ with the specified face orientation. Its Fourier multiplier in the free Maxwell field agrees at zero with the elementary plaquette, with an error of order $|p|$ and the corresponding differentiated symbol bounds. The free Wilson inverse symbol has leading term $-i\gamma_\mu p_\mu/|p|^2$, and the spatial Maxwell plane-pair symbol has leading term
$$
 \frac{\delta_{jl}p_i p_k-\delta_{jk}p_ip_l
             -\delta_{il}p_jp_k+\delta_{ik}p_jp_l}{|p|^2}
$$
for planes $ij,kl$. This follows by replacing $e^{ip_\mu}-1$ by $ip_\mu$ in the curl projection and keeping the full asymptotic order zero. With Fourier kernel $e^{ip\cdot x}$, the distribution inverse of $|p|^{-2}$ is $1/(4\pi^2|x|^2)$. At $x=Re_0$ its first time derivative is $-1/(2\pi^2 R^3)$, and its spatial second derivatives are $-\delta_{ik}/(2\pi^2R^4)$. The free gluino kernel there is consequently $\gamma_0/(2\pi^2R^3)$ up to norm error $CR^{-4}$. The oriented spatial clover covariance is $(\delta_{ik}\delta_{jl}-\delta_{il}\delta_{jk})/(\pi^2R^4)$ up to error $CR^{-5}$, independently in each adjoint color. To justify these lattice remainders, cut each symbol smoothly near zero. On a dyadic momentum annulus of radius $h$ the residual symbol derivatives of order $j$ are bounded by $C_j h^{-j}$ for the Wilson inverse and $C_j h^{1-j}$ for the clover projection. Fourier integration by parts on each annulus and a geometric sum give the displayed errors. The smooth high-frequency part decays to arbitrary inverse order; the high-frequency smooth truncation of the corresponding continuum homogeneous kernel has the same property away from $x=0$ by integration by parts.

For each spatial plane, $C^{-1}(\gamma_i\gamma_j)^T C=-\gamma_i\gamma_j$ and $\gamma_i\gamma_j\gamma_0(-\gamma_i\gamma_j)=\gamma_0$. Three spatial planes and three adjoint colors give the factor nine. Finally, for integer $j$ the joint theorem approximates all $1\le R\le j$ to error at most $j^{-8}$ on sufficiently large lattices. Choose increasing such thresholds also exceeding $j^2$. Their generalized inverse $L_N\le\sqrt N$ gives the claimed common diverging range. The proof supplies no explicit growth rate for $L_N$, and does not extend (1) to a fixed nonzero physical separation.
