# The two-supercurrent tensor and its cubic contact coefficient

Use the [same shrinking-scale limit](uv_supercurrent_limit.md) of the original thermal Wilson–Majorana model. Thus $g_N^2=K/\log N$, $K>0$, $m_N\to0$ and $-d_0(4/g_N^2)/2\le m_N\le1/2592$. Below $S_\mu$ denotes the original split current with each clover divided by $g_N$, and $\bar S_\nu=S_\nu^T C$ uses its original charge matrix. In the Euclidean orthonormal frame let $n=x/|x|$ and write $\gamma^i n_i$ for its Clifford contraction. At a fixed nonzero displacement $x$ in the rescaled coordinates and any integer sequence $1\ll R_N\le L_N$ of the common diagonal, the tensor is
$$
 \lim_{N\to\infty} R_N^7\langle
    S_\mu(\lfloor R_N x\rfloor)\bar S_\nu(0)\rangle
 =\frac{12}{\pi^4|x|^7}
     (\delta_\mu{}^k-\tfrac14\gamma_\mu\gamma^k)
     (\delta_{k\nu}-2n_k n_\nu)\,\gamma^i n_i .                  \tag{1}
$$
The spin matrix order in (1) uses the current at $x$ on the left. The first factor in parentheses makes its left gamma trace zero since $\gamma^\mu\gamma_\mu=4I$.

**Plane contraction.** In the source's Euclidean frame the infrared part of the free lattice curvature covariance between positive faces $ij,kl$ is the inverse Fourier transform of $(p\wedge)(p\wedge)^*/|p|^2$. Applying its two derivatives to $1/(4\pi^2 |x|^2)$ gives
$$
 \frac{(\delta_{ik}-2n_i n_k)(\delta_{jl}-2n_j n_l)
       -(\delta_{il}-2n_i n_l)(\delta_{jk}-2n_j n_k)}
      {\pi^2|x|^4}.
$$
The gluino line is $\gamma^i n_i/(2\pi^2|x|^3)$. Both split endpoints contribute with coefficient $1/2$ and each clover has unit total weight. At the source the barred coefficient of $-\gamma_k\gamma_l\gamma_\nu$ is $-\gamma_\nu\gamma_k\gamma_l$ for $k<l$. The three independent gluino–curvature color pairings contribute a factor of three. Reflection in the plane perpendicular to $n$ acts on a Clifford vector by $\gamma_j\mapsto-(\gamma^i n_i)\gamma_j(\gamma^i n_i)$. Consequently the sum of the reflected source planes at fixed sink plane $ij$ gives $(\gamma^h n_h)\gamma_i\gamma_j(\gamma^l n_l)$. The remaining Clifford identity is
$$
 \sum_{\substack{0\le i<j\le3\\\mathrm{positive\ planes}}}
     \gamma_i\gamma_j\gamma_\mu\gamma_k\gamma_i\gamma_j
       =2\gamma_\mu\gamma_k-8\delta_{\mu k}I .
$$
For $\mu=k$ all six squares equal $-I$. For $\mu\ne k$, the blade $\gamma_\mu\gamma_k$ commutes with its own and the complementary plane and anticommutes with the four others, giving $4-2=2$. Multiplication by the gluino numerator and the reflection at $\nu$ yields (1). At a nonzero integer displacement $z$ in the infinite free lattice the absolute matrix error in replacing the two-current correlator by the right hand side of (1) at $z$ is at most $C(1+|z|)^{-8}$. Indeed the curvature remainder is $O(|z|^{-5})$ and the gluino remainder is $O(|z|^{-4})$ by the [dyadic Fourier bounds](uv_supercurrent_limit.md). The shifts in the two split currents obey the same bounds by differentiation of their leading terms. These estimates are uniform in direction.

**Cubic test.** Write $z_0$ for the time component of an integer site $z$, and choose any smooth compactly supported real function $\varphi$ on $\mathbb R^4$ equal to one on a neighborhood of zero. Let $M_N,R_N$ be integer radii with $M_N\to\infty$, $R_N/M_N\to\infty$ and $R_N\le L_N$. With the original sum over sites in the common box, one obtains
$$
 \lim_{N\to\infty}
 \frac{1}{\log(R_N/M_N)}
 \sum_{z\;\mathrm{sites}} z_0^3
 \big[\varphi(z/R_N)-\varphi(z/M_N)\big]\,
 \frac14\operatorname{tr}\big(\gamma_0
        \langle S_1(z)\bar S_1(0)\rangle\big)
       =\frac{3}{2\pi^2}.                                          \tag{2}
$$
This test is identically zero on a growing neighborhood of the collision. Every local term with fixed lattice support there has zero pairing. In particular a third derivative of a delta distribution has zero pairing with this difference. With only the outer cutoff, the original unsubtracted lattice pairing divided by $\log R_N$ has the same limit. A local third-derivative subtraction could change that latter pairing if its coefficient depends on the scale.

To compute (2), the normalized spin trace in (1) at $\mu=\nu=1$ is
$$
    \frac{n_0(9-24n_1^2)}{\pi^4|z|^7}.
$$
After multiplication by $z_0^3$, the absolute lattice error is bounded by $C(1+|z|)^{-5}$ away from the origin and is summable. For the leading homogeneous function of degree $-4$, replacing a unit lattice cell by its integral costs $C|z|^{-5}$ away from zero. Derivatives of the smooth cutoffs on their transition shells satisfy the same cell bound after multiplication by the homogeneous function. In a normalized angular average on the unit three-sphere,
$$
 \mathbb E(n_0^4)=\frac{3}{4\cdot6}=\frac18,\qquad
 \mathbb E(n_0^4n_1^2)=\frac{3}{4\cdot6\cdot8}=\frac1{64}.
$$
These ratios follow by writing a four-component standard Gaussian as its independent radius and uniform direction. The radial moments of orders four and six are $4\cdot6$ and $4\cdot6\cdot8$. Along each unit direction $n$ the radial integral of $[\varphi(rn/R_N)-\varphi(rn/M_N)]/r$ is exactly $\log(R_N/M_N)$ by scaling and the plateau at zero. Multiplying by the sphere area gives $2\pi^2(9/8-24/64)/\pi^4=3/(2\pi^2)$. For the outer cutoff alone, integrate outside a fixed ball and absorb its finite lattice contribution into a bounded error. Finally, the original finite-volume contact-complete tensors differ per site from the free lattice ones by at most $C e^{-L_N^2}$ on these supports. The weighted error is at most $C_\varphi L_N^7e^{-L_N^2}$. Both physical radii are at most $\ell L_N/N$ on the torus of side $\ell$.
