# Spin-two component of the original supercurrent shell

Use the [signed Wilson shell theorem](mesoscopic_supercurrent_shells_review.md) at $g^2=K/\log N$, $K>0$, with $m_N\to0$ and $-d_0(\beta)/2\le m_N\le1/2592$. Use its common diverging fine separations $R\le L_N\le\sqrt N$. In the following Wick fields $F_{ij}$ is the original clover divided by $g$, and $\lambda$ is the original gluino. The coordinates are the original orthonormal Euclidean axes. Write $S_{\mu,\beta}$ for spin component $\beta$ of the original two-sided supercurrent, with its two endpoints and their half weights. The one-shell action on this current in the signed tangent limit is $\delta_\alpha S_{\mu,\beta}$, with the outer odd current ordered first. The shell test is one near the central current and zero near all other insertions.

In the product of the two spin indices take the vector coefficient
$\tfrac14\operatorname{tr}[(\delta S_\mu)C\gamma_\nu]$, where the matrix $\delta S_\mu$ has outer spin as its row and central spin as its column. The factor $1/4$ is the inverse of $\operatorname{tr}(\gamma_\nu^2)=4$. Its symmetric part in $\mu,\nu$ is **twice** the following Wick field, with the displayed Majorana coefficient fixed by the shell:
$$
 T_{\mu\nu}
 = :F_{\mu\rho}^a F_\nu{}^\rho{}_a:
   -\tfrac14\delta_{\mu\nu}:F_{\rho\sigma}^a F^{\rho\sigma}{}_a:
   +\tfrac18:\bar\lambda^a
       (\gamma_\mu\overleftrightarrow\partial_\nu+
        \gamma_\nu\overleftrightarrow\partial_\mu)\lambda_a: .
 \tag{1}
$$
The two-sided derivative differentiates the right factor minus the left factor. Color contractions use the original adjoint metric. The finite-lattice representative of (1) uses a centered covariant difference, transporting the two neighboring gluinos to the insertion. Wick subtraction uses the free lattice covariances at the actual offsets as in the single-shell theorem. A connected pair also removes deterministic subtractions. The statement is an equality of limits against every fixed, separated, color-invariant Wick word; a derivative of a free equation of motion vanishes there.

**Vector projection.** For each positive coordinate plane $p=(i,j)$ write $\Gamma_p=\gamma_i\gamma_j$. In the current $-\Gamma_p\gamma_\mu F_{ij}\lambda$, varying the gluino with the original shell gives the curvature coefficient $\tfrac14\operatorname{tr}(\gamma_\nu\Gamma_p\gamma_\mu\Gamma_q)$ between planes $p,q$. This uses $C^{-1}(\Gamma_q\gamma_\mu)^T C=\gamma_\mu\Gamma_q$. Symmetrization in the two commuting curvatures gives twice the first two terms in (1). For example two distinct planes sharing axis $3$, namely $13$ and $23$, have coefficient two for $\mu=1,\nu=2$. In the diagonal case a single plane contributes its square with sign $+1$ if it contains $\mu$ and $-1$ otherwise.

Varying the clover gives $(\gamma_i\partial_j-\gamma_j\partial_i)\lambda$. Moving the differentiated gluino through the central gluino reverses the original minus sign. For the coefficient of $\partial_j\lambda$ the sum of Clifford products after that reordering is
$$
 \sum_{\substack{i\ne j\\\mathrm{coordinate\ axes}}}
 \gamma_i\gamma_j\gamma_\nu\gamma_i
 =4\delta_{j\nu}I-\gamma_\nu\gamma_j .
$$
The complete fermion projection is therefore $:\bar\lambda\gamma_\mu\partial_\nu\lambda:
 -\tfrac14:\bar\lambda\gamma_\mu\gamma_\nu\gamma^j\partial_j\lambda:$.
The second term has zero contractions at separated points. Since $C\gamma_\mu$ is symmetric, $:\bar\lambda\gamma_\mu\lambda:=0$ in each color and its derivative converts the remaining one-sided derivative to half the two-sided derivative. Symmetrizing in $\mu,\nu$ gives twice the fermion term in (1).

**Two-point function.** At rescaled Euclidean displacement $x\ne0$ let $I_{ij}(x)=\delta_{ij}-2x_ix_j/|x|^2$ be reflection orthogonal to $x$ in the Euclidean metric. In the signed Wilson ensemble the connected pair of original lattice representatives satisfies
$$
 \lim_{N\to\infty}R^8
 \langle T_{ij}(\lfloor R x\rfloor)T_{kl}(0)\rangle_c
 =\frac{15}{\pi^4|x|^8}
   \left[\tfrac12(I_{ik}I_{jl}+I_{il}I_{jk})
                  -\tfrac14\delta_{ij}\delta_{kl}\right] .           \tag{2}
$$
In particular the two contributions to the $12,12$ shear at $x=re_0$ are $6/(\pi^4r^8)$ from the clovers and $3/(2\pi^4r^8)$ from the Majorana field. The mixed connected term vanishes by independence in the tangent hierarchy.

For the calculation set the time separation to one by homogeneity. In units of $1/\pi^2$ the curvature covariance on positive planes is diagonal, with sign $I_{ii}I_{jj}$ on plane $ij$. The two cross-pairings of the curvature squares give four times the bracket of (2) per color in units of $1/\pi^4$. For the Majorana bilinears use the kernel $S(u)=\gamma_i u^i/(2\pi^2|u|^4)$. In each ordered term differentiate
$$
 -\operatorname{tr}\big(\gamma_i S(u)\gamma_k S(v)\big)
$$
by $(\partial_{u^j}+\partial_{v^j})(\partial_{u^l}+\partial_{v^l})$ and evaluate at $u=e_0$, $v=-e_0$. These plus signs follow from the two opposite coordinate differences inside the closed loop. The two Majorana cross-pairings are equal: in the second pairing transpose the spin chain and exchange the two legs in each antisymmetric bilinear. Multiply the four terms from symmetrizing the axes by $2/8^2$. They give precisely one copy of the bracket per color in units of $1/\pi^4$. The [exact Clifford calculation](verify_stress_multiplet.py) verifies the two variations and all 256 tensor entries on this axis. Euclidean covariance of the free kernels then rotates the formula to each nonzero $x$. The three adjoint colors supply $3(4+1)=15$.

At fixed fine separation all Wick words used here are bounded-degree original source tensors in a fixed patch. The signed microscopic theorem applies before any mesoscopic limit. The constant shell plateau separates the outer current from the central split endpoints and the other words. The free off-diagonal derivative estimates and the common diagonal thus identify the actual shell with the variation used above and the actual two-point function with (2). At fixed physical side $\ell$ the probed distance $\ell R|x|/N$ tends to zero. An interacting stress tensor at nonzero physical separation and the associated translation charges still require the physical current limit. The October pure theory has its own [stress normalization on the final phase spaces](../../october/reconstruction.md#two-stress-insertions-in-the-same-phase).

Direct integration of (1) against the negative forward window difference gives minus the coordinate derivative on each enclosed tangent Wick field. For the squared-clover pair at time-axis separation this is $-48/(\pi^4r^9)$, with the same overall sign as the two-current anticommutator after its spin coefficient is removed. [Independent calculation of the Maxwell and Majorana translation contacts](mesoscopic_stress_multiplet_review.md)
