# An exact resonant physical forest row at every negative critical-size Wilson mass

Let $N=3^j$ with $j\ge1$ so that the original repeated side-three forest has one terminal site on the fine $N^4$ torus. Its physical cell side $R$ is the spatial torus side, and $a=R/N$. For any prescribed $m<0$ tending to zero, in particular $m=-c/\beta$ for each fixed $c>0$ at physical logarithmic running, the properly smeared **ordinary** physical two-row and four-row Majorana contractions are unbounded over the invertible original fine and intermediate compact gauge histories. This holds at each sufficiently large fixed $N$, without changing its prescribed mass. The unnormalized complementary tensors are the original finite polynomials. No statement about the size of the integrated exceptional contribution follows from a pointwise pole.

**A reducing constant-spinor eigenspace.** Use constant fundamental spatial links whose adjoint actions are rotations $R_1,R_2$ through the same angle $\theta$ about the first and second color axes, respectively; all links along the third spatial direction are identity. Set the temporal links to identity except at the temporal seam, where the fundamental holonomy $i\sigma_3$ has adjoint action $\operatorname{diag}(-1,-1,1)$. Keep the original antiperiodic thermal spin sign. These are single-valued original $SU(2)$ fine configurations at every $N$. In the spatially constant subspace the Hermitian spatial half Laplacian is exactly

$$
      W_s=(1-\cos\theta)\operatorname{diag}(1,1,2).
$$

Its anti-Hermitian spatial Dirac part on $(\psi_1,\psi_2,0)$, where the entries are spinors in the three adjoint color components, lies in the third color direction and is, up to the common choice of rotation orientation, $\sin\theta(\gamma_1\psi_2-\gamma_2\psi_1)$. The spinors are constant at every fine site. Their temporal difference vanishes since the seam spin and adjoint signs cancel on the first two colors. Consequently the complex four-dimensional subspace

$$
 \mathcal E=\{(\psi_1,\psi_2,0)\text{ constant on the full torus}:
                  \gamma_1\psi_2=\gamma_2\psi_1\}
$$

has exact eigenvalue $\alpha=m+1-\cos\theta$ for both $D_m$ and $D_m^\dagger$ throughout the variation of $\theta$. Put $\theta_*=\arccos(1+m)$. On the spatially constant subspace, at $\theta_*$ the Hermitian part of $D_m$ is the nonnegative temporal half Laplacian plus $(-m)$ times the third-color projection. Its kernel consists of constant-in-time spinors in the first two colors only. Intersecting with the kernel of the spatial anti-Hermitian part gives precisely $\mathcal E$. Thus the orthogonal complement of $\mathcal E$ in zero spatial momentum has bounded inverse as $\theta\to\theta_*$ at each fixed $N$. On $\mathcal E$ the inverse is exactly $1/\alpha$.

**The original block detects the pole.** Set every independent intermediate compact link to identity. All these histories belong to the original compact domain and all their normalized gauge kernel factors are strictly positive. The actual forest $Q=Q_{(j)}$ has fine row matrix $N^{-2}$ times the ordered product of the two first-block spatial rotations with powers given by the first-block spatial offsets $r_1,r_2\in\{0,1,2\}$. Temporal first-block root paths avoid the temporal seam; the remaining higher-level paths are identity by this choice of intermediate data. Thus every fine row is constant in time, periodic of period three in each spatial coordinate, and involves only spatial Fourier momenta with components $0,2\pi/3,-2\pi/3$. With the opposite transport convention one takes the inverses and reverses the order, with the same bounds. At every such nonzero spatial momentum the free spatial half-Laplacian is at least $3/2$. Moving the two rotations from identity changes it by $O(\theta)$ in norm, so the full Hermitian part remains uniformly positive in those sectors at all sufficiently small $|m|$ near $\theta_*$. The temporal seam is spatially constant and preserves these momentum subspaces.

On the normalized constant site wave $N^{-2}\xi$ the image under $Q$ is the spinor $\xi$ with its adjoint color multiplied by

$$
          \frac{I+R_1+R_1^2}{3}\;\frac{I+R_2+R_2^2}{3} .
$$

A one-axis factor has singular value one on its axis and $|1+2\cos\theta|/3$ twice on the perpendicular plane. Thus the map on $\mathcal E$ has least singular value at least $[(1+2\cos\theta)/3]^2$ for these small angles. If $\Pi_{\mathcal E}$ is its fine orthogonal projection, $Q\Pi_{\mathcal E}Q^\dagger$ has exactly four nonzero eigenvalues, each at least $[(1+2\cos\theta)/3]^4$. The row-projected original covariance consequently satisfies the genuine finite-cutoff residue identity

$$
 \lim_{\substack{\theta\to\theta_*\\ D_m(\theta)\;\mathrm{invertible}}}
    \alpha\ QD_m(\theta)^{-1}Q^\dagger
          = Q(\theta_*)\Pi_{\mathcal E}Q(\theta_*)^\dagger .             \tag{1}
$$

Indeed only the listed Fourier sectors enter the compression and their complementary inverse stays bounded at this fixed $N$. There are invertible $\theta$ arbitrarily near $\theta_*$: the full determinant along this real analytic family is nonzero at $\theta=0$, where the flat momenta have a real Wilson zero only at a negative even integer or zero. Possible crossings in unobserved Fourier sectors do not change (1).

The original charge matrix commutes with the forest transports on its spin slots and is unitary. Right multiplication in (1) by $C^{-1}$ therefore gives the limit for the actual compressed skew Majorana covariance with exactly four nonzero singular values. In its skew normal form these are two singular pairs. Its two-row comass and four-row Wick comass at nonzero $\alpha$ are the largest singular amplitude and the product of the two largest paired amplitudes, respectively. After physical normalization they have poles of orders one and two with nonzero leading coefficients, multiplying $(a/R^4)$ and $(a/R^4)^2$, respectively. These poles persist at every fixed physical row resolution $R$ used here. Given any prescribed positive sequence of target magnitudes, choose invertible angles sufficiently close to $\theta_*$ at each $N$ to exceed them after both physical normalizations; continuity gives open compact neighborhoods with the same strict bounds. In particular hypotheses restricting to a single inverse test per gauge fiber cannot be justified by the true iterated smearing or by physical row normalization alone. The [signed spectral-lift bound](critical_mass_contractive_cofactors.md) concerns the original integrated complementary polynomials, including these resonances, and does not impose a pointwise inverse bound.

The [exact finite replay](verify_hierarchical_resonance.py) uses $\tan(\theta_*/2)=1/257$ and 3 time sites. It checks the full zero-spatial-momentum thermal Wilson matrix has rank 32 of 36, that both it and its adjoint annihilate the four stated spinors, and that the actual forest mean maps them with rank four. Equation (1) at general $N,m$ follows from the preceding argument.
