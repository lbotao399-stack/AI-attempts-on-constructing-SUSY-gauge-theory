# Exact thermal resonances at flat minimizing histories

Let $j\ge1$, $n=3^j$, and hold all spatial links fixed to identity. Put the terminal temporal holonomy $i\sigma_3$ on its seam, with ordinary antiperiodic spin structure, and take the complete nested staircase as the history. The fine connection is flat; all its plaquettes and all normalized transition costs equal their minimizing values. The adjoint action of this holonomy is minus identity on the color plane spanned by the first two Pauli directions, canceling the thermal minus sign there. In the simultaneous forest frames $Q_{(j)}$ is the coisometric average on each fine side-$n$ cell. Write $P=Q_{(j)}^\dagger Q_{(j)}$ for its cell-constant orthogonal projection and $p=2/(n-1)$. The centered finest precision in the [physical fixed-depth formula](finite_depth_integrated_saddle.md) is $L=D_W(m)+pP$.

For a constant spinor in that two-color plane, each covariant difference vanishes, $P\psi=\psi$, and
$$
 L\psi=(m+p)\psi .
 \tag{1}
$$
Take an even number of terminal cells in one spatial direction with fine coordinate $x$. The spinor obtained by multiplying such a constant by $\cos[\pi(x+1/2)/n]$ has zero sum on each cell: its values in one interval pair with their negatives on reflection about the midpoint. The sign alternates between consecutive cells, and even terminal period ensures fine periodicity. Its only nonzero Laplacian contribution has eigenvalue $2[1-\cos(\pi/n)]$. Hence
$$
 P\psi=0,\qquad
 \operatorname{Re}L\psi=[m+2\sin^2(\pi/(2n))]\psi .
$$
Together with the known Neumann bound these two tests show that the best uniform real-part minimum *at staircases* is exactly $m+\min\{p,2\sin^2(\pi/(2n))\}$. At zero mass the lifted inverse norm is at least $(n-1)/2$ by (1). At $m_j=-2/(3^j-1)$ the physical minimizing history has a singular lifted matrix in at least eight spin-color coordinates. These masses approach zero from below and belong to $[-1/2592,0]$ starting at $j=8$.

## Exact kernel dimension and saturation

On a torus with one terminal cell in each direction and $j\ge2$, the above kernel at $m=-p$ has exactly eight coordinates. In the transverse two-color sector $P$ projects onto the global constants, so the other periodic momenta see the ordinary Wilson symbol. Its squared singular value is
$$
 \left[m+\sum_{\substack{\mu=0,1,2,3\\\mathrm{lattice\ axes}}}
 (1-\cos k_\mu)\right]^2+
 \sum_{\substack{\mu=0,1,2,3\\\mathrm{lattice\ axes}}}\sin^2 k_\mu .
$$
As $n$ is odd, every nonzero periodic momentum has a nonzero sine component. In the remaining axial color sector, the temporal momentum is $(2s+1)\pi/n$ modulo $2\pi$. Unless it equals $\pi$, its sine has magnitude at least $\sin(\pi/n)\ge3/n>p$ for $n\ge9$ (use concavity on $[0,\pi/6]$). At $k_0=\pi$ the first square has magnitude before squaring at least $2-p>p$. Hence the entire axial-sector unpinned Wilson matrix has smallest singular value strictly greater than $p$, and adding $pP$ preserves its invertibility without requiring that pin to commute with temporal momentum. This accounts for every mode.

With $c_j=(1-3^{-j})/2$, the repeated normalized Gaussian has $p=3^{-j}/c_j$. At $m\ne-p$ near the resonance the exact terminal retained matrix on the constant transverse sector is
$$
 c_j^{-1}-\frac{3^{-j}c_j^{-2}}{m+p}
       =\frac{m}{c_j(m+p)} .
$$
The bare charge matrix preserves this sector and its orthogonal complement. Thus the oriented finest scalar Pfaffian on this flat history has a zero of exact order four in $m+p$, times a nonvanishing complementary Pfaffian. For eight independent terminal generators in the transverse sector the highest quadratic-exponential coefficient contributes the fourth power of $m/[c_j(m+p)]$ times the nonzero oriented Pfaffian of its restricted charge matrix. Multiplying gives a finite, nonzero value at the resonance. This reproduces the exact degree-eight saturation on a physical global minimizing history. It rules out a depth-uniform nonvanishing centered Pfaffian or uniformly bounded Gaussian inverse on a fixed signed interval containing zero. The original polynomial integral over rough and smooth histories still retains all its source degrees.

## The exact integrated eight-source response at the resonance

Keep one terminal cell, fixed $j\ge2$, the same prescribed terminal toron and $m=-p+gs$ for a fixed real $s$. Write $Z_{\rm gauge}(g,V)>0$ for the complete constrained gauge integral with every original gauge kernel and bare gauge weight, omitting only the fermion polynomial. Division by this number is used to compare the true scalar and retained coefficients; it cancels from their final ratio. Let $R$ be the oriented Pfaffian ratio of the complementary finest matrix at its flat history and $m=-p$, removing the eight constant transverse directions. It is strictly positive: the other transverse modes stay nonsingular for all $-p\le m\le0$ by their nonzero sine vectors, and the axial unpinned singular-value bound above stays strictly greater than $p$ on that whole interval. At $m=0$ the lifted Pfaffian is positive and the removed factor equals $p^4>0$.

In the forest-fixed gauge integral let $w=gz$ be the full list of multiplicative Pauli coordinates of all earlier link levels about the flat history and $H$ its tree gauge Hessian. Under the positive pure gauge law $z$ converges, with all fixed moments, to the centered real Gaussian with covariance $H^{-1}$. In fact the [flat global comparison](variational_constant_curvature.md) has zero force and gives $S_{\rm cl}(w)\ge c\|w\|_2^2$ on principal coordinates at this fixed finite depth. The exact normalized energy $S_g$ dominates $S_{\rm cl}$, vanishes at the origin with its first derivatives, has $D^2 S_g(0)\to H$, and has bounded third derivatives on an inner tube. The Haar densities in these bounded coordinates are uniformly bounded and positive at zero. Thus after rescaling and cancellation of the common constants, dominated convergence by a polynomial times $e^{-c\|z\|_2^2}$ proves the assertion. All kernel and fine and intermediate gauge coordinates stay in this expectation.

Let $a_\mu(z)$ be the mean, over all finest sites, of the third-color infinitesimal adjoint rotation on a positive fine $\mu$-link after stripping its flat background, with the fine link obtained from the actual nested coordinates $z$. This is a real linear form. Write $J$ for the generator of unit Cartan rotations on the two-color transverse plane; $J^2=-I$. In that plane the flat spin-and-color covariant shifts are the identity on constant spinors, including at the seam. The forward Wilson hopping projector is $(I-\gamma_\mu)/2$, and the backward one is $(I+\gamma_\mu)/2$, both with the usual negative hopping coefficient. The infinitesimal backward shift, reindexed over its edge, has the opposite sign to the forward shift; the adjoint Cartan generator commutes with the flat seam. Projection to the constant transverse spinors therefore gives the first precision variation
$$
 s I+\left(\sum_{\substack{\mu=0,1,2,3\\\mathrm{lattice\ axes}}}\gamma_\mu a_\mu(z)\right)\otimes J .
$$
The other two adjoint generators have zero compression to the transverse color plane. The pin has exactly zero variation in the nested forest coordinates. At least one $a_\mu$ is nonzero: vary a single finest nonforest link in the Cartan direction with all other independent relatives fixed. Its own finest positive-link coefficient in the mean is $1/V_0$. Let $\Sigma$ be the $4\times4$ covariance of these four linear forms under $H^{-1}$; it is positive semidefinite with strictly positive trace.

The oriented Pfaffian ratio of this eight-coordinate block equals $(s^2+|a|^2)^2$. Indeed the Euclidean Clifford square is $|a|^2 I$, the two-color generator has eigenvalues $\pm i$, and the determinant is $(s^2+|a|^2)^4$. Both Pfaffian and the displayed square are polynomials, and they coincide at $a=0$ for all $s$, which fixes their common orientation. The full skew matrix is block diagonal at the unperturbed point. Its complementary block is invertible, so the effective eight-coordinate first derivative equals its direct compression: both off-diagonal blocks start at order $g$ and their Schur product starts at degree two. In the full Pfaffian Taylor expansion at this rank defect every term of total degree less than four in $m+p,w$ vanishes, since at least four varied skew factors are needed to cover eight null indices. At fixed $j,V$ this also bounds the absolute scalar polynomial on the real compact fiber by $C(|m+p|+\|w\|_2)^4$ near zero, and on the rest by a finite constant. The Gaussian domination above then permits division by $g^4$ and termwise convergence. For the true integrated scalar this gives
$$
 \lim_{g\downarrow0}g^{-4}\frac{\rho_j(V,0,0)}{Z_{\rm gauge}(g,V)}
   =c_j^6 R\big[s^4+2s^2\operatorname{tr}\Sigma
         +(\operatorname{tr}\Sigma)^2+2\operatorname{tr}(\Sigma^2)\big]>0 .
 \tag{2}
$$
The last equality uses the ordinary fourth Gaussian moment. In particular the body is nonzero for sufficiently small $g$ at fixed $s$.

Choose oriented orthonormal spin-color coordinates $\chi_1,\ldots,\chi_8$ for the transverse terminal sector and set the other terminal coordinates to zero. Their exact unnormalized degree-eight coefficient is a continuous function of the compact gauge history and mass, since the original finite Berezin integral is polynomial. Its gauge expectation tends to its value at the flat minimizing field; the calculation above gives $c_j^6R(p/c_j)^4\operatorname{Pf}(C|_{\perp})$, where $C|_{\perp}$ is the charge matrix on these eight transverse coordinates. Hence the physical scalar normalization yields
$$
 \lim_{g\downarrow0} g^4
 \frac{[\chi_1\cdots\chi_8]\rho_j(V,\chi,0)}{\rho_j(V,0,0)}
 =\frac{(p/c_j)^4\operatorname{Pf}(C|_{\perp})}
   {s^4+2s^2\operatorname{tr}\Sigma+(\operatorname{tr}\Sigma)^2
                                  +2\operatorname{tr}(\Sigma^2)}\ne0.
 \tag{3}
$$
This is a divergence of the normalized coefficient after all compact gauge and earlier Majorana integrations at prescribed $V$, with every physical scalar factor canceling in the ratio. On the single terminal cell a uniform bound on the scalar-subtracted connected logarithm at any fixed positive retained radius would bound the normalized polynomial by exponentiation. Thus any fixed signed mass interval containing zero fails such a coupling- and depth-uniform bound on this family. The result concerns a prescribed flat terminal field and the indicated thermal finite volumes.

## Explicit covariance of the four Cartan means

At this flat toron the quadratic gauge action and the gauge transformations preserve the Cartan direction and its orthogonal two-color plane. In the Cartan sector write $h_{i,\mu}$ for the mean, over its $V_i$ sites, of the positive $\mu$-edge tangent on level $i$, before rescaling by $g$. In the limiting variables $z$ this notation refers to the corresponding linear tangent. For the actual 81-path linear mean $B$, its directionwise spatial mean equals three times the corresponding incoming mean. Indeed at a fixed offset the two endpoint connectors cancel under the sum over all periodic roots, and the three translated line segments, summed over all roots and offsets, each visit every fine site once. Conversely a constant link tangent is sent to the constant triple. Thus $B$ maps globals of zero directional mean to zero directional mean. The Wilson curl vanishes on constants. The full harmonic quadratic contribution is exactly
$$
 \frac12\sum_{\substack{1\le i\le j\\\mathrm{blocking\ levels}}}V_i
        \sum_{\substack{\mu=0,1,2,3\\\mathrm{lattice\ axes}}}
       (h_{i,\mu}-3h_{i-1,\mu})^2,\qquad h_{j,\mu}=0 .
$$
There are no cross terms with the complementary mean-zero Cartan fields. Passing to the forest section gives the same Gaussian for these means: all Cartan infinitesimal gauge gradients on a periodic lattice have zero spatial mean, and their subspace lies wholly in the complementary sector. The full space modulo the earlier vertex gauge orbits hence factors linearly into these harmonics and the mean-zero quotient. The nonforest coordinates form a linear section with constant Jacobian for this quadratic calculation. The two charged colors decouple as well.

The quantities $h_{i,\mu}-3h_{i-1,\mu}$ are therefore independent centered Gaussian coordinates of variances $V_i^{-1}$. For the mean $a_\mu=h_{0,\mu}$ used above, solve backwards from $h_{j,\mu}=0$. With $V_i=81^{j-i}$ this gives the exact covariance
$$
 \Sigma=\nu_j I_4,\qquad
 \nu_j=\sum_{\substack{1\le i\le j\\\mathrm{blocking\ levels}}}
             \frac{9^{-i}}{81^{j-i}}
       =\frac{9(n^2-1)}{8n^4}.
$$
Consequently the polynomial in (2)–(3) is $s^4+8\nu_j s^2+24\nu_j^2$. At the exact mass $m_j$, (3) reduces to
$$
 \lim_{g\downarrow0}g^4
 \frac{[\chi_1\cdots\chi_8]\rho_j(V,\chi,0)}{\rho_j(V,0,0)}
  =\operatorname{Pf}(C|_{\perp})\,
     \frac{2048n^{12}}{243(n-1)^{10}(n+1)^2}.
 \tag{4}
$$
The [exact symbolic replay](verify_flat_thermal_resonances.py) checks the eight-coordinate Pfaffian in all four tangent directions and the harmonic inverse and normalization at depths one through nine. In the iterated limit taking $g\downarrow0$ at fixed $j$ first, then $j\to\infty$, this equals $2048\operatorname{Pf}(C|_{\perp})/243$.
