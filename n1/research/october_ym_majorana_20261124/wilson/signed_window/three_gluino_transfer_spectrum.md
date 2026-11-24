# Spectral measure of a physical odd three-gluino operator

Use the [fixed-time singlet theorem](signed_multitime_gluino_singlets.md) at any real $m_N\to0$ on the thermal cubic $N^4$ Wilson lattice with $g_N^2=K/\log N$, $K>0$. At a single spatial site fix one canonical spin component. In the three real orthonormal adjoint color directions let $b_j=c_j+c_j^*$, with $c_j$ the existing canonical annihilator. The physical operator $O=i b_1 b_2 b_3$ is odd, Hermitian and $O^2=I$. Its color transform multiplies the completely antisymmetric product by the determinant of the adjoint rotation, which is one. It therefore acts within the physical Hilbert space without introducing static charges. Its mean is zero by fermion parity.

Let $T$ be the original positive thermal transfer there. For $0<\lambda_j,\lambda_l$ in its spectrum, with orthonormal eigenstates $j,l$, put mass
$$
 \frac{\lambda_j^N}{\operatorname{Tr}T^N}|\langle l|O|j\rangle|^2
 \quad\text{at}\quad E=\log(\lambda_j/\lambda_l).
 \tag{1}
$$
The energy is in units of one fine time step. The Wilson convolution has strictly positive coefficients in every finite representation, and the slice multipliers are invertible at fixed lattice, so $T$ has trivial kernel on its physical space. The masses in (1) sum to one. Hermiticity gives detailed balance: the mass at the reflected energy $-E$ for $E>0$ is $e^{-NE}$ times the mass at $E$. The Laplace moment at each integer $0\le t\le N$ is the normalized transfer two-point function with gap $t$.

In the limit, (1) is supported on $[0,3\log 7]$. It is the distribution of the sum of three independent values of the free one-particle Wilson energy, with each spatial momentum independently uniform in the Brillouin zone. More explicitly, for components of spatial momentum in the three orthonormal lattice directions put
$$
 B(p)=1+\sum_{j\;\mathrm{spatial\ axes}}(1-\cos p_j),\qquad
 \cosh E(p)=\frac{B(p)^2+1+\sum_{j\;\mathrm{spatial\ axes}}\sin^2 p_j}{2B(p)},\qquad E(p)\ge0 .
 \tag{2}
$$
**Free transfer computation.** At flat links the canonical pair shear in the $(p,-p)$ creation and annihilation rows has off-diagonal spin matrix $A$ with $AA^*=\sum_j\sin^2p_j\,I$ by the Pauli anticommutator. The middle occupation factor has conjugation eigenvalues $B,B^{-1}$. Multiplying its two triangular shear factors gives spin-diagonal blocks $(B^2+\sum_j\sin^2p_j)I/B$, $I/B$ and off-diagonal blocks $A/B,A^*/B$ in the one-particle transfer. Its two reciprocal eigenvalues in each spin pair have trace $2\cosh E(p)$ and determinant one. For $x_j=1-\cos p_j$ and $v=\sum_{l\ne j}x_l$ over the other two spatial axes,
$$
 2B^2\partial_{x_j}\cosh E=2+2v+v^2+\sum_{l\ne j}x_l^2>0 .
$$
Thus $E$ ranges from $0$ to $\log7$, with zero only at $p=0$.

A local one-color field $b_j$ applied to the free vacuum creates a one-quasiparticle state. The coefficient row has squared canonical row norm two at every momentum. Taking the row adjoint exchanges the two eigenspaces at momenta $p$ and $-p$, preserves their norms, and preserves this particular real local row. Consequently the squared norms of its creating projections at $p$ and $-p$ sum to two; $E(p)=E(-p)$. The spectral weight of $b_j$ on any function of $E$ is therefore exactly the normalized spatial momentum integral. The three colors have independent canonical vacuum contractions. Every cross-color contraction vanishes and $O$ is Hermitian, so the free two-point function at integer $t\ge0$ is
$$
 \left[\int_{[-\pi,\pi]^3} e^{-tE(p)}\,\frac{d^3p}{(2\pi)^3}\right]^3 .                \tag{3}
$$
The [multitime transfer proof](signed_multitime_gluino_singlets.md) applies directly to this bounded canonical singlet, as well as to the coherent source words treated there. Hence (3) is the limit of the thermal Laplace moments of (1).

**Recovery of the entire measure from these moments.** Push (1) forward by $E\mapsto e^{-|E|}$ to the compact interval $[0,1]$. Its $t$th power moment and the original $t$th Laplace moment differ by an integral over $E>0$ with integrand $(e^{tE}-e^{-tE})e^{-NE}$. This is bounded by $2tE e^{-(N-t)E}\le 2t/[e(N-t)]$ for $N>t>0$, and the corresponding positive-energy mass is at most one. Thus all compact-interval power moments converge to those of the sum-energy distribution just computed under the map $E\mapsto e^{-E}$. Polynomial density gives weak convergence there. The limit stays away from the compactification point zero, which gives tightness in $|E|$. The mass at $E\le-\epsilon$ is at most $e^{-N\epsilon}$ for each fixed $\epsilon>0$. This proves ordinary weak convergence on the signed energy axis. In particular the entire microscopic real-time autocorrelation converges pointwise for every fixed real time $s$ by testing (1) with $e^{-isE}$.

**Threshold in fine energy units.** As $p\to0$, $E(p)=|p|+O(|p|^3)$ by (2). Away from any fixed neighborhood of the origin its minimum is positive. Write $\Delta>0$ for the threshold in (1). Since each positive energy level surface away from critical points has zero three-dimensional measure, or directly by strict increase in any one $x_j$ at fixed other components, the limiting energy distribution has no atoms. The original mass in $[0,\Delta]$ converges to the corresponding probability: for the zero endpoint the limit has no atom by (2). Rescaling the three momenta by $\Delta$, using the linear lower bound near zero and dominated convergence, gives
$$
 \lim_{\Delta\downarrow0}\Delta^{-9}\lim_{N\to\infty}
          \Pr_{(1)}(0\le E\le\Delta)
 =\left(\frac{4\pi}{(2\pi)^3}\right)^3
   \int_{\substack{r_1,r_2,r_3\ge0\\r_1+r_2+r_3\le1}}
               r_1^2 r_2^2 r_3^2\,dr_1\,dr_2\,dr_3
 =\frac{1}{9!\,\pi^6} .                                           \tag{4}
$$
Here the simplex integral is $(2!)^3/9!$. Likewise the large-$t$ asymptotic of (3) has $t^9$ times its value tending to $1/\pi^6$. At any sequence of integer time separations whose distance to both ends of the thermal period diverges, the unscaled two-point function tends to zero: detailed balance makes it decreasing on $[0,N/2]$, and comparison with (3) at any fixed time then gives the claim. Equation (4) concerns transitions of nonzero thermal spectral weight and the indicated order of limits. A bound uniform at thresholds of order $1/N$ would be needed to read off a gap in physical energy units.
