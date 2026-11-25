# Vacuum fluctuations of the spatially integrated Wilson supercurrent in its scaling limit

Use the [original two-current tensor](uv_supercurrent_pair.md) at the simultaneous shrinking-length limit specified there. In its free Maxwell–Majorana hierarchy use the time component $S_0$ of the same normalized current. For Euclidean time separation $t>0$ and spatial displacement $\mathbf x$ let $G(t,\mathbf x)$ be the reflected two-point function averaged over its four spin components. The temporal vector index changes sign under time reflection, and the spin reflection inserts $\gamma_0$ in the ordered spin trace. With $r^2=t^2+|\mathbf x|^2$ the original tensor gives
$$
 G(t,\mathbf x)
 =-\tfrac14\operatorname{tr}\big(\gamma_0\langle S_0(t,\mathbf x)\bar S_0(0)\rangle\big)
 =\frac{24t^3/r^{10}-15t/r^8}{\pi^4}
 =-\frac{1}{2\pi^4}\Delta_{\mathbf x}\frac{t}{(t^2+|\mathbf x|^2)^3}.       \tag{1}
$$
Indeed the orthogonal reflection in the tensor sends its radial unit vector to its negative. In the normalized spin trace the two terms from the gamma-trace projection consequently give $n_0(1-2n_0^2)$ and $n_0/4$, where $n_0=t/r$. This fixes the sign and coefficient in (1) using the original three-color sum.

Write $k=|\mathbf k|$ for spatial momentum. With Fourier transform $\int e^{-i\mathbf k\cdot\mathbf x}G(t,\mathbf x)\,d^3\mathbf x$, radial integration gives $\pi^2 e^{-kt}/t$ for $(t^2+|\mathbf x|^2)^{-2}$. For example the angular integral reduces it to $4\pi k^{-1}\int_0^\infty u\sin(ku)(t^2+u^2)^{-2}\,du$; integrate by parts and use $\int_0^\infty \cos(ku)/(t^2+u^2)\,du=\pi e^{-kt}/(2t)$. Differentiating the transform in $t$ and multiplying by $-1/4$ gives the transform of $t/(t^2+|\mathbf x|^2)^3$. Thus (1) gives
$$
 \widehat G(t,\mathbf k)
 =\frac{k^2}{8\pi^2}\frac{e^{-kt}(1+kt)}{t^2}
 =\frac{k^2}{8\pi^2}\int_k^\infty E e^{-tE}\,dE .                        \tag{2}
$$
It vanishes at exactly zero spatial momentum. Laplace uniqueness at each momentum, or the displayed positive Laplace–Fourier representation tested with Schwartz functions, identifies the averaged positive spectral measure as $k^2 E\,1_{E\ge k}\,dE\,d^3\mathbf k/[8\pi^2(2\pi)^3]$. All quantities in (1)–(2) use strictly separated Euclidean times, so no coincident contact can affect this measure.

The full reflected spin matrix, with the reflection factor on the right of the ordered two-point function, has the positive matrix-valued density
$$
       \frac{k^2}{8\pi^2}\big(EI-i k_j\gamma^j\gamma_0\big)
             1_{E\ge k}\,dE\,\frac{d^3\mathbf k}{(2\pi)^3}.             \tag{2a}
$$
Here $j$ is a spatial component in the same orthonormal frame, with the Euclidean metric identifying $k_j$ from $\mathbf k$. In $-\langle S_0\bar S_0\rangle\gamma_0$, the coefficient of $\gamma^j\gamma_0$ in position space is $\pi^{-4}\partial_j[(3/2)r^{-6}-3t^2r^{-8}]$. The two radial transforms follow by differentiation of $\pi^2 e^{-kt}/t$. Their indicated combination gives $-\pi^2 k^2 e^{-kt}/(8t)$. Multiplying by $i k_j/\pi^4$ gives the Laplace transform of the second term in (2a). For $k>0$ the Hermitian Clifford matrix $-i k_j\gamma^j\gamma_0$ squares to $k^2I$ and has trace zero. The two spectral eigenvalues after removal of the common scalar factor are $E+k$ and $E-k$, each twice. This fixes the spin-resolved reconstruction in the specified ordering.

**Spatial and temporal smearing.** Let $\chi$ be smooth, compactly supported, real and one near zero in three-dimensional space. Let $f$ be smooth, compactly supported and real, with time integral one. Smear the same temporal current with $\chi(\mathbf x/R)T^{-1} f(t/T)$ at spatial radius $R$ and time scale $T$. In the reconstructed free hierarchy, let $Q_{R,T,\alpha}$ denote this partial charge of spin component $\alpha$, and $\Omega$ its vacuum. For Minkowski time put $\widehat f(v)=\int e^{-ivt}f(t)\,dt$. By (2), its vacuum norm averaged over spin is exactly
$$
 \frac14\sum_{\substack{\alpha=1,\ldots,4\\\mathrm{spin\ components}}}
       \|Q_{R,T,\alpha}\Omega\|^2
 =\frac{R}{8\pi^2 T^2}
   \int\frac{d^3\mathbf u}{(2\pi)^3}\,
      |\mathbf u|^2 |\widehat\chi(\mathbf u)|^2
      \int_{T|\mathbf u|/R}^{\infty}v|\widehat f(v)|^2\,dv.                \tag{3}
$$
For positive-time Euclidean source states take $f$ supported in $(0,\infty)$ and replace $\widehat f(v)$ in (3) by $\int e^{-vt}f(t)\,dt$. This follows directly by integrating (2) at the sum of two reflected times. For every fixed $R,T$, the Euclidean supports have a positive gap. The original split Wilson two-current limit, including its endpoint point splitting, therefore has exactly this reflected norm after the stated rescaling. The lattice limit here is taken first. A simultaneous choice with $R,T$ growing sufficiently slowly along a further diagonal follows by convergence at each fixed pair and by keeping both radii shrinking in the original physical units.

For $T/R\to0$, dominated convergence and Plancherel give
$$
 \lim \frac{T^2}{4R}
       \sum_{\substack{\alpha=1,\ldots,4\\\mathrm{spin\ components}}}
       \|Q_{R,T,\alpha}\Omega\|^2
 =\frac{1}{8\pi^2}\int|\nabla\chi|^2\,d^3\mathbf x
                    \int_0^\infty v|\widehat f(v)|^2\,dv>0 .             \tag{4}
$$
The spatial integral is positive by the cutoff plateau, and $\widehat f(0)=1$. The same statement holds with the positive-time Laplace transform. With fixed time smearing the spin-averaged squared norm grows linearly in $R$. With $T=\sqrt R$ it tends to the positive constant in (4). For $\sqrt R\ll T\ll R$ each of the four vacuum norms tends to zero. Equation (4) computes the vacuum contribution to the strong partial-charge limit in the given supercurrent normalization. Time smearing and domain dependence for local charge integrals are also treated for the electric current by [Morchio and Strocchi](https://arxiv.org/abs/hep-th/0301111).

**Strong limit on the free polynomial domain.** In the reconstructed free limit take products $A$ of finitely many individually smooth compactly spacetime-smeared linear Maxwell curvatures and Majorana fields, with homogeneous parity $|A|$. Take their finite linear span on $\Omega$. The one-particle mass-shell wave functions of these tests are square integrable. Such polynomial states span a dense subspace of the free field Hilbert space: the one-particle test waves span its defining one-particle completion, and their finite symmetric and exterior products span the Fock space. Projecting by normalized global color Haar averaging gives a dense domain in its singlet subspace as well.

The Wick-ordered free supercurrent is local and conserved. For any one such $A$ its support is contained in a fixed bounded spacetime region. For all $R$ sufficiently large and $|t|$ in the support of $T^{-1} f(t/T)$, the spatial support of $\nabla\chi(\cdot/R)$ is spacelike to this region when $T=o(R)$. The time derivative of the graded commutator of the spatial partial charge with $A$ is the gradient-shell commutator by conservation, hence vanishes there as a distribution in time. Use a connected interval containing that support and one fixed unit-integral time test near zero. At this fixed test, changing the spatial cutoff outside a sufficiently large fixed ball changes the commutator by zero, again by local graded commutativity. Thus the smeared commutator on the vacuum is a fixed vector independent of $R$, the time test, and the cutoff profile for all sufficiently large $R$. Wick polynomials with smooth compact spacetime tests and finite products of linear fields have these vacuum matrix elements on the ordinary finite-particle test domain.

Each $Q_{R,T,\alpha}\Omega$ belongs to the two-particle subspace since the current is a Wick product of one curvature and one gluino. A fixed product of $l$ individually smeared linear fields is bounded from the sectors of particle number at most two into those of number at most $2+l$: successively use the creation and annihilation bounds $\sqrt{j+1}\,\|u\|$ and $\sqrt j\,\|u\|$ on the $j$-particle sector for a one-particle test wave $u$. Therefore
$$
 Q_{R,T,\alpha}A\Omega=
 [Q_{R,T,\alpha},A]_{\mathrm{graded}}\Omega
       +(-1)^{|A|} A Q_{R,T,\alpha}\Omega
$$
converges in norm for $\sqrt R\ll T\ll R$. The first vector is the free supersymmetry action on these local fields computed by the [normalized shell identities](nested_supercurrent_translation.md), with the usual continuation between Euclidean and Minkowski indices. The second tends to zero by (3) and the fixed-particle bound. In particular the partial charges converge on this dense domain, annihilate the free vacuum in the limit and have the same action for every admissible profile. Here the constructed Hilbert space is the Wilson short-distance free limit. The interacting charges at fixed physical normalization in milestones F01–F10 require the infrared current spectrum and the Ward identities of that same interacting limit.
