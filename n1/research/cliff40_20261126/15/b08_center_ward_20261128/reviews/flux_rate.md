# Independent check of the physical sign-part rate from localized fields

Human operator Li Botao. Distinct AI reviewer OpenAI Codex, scope_review. The localized construction and tree-gauge rate are due to the coordinating author. Scientific input `6e6b8a885167a7d4005d531344b4b8f713c34380`, Issue 149, original Wilson–Majorana B08.3. Date November 28, 2026, Los Angeles.

For either fixed physical endpoint $m=\pm1/2592$, let $E=|\log(1+m)|>0$, $N$ run through multiples of three, $t=N/3$, and $\beta=4\log N$. For either original real symmetrized two-history kernel $K$ of $P$ or $\widehat\delta$, define $K_+=\max(K,0)$ and $K_-=\max(-K,0)$ including the two original signed Berezin factors. Integrals below use the two independent original compact link measures and their full Wilson weights. I obtain, separately for every one of these endpoint and sign choices,
$$
 \liminf_{\substack{N\to\infty\\3\mid N}}
 \frac{\log\int K_\pm}{N^4\log N}\ge-18 .
$$
The same lower bound holds after original physical normalization by $Z_N^2$.

## Exact free rate and localized perturbations

On a temporal slice use the spatial, color and spin Hilbert norm. The free inverse between slices $s,u$ has operator norm at most $C_m e^{-E d_N(s,u)}$, where $d_N$ is the cyclic time distance and $C_m$ is independent of $N$. For verification, at spatial momentum $k$ write $a=1+m$, $x_i=1-\cos k_i$, and $b_k=a+\sum_i x_i$. Its squared denominator is $2b_k(\cosh\omega_k-\cos p_0)$ with
$$
 2b_k(\cosh\omega_k-1)
 =m^2+2a\sum_{i\ {\rm spatial\ axes}}x_i
   +2\sum_{i<j\ {\rm spatial\ axis\ pairs}}x_ix_j
 \ge m^2 b_k/a .
$$
Here $2a^2\ge m^2$. Thus $\omega_k\ge E$ and $b_k\ge a>0$. The Fourier series of $(\cosh\omega_k-\cos p_0)^{-1}$ on the time lattice has coefficients $e^{-\omega_k|u|}/\sinh\omega_k$ on the line. Its antiperiodic image sum gives the asserted bound on the circle. The bounded Dirac numerator shifts time by at most one. Spatial Fourier transformation is unitary.

Take the noncommuting spatially constant magnetic links $U_1=e^{-i\theta\sigma_1}$ and $U_2=e^{-i\theta\sigma_2}$ exactly on the eight slices $-1,0,1,t-2,t-1,t,t+1,t+2$. On every other slice take the identity; all temporal links equal one. At time zero and each of $t-1,t,t+1$ its two adjacent slices have the same links as the marked slice. Every electric clover there vanishes. The magnetic clover in plane 12 has the spatially constant third-color amplitude $b=\sin^2(2\theta)$ from the [literal four-leaf calculation](cartan_fields.md). In particular the zero magnetic-history mixing readout is exact. The two-pulse electric history uses the original diagonal link field with a fixed sufficiently small $\epsilon>0$ at slices $1,t-2$; its relative sign is freely chosen. Its clovers select color 3, where the propagator is exactly free. Both histories have spatially constant clovers.

The magnetic Dirac change from free is a spatial operator on at most eight time slices, of norm at most $8|\theta|$. In a product of two propagators with a single such insertion, the time sum costs at most eight. The triangle inequality for $d_N$ preserves the exponential factor. Iteration gives in block norm a difference at most
$$
 e^{-E d_N(s,u)}\frac{64 C_m^2|\theta|}{1-64 C_m|\theta|}.
$$
Choose $64 C_m|\theta|<1/2$. The Neumann identity holds by operator invertibility, or by direct convergence on the finite torus. The electric history obeys the same full-block rate using its two defect slices and the bound $4\epsilon$ on the Dirac change. Choose additionally $8|\theta|,4\epsilon < |m|/4$. The smallest free singular value is at least $|m|$ as follows directly from the free squared symbol. Both Pfaffian signs persist continuously from the original positive free orientation.

Evaluate the magnetic rows first using their actual clover $b$ and the free propagator. The [two-history calculation](../cartan_fields.md) then gives the symmetrized determinant proportional to $b^2\sin^2\epsilon$ times $G_+(t)G_+(t-1)+G_-(t)G_-(t-1)$ and the numerator equal to $(a-a^{-1})/2$ times that determinant. For $m>0$, $G_+(u)\ge e^{-Eu}/(2a)$. For $m<0$, $-G_-(u)\ge e^{-Eu}/(2a)$. Hence both margins exceed a fixed positive multiple, depending only on $m$, of $b^2\sin^2\epsilon\,e^{-2Et}$. Restoring the actual magnetic propagator changes each magnetic readout by at most $C'_m b^2|\theta|e^{-Et}$ by the localized bound. The electric factors are at most $C''_m\sin^2\epsilon\,e^{-Et}$, and the reversed products vanish. One can choose $\theta\ne0$ sufficiently small, with $m$ fixed, for the errors to be less than half both margins. This choice is independent of $N$. The sign choice of the electric pulse realizes both signs at every sufficiently large cutoff.

## Full perturbations, Haar volume and Wilson weight

Average a readout over the $N^3$ possible spatial locations of its time-zero probe, retaining the complete spatial sink sum. This gives the product of an aggregate sink map, the time-block inverse, and an aggregate probe map divided by $N^3$, under the four-spin trace. Each aggregate map has norm bounded by its maximal local row norm times $N^{3/2}$; the two powers cancel $N^{-3}$. For an independent spatial translation of each history, separately averaging the two-history product gives the product of the respective averaged rows, including symmetrization. Translation invariance and convexity of $x\mapsto\max(\pm x,0)$ give $\int K_\pm\ge\int(\overline K)_\pm$, where $\overline K$ is this independently averaged kernel. At the spatially homogeneous witnesses the averaged and point-probe rows agree.

Perturb every link by quaternion chord distance at most $r=1/(N\log N)$. The Dirac perturbation has norm at most $16r$ and temporal range one. In a product of two time-block propagators one such perturbation costs at most $48 N e^E r$ times their weighted block-sup norms, by summing the at most three neighboring slices for each time. The same Neumann argument now shows a block difference bounded by $C'''_m Nr\,e^{-E d_N(s,u)}$ for all sufficiently large $N$. Constants here may depend on the fixed $\theta,\epsilon$. Each clover plane changes by at most $8r$. The preceding source-map bounds therefore give errors at most a fixed multiple of $(Nr+r)e^{-Et}$ in the averaged rows reduced by their own Pfaffians. Their product errors are $o(e^{-2Et})$. The two fixed witness amplitudes $b,\sin\epsilon$ are strictly nonzero, so both signs persist on these balls. The smallest singular values stay at least $|m|/2$ eventually, and each oriented Pfaffian is at least $(|m|/2)^{6N^4}$ there. Points of the balls connect to the witnesses by link geodesics at the same distance bound.

For each history fix an arbitrary spanning tree. The gauge-fixed Haar integral of a gauge-invariant observable has one normalized Haar factor on each of the $4N^4-(N^4-1)=3N^4+1$ remaining links. This follows by eliminating the tree links successively with the vertex gauge transformations and Haar invariance. In this chart restrict the remaining links to balls about the gauge-fixed witness. Undoing the witness's fixed tree gauge transformation leaves quaternion distances invariant and puts all links within $r$ of the explicit witness. Hence the sign and norm estimates apply to every point of this chart region. Its two-history normalized Haar volume is at least $(r^3/16)^{6N^4+2}$ by the [single-link radial bound](endpoint_parts.md).

Only a bounded number of time layers in each witness contain nonidentity spatial links or their neighboring plaquettes. Their Wilson actions divided by four are bounded by $C N^3$. Adding both radius-$r$ perturbations increases the trace sum's absolute error by at most $48rN^4$. On the two-history region the original Wilson weight thus costs at most $\beta(C N^3+48rN^4)$ in negative logarithm. The Pfaffian lower bounds cost $O_m(N^4)$, and the reduced signed margin costs $2Et+O_m(1)$. The sole term of order $N^4\log N$ is the Haar volume:
$$
 \lim_{\substack{N\to\infty\\3\mid N}}
 \frac{(6N^4+2)(3\log r-\log16)}{N^4\log N}=-18.
$$
Finally $0<Z_N^2\le13^{12N^4}$, so the original physical normalization changes the lower logarithmic rate by zero.

This refinement uses the localized magnetic history; no gap for a charged particle in a spatially uniform magnetic flux is required. Both sign-part integrals are bounded from below. Their relative orientation and an admissible physical mass remain open, so no score increment follows.
