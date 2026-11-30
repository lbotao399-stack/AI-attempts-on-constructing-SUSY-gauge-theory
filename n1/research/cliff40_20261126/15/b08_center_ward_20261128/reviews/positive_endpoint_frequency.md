# The signed transfer frequency at the actual positive mass endpoint

Issue 149, B08.3, original Wilson–Majorana thermal law. Human operator Li Botao. Independent calculation by OpenAI Codex, input `804ab6ceaaaacd03b8ef34f9f285792db770425d`. Fix $m=1/2592$, $g^2=K/\log N$, $K>0$, and the original mass-spinor electric and magnetic rows $\chi^E,\chi^B$. Let $G_\sigma(t)$ be their reflected two-by-two Gram matrix in temporal spin projection $(I+\sigma\gamma_0)/2$, $\sigma=\pm1$, at spatial momentum zero. Both source clovers here carry their original bare normalization. For any fixed $0<\tau<1/2$ and lattice separations $t/N\to\tau$, with $v$ any unit complex two-component source coefficient vector,

$$
 \frac1N\log(v^*G_\sigma(t)v)\longrightarrow-\tau\log(2593/2592),
 \qquad
 \frac{v^*G_\sigma(t+j)v}{v^*G_\sigma(t)v}\longrightarrow(2593/2592)^{-j}                          \tag{1}
$$

uniformly in $v,\sigma$ for each fixed integer $j$. In particular, with the original centered time difference $\partial_0^c$ and $M=\log(1+m)$,

$$
 \left\|G_\sigma(t)^{-1/2}(\partial_0^c G_\sigma(t))G_\sigma(t)^{-1/2}
                +\sinh(M)I_2\right\|\longrightarrow0,
 \qquad \sinh M=\frac{5185}{2\cdot2592\cdot2593}.                    \tag{2}
$$

Both projected derivative matrices are strictly negative definite eventually, including on complex source combinations. The [exact spin calculation](check_projected_thresholds.py) checks the shell relation and the rational constant. The bare mass remains fixed while the thermodynamic limit and the decrease of the coupling are taken together. Every sufficiently large $3\mid N$ is covered at $t=N/3$.

## Temporal propagation at fixed fine gauge field

For a real function $f$ of fine time with nearest-neighbor differences of magnitude at most one, conjugate $D_m$ by $e^{k f}$ with $0<k<M$. Only its two temporal hops change. They have complementary orthogonal spin projectors commuting with the site multipliers, time shifts, seam and all real adjoint transports. Each of their two restrictions consequently has change of norm at most $e^k-1$. The norm of their orthogonal direct sum obeys the same bound. Since $\operatorname{Re}D_m\ge mI$ on every field,

$$
 \|e^{kf} D_m^{-1} e^{-kf}\|\le (m+1-e^k)^{-1} .                    \tag{3}
$$

Set $f$ to the periodic time distance from the source sheet. A clover's four gauge leaves retain the gluino on its original sheet. The source and sink row norms in the spatially averaged and summed representation have bounded product independently of the period. Thus on the complete positive Pfaffian measure the bare projected amplitudes at $t\le N/2$ are at most $C_{m,k} e^{-kt}$. Any center offset fixed by the transfer cuts only changes this constant. Equation (3) holds also along a single spatial axis, keeping all four original projectors and changing just that axis. [Source row bound and signed physical normalization](../physical_period/terminal_restoration.md#physical-integration-at-both-test-masses) · [Original projected thermal representation][spin].

## The matching lower rate

For this fixed positive $m$, the [massive pressure proof][pressure] already gives both the free limit of $N^{-4}\log(Z_m/Z_{\rm g})$ and $O_m(\beta^{-1})$ mean plaquette defect in the positive physical probability. Its relative entropy per fine site with respect to pure Wilson tends to zero. Indeed all eigenvalues of $D_m^\dagger D_m$ lie in $[m^2,(m+12)^2]$. Uniform polynomial approximation of its logarithm there and $\log\operatorname{Pf}(C D_m)=\tfrac14\operatorname{Tr}\log(D_m^\dagger D_m)$ reduce the mean log density to fixed-length closed hopping words. In each fixed rooted patch their expectations tend to their flat values by the plaquette bound, and there are only finitely many words at fixed degree. The same free pressure is therefore obtained from the mean log Pfaffian per site. Subtraction gives the entropy claim. Hence [the subextensive-entropy curvature theorem][entropy] and its [full-patch Wilson comparison][maxwell] give the rooted finite-dimensional Maxwell weak limit and uniform integrability of every squared divided-clover coefficient. In the rooted frame the massive inverse converges in probability locally to the free inverse by the finite-patch argument in the positive-mass pressure proof; the same argument with any fixed source site gives off-diagonal entries. The inverse has absolute norm at most $1/m$, and products of two divided clovers are uniformly integrable by the two square bounds. Thus every fixed-offset original spin contraction divided by $g^2$ tends to its Wilson–Maxwell value.

To recover the zero-momentum sum at each fixed disjoint time, (3) on the spatial axis of largest periodic separation bounds its single inverse block by $C_{m,k}e^{-k|x|_\infty}$. Multiplication by the divided clovers costs a bounded mean by Cauchy–Schwarz and the curvature theorem. The resulting spatial tail is summable uniformly on the tori. This proves full fixed-gap convergence of $G_\sigma/g^2$ including all mixed orderings. The short-gap matrices at $l$ and $N-l$ are bounded in the same units by the same spatial-tail proof. All these statements use the original unconditioned measure.

For the lower band take the same axial photon and opposite gluino momenta as in the [projected shell calculation](subpole_projected_spectrum.md#a-two-shell-calculation-in-each-projected-spin-space). Put $u=1-\cos s$, $r=\sin s$, $e=\sinh E_{\rm g}=\sqrt{2u+u^2}$, and $A=1+m+u$. The massive Wilson pole now has

$$
 \cosh E_{\rm f}=(1+A^2+r^2)/(2A),\qquad h=\sinh E_{\rm f},\qquad w=A-\cosh E_{\rm f},\qquad h^2-w^2=r^2 .
$$

For $s\downarrow0$, $E_{\rm f}\to M$ and $h,w\to\sinh M>0$. The same Clifford algebra gives the ratio of the two projected columns $(h+\sigma w)/e$ with nonzero spin weight $1-\sigma w/h$ for each $s>0$. For $\sigma=1$ this ratio tends to positive infinity. For $\sigma=-1$ it equals $r^2/[e(h+w)]$, strictly positive and tending to zero. The two ratio functions are real analytic for $0<s<\pi$ and both take distinct values on arbitrarily small pairs of shells. The same two shells work for both spin labels by excluding isolated level sets. The pair energy $E_{\rm f}+E_{\rm g}$ is greater than $M$ for sufficiently small $s>0$, since $E_{\rm f}-M=O_m(s^2)$ and $E_{\rm g}/s\to1$. For every $a>0$ the two resulting open momentum patches can therefore be put inside the band $(M,M+a)$. Their combined projected matrix is positive definite in each spin projection, including the projection whose spin weight tends to zero at the axis endpoint.

Apply the [compact moment argument](subpole_projected_spectrum.md#passing-the-band-to-the-physical-measure) at any fixed sufficiently large disjoint gap $l$ to this smaller compact spectral band. The signed transfer frequency $E$ gives multiplier $\exp[-(t-l)E]$ between gaps $l$ and $t$. Eventually $G_\sigma(t)\ge g^2 c_{m,a}\exp[-(t-l)(M+a)]I_2$ for $l\le t\le N/2$. Sending $a\downarrow0$ and $k\uparrow M$ in (3) gives (1)'s first assertion uniformly in both projected source directions. The same proof works for any fixed $m>0$ in the stated Wilson transfer domain.

## Spectral slopes and the original two-history products

For each direction and each spin projection the logarithm of its positive transfer sum is convex in the fine gap. The slopes of its secants from $t-\lfloor dN\rfloor$ to $t$, and from $t$ to $t+\lfloor dN\rfloor$, both tend to $-M$ for $0<d<\min(\tau,1/2-\tau)$ by the first assertion of (1). Convexity bounds each fixed-step slope by these macroscopic secants, using the same endpoints displaced by the fixed step if necessary. Taking exponentials proves the second assertion of (1) and (2).

At the original time $N/3$ keep only oriented transitions with $|E-M|\le a$ for each fixed $a>0$ in each original row. In the normalized positive transition measure for $v,\sigma$ at $t$, the exponential moments of $\pm\lfloor dN\rfloor(E-M)$ are $\exp[o(N)]$, by the first assertion of (1) at $t,t\pm\lfloor dN\rfloor$. Exponential Markov bounds therefore give tail at most $\exp[-daN+o(N)]$, uniformly over the unit directions and both spin projections. The identical argument at $t\pm1$ controls the centered derivative. Multiplication by the original norm and the Cauchy–Schwarz bound on the restricted mixed spectral measures give the same relative logarithmic rate for all row tails in units of $\lambda=\min_\sigma\lambda_{\min}(G_\sigma(t))$, since every unit direction has rate $-M/3$. Write $P,\widehat\delta$ for the undivided original products, so $P/Z_N^2=s_2\tau_1-s_1\tau_2$ and $\widehat\delta/Z_N^2=c_1\tau_2-c_2\tau_1$ for the vacuum-normalized rows. Telescoping once in each independently integrated history gives

$$
 \limsup_{N\to\infty}\frac1N\log
 \frac{|P-P_{|E-M|\le a}|+|\widehat\delta-\widehat\delta_{|E-M|\le a}|}{(Z_N\lambda)^2}
 \le -a/6 .                                                          \tag{4}
$$

Here $d\uparrow1/6$ is taken after the cutoff limit. Low energies, reversed orientations and high energies are tested by the same absolute deviation. Restricting each history uses its own transition pair, with every momentum multiplicity preserved.

For $p_\sigma=(c_2+\sigma c_1)/2$ the physical transversality in the original Ward equations at the positive endpoint also has a relative limit,

$$
 \frac{c_1\partial_0^c c_1-c_2\partial_0^c c_2}{c_2^2-c_1^2}
 =-\tfrac12\left(\frac{\partial_0^c p_+}{p_+}+\frac{\partial_0^c p_-}{p_-}\right)
 \longrightarrow\sinh M .                                            \tag{5}
$$

This ratio concerns the determinant of the mass column and the differentiated full mass-spinor column. In (4) the original signed electric–full matrix elements inside the shrinking frequency neighborhood still determine the signs of the physical Ward numerator and its own denominator.

[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_pfaffian_mass_pressure.md
[entropy]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_entropy_curvature_moments.md
[maxwell]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/full_absolute_curvature_law.md
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_projected_ward_slope_window.md
