# The angular rate and the full electric norms permit opposite physical-time secants

Issue 149, Wilson–Majorana B08. Li Botao, human operator. Calculation by OpenAI Codex at `3c7e35a59e64faa73f15e3a25c6f32e8498aab3f`. At $t=N/3$ the angular cofactor bound controls the absolute Ward products. The following finite positive transfer comparison identifies electric information that it leaves undetermined throughout $|m|\le12/(25\beta)$, $\beta=4\log N/K$, $K>0$ fixed. For all sufficiently large $3\mid N$ there are three thermal spectra with the following identical data at each $m$:

* the even and odd top transfer eigenvalues and their full one-loop log-gap shift;
* at **every gap**, both full-spin norms $p_+,p_-$, both electric selfcorrelations $G_{+,EE},G_{-,EE}$, and the entire spin-summed electric–magnetic Gram $G_++G_-$;
* the positive full-current Wronskian and the scalar probability on pairs of signed energies in [the exact Ward secants (4)](physical_ward_secants.md).

They have the same massless Wilson–Maxwell limits of all fixed-gap plane Grams and both thermal images. They obey the [all-period angular upper rates](reweighted_angular_stars.md), including their Wronskian upper bound and its subexponential inverse at speed $N$. At $t=N/3$ the first comparison has $P<0$, $\widehat\delta>0$, the second $P>0$, $\widehat\delta<0$, and the third $P=\widehat\delta=0$. These are auxiliary transfer systems. The Wilson integral determines its own polarization data.

## Finite transfer spectra with the prescribed energy shift

Use the original massless infinite-volume Wilson–Maxwell forward spin measures of the [two-shell calculation](../reviews/subpole_projected_spectrum.md). Their positive $2\times2$ weights have finite mass and bounded energy support, by the lattice dispersions and the integrable gluino and photon poles. Bin their energies $E$ at $\lceil NE\rceil/N$, retaining all weights and both spin labels; each displaced energy differs by at most $1/N$. Put
$$
 \Delta=\log(1+m)+\frac{b_{\rm pole}}{\beta},
 \qquad S=\sinh\Delta,\qquad
 F=g^2 e^{-\sqrt N-t\Delta},\qquad q=e^{-(N-2t)\Delta}.
$$
Here $b_{\rm pole}>26057112/10^7$ is the actual [one-loop coefficient](one_loop_mass.md) in stiffness units. Uniformly on this bracket $c/\beta\le\Delta\le C/\beta$ eventually. Shift every binned free energy by $\Delta+\beta^{-2}$. Multiply its forward spin weights by $g^2$. A forward weight in spin $\sigma$ at energy $E'$ contributes $e^{-uE'}$ times itself to the same spin at separation $u$ and $e^{-(N-u)E'}$ times its conjugate to the opposite spin, exactly as in the [reflected spin representation](physical_ward_secants.md). Denote this part by the background.

Add a single energy $\Delta$ with multiplier $g^2 e^{-\sqrt N}$. Specify its two forward Grams in the coordinates (full current, electric part); the original magnetic part is the full current minus its electric part. Use
$$
  H_+=\begin{pmatrix}1&x_+\\x_+&4\end{pmatrix},\qquad
  H_-=\begin{pmatrix}2&x_-\\x_-&4\end{pmatrix}.                    \tag{1}
$$
Apply both thermal orientations to these matrices as above. Each such finite positive matrix spectrum has a finite transfer realization: for each positive energy take an even state of eigenvalue one and odd partners of eigenvalue $e^{-E'}$. Use enough partners for the two-by-two Gram factors. Give the marks their specified forward rows, and the reverse spin rows their coherent adjoints. The usual common square root of the thermal trace and spatial normalization in the matrix elements restores the stated normalized Gram; the separated outer transfer factors, if used, are absorbed by the two positive eigenvalues. Two disjoint partners suffice to realize any one of the real Grams (1), with full vector $(\sqrt{H_{\sigma,11}},0)$ independent of $x_\sigma$. The finite trace therefore has $\log(\Lambda_+/\Lambda_-)=\Delta$ exactly. The construction is only a test of inference from the stated transfer data, without a gauge-law realization.

## Exact cancellation and opposite signs at the prescribed gap

Write $D_\sigma(u)$ for the real electric–full entry, with the same orientation and periodic images. Then $\tau_1+\sigma\tau_2=2\partial D_\sigma$ by polarization, with $\partial$ the original centered difference. Define $d_\sigma=\partial D^{\rm background}_\sigma(t)/(FS)$. At $t,t\pm1$ the background row sizes are at most $C g^2 e^{-(t-1)(\Delta+\beta^{-2})}$. Thus $|d_\sigma|\le C\beta\exp[\sqrt N-(t-1)/\beta^2+\Delta]\to0$ uniformly. The atom contributes $FS(-x_\sigma+q x_{-\sigma})$ to $\partial D_\sigma(t)$. Set
$$
 x_\sigma^0=\frac{d_\sigma+q d_{-\sigma}}{1-q^2},\qquad
 x_+=x_+^0+\theta,\qquad x_-=x_-^0-\theta,\qquad -1\le\theta\le1 .
$$
Since $q\to0$, $|x_\sigma^0|\le1/4$ eventually and (1) is uniformly positive definite throughout the parameter interval. The full projected squares and both electric squares at every energy and in every spin are identical for all $\theta$. The sum $x_++x_-$ is also common, proving equality of the spin-summed Gram at every time after transformation back to the electric–magnetic coordinates. All complete-current transition weights can be held fixed in the above Gram realization. In particular the scalar Wronskian pair probability itself is identical.

The exact original electric readouts and two products at $t$ are
$$
 \begin{aligned}
 \tau_1&=0,&\tau_2&=-2 FS(1+q)\theta,\\
 P/Z_N^2&=2 FS(1+q)\theta\,\partial(p_++p_-),&
 \widehat\delta/Z_N^2&=-2 FS(1+q)\theta(p_+-p_-).
 \end{aligned}                                                       \tag{2}
$$
The derivative of the full spin sum is strictly negative at $t<N/2$ since every strictly positive energy with a nonzero square gives the strictly decreasing folded term $e^{-uE'}+e^{-(N-u)E'}$ there. At the physical cut $p_+/F\to1$ and $p_-/F\to2$ uniformly, since the base weights are negligible and $q\to0$. Also $\partial(p_++p_-)/(FS)\to-3$. Hence the two target products in their respective units $Z_N^2F^2 S^2$ and $Z_N^2F^2 S$ tend to $-6\theta$ and $2\theta$ at each fixed $\theta$. The choices $1,-1,0$ give the asserted finite signs and exact simultaneous zero. Choosing instead $\theta=25\beta m/12$ or its negative preserves all the same data at each mass and reverses the ordering of the two endpoint numerator signs along an analytic mass family at fixed cutoff.

## The stronger decay bounds at both running masses

At each fixed disjoint gap the bin error vanishes, $\Delta+\beta^{-2}\to0$, $e^{-\sqrt N}\to0$, and the reversed background and atom are suppressed by $e^{-(N-u)\Delta}$. Dominated convergence recovers all four original massless free entries in either projected Gram, uniformly on the mass bracket. It also gives the same free limits of every fixed number of neighboring centered differences. Diagonalization at finite sets of gaps therefore gives the [growing-gap positive Ward products and coefficient $21/2$](../reviews/subpole_microscopic_residue.md) in each family.

At the target the forward atom bounds every plane norm and its two neighbors by $C F$; the background is $o(FS)$ there. Thus the two-product upper exponent after multiplying by $(1+m)^{2t}$ is at most $-2b_{\rm pole}/3$ at speed $N/\beta$, already stronger than the angular coefficient. Each individual projected Gram at $t,t\pm1$ also satisfies the compatible-tiling projected bound at every fixed positive coefficient strictly below $b_{\rm pole}$ on the nonnegative half of the running bracket. Indeed both plane prefactors there are at least a fixed multiple of $g^2\beta/N$, while the factor $e^{-\sqrt N}$ and the strict difference between tilt coefficients absorb the polynomial $N$. For the Wronskian retain only the two opposite atom orientations in its [positive tensor kernel (3)](physical_ward_secants.md). Their contribution bounds its least eigenvalue below by $c F^2 S(1-q^2)$, by uniform positivity of the two matrices in (1). Its norm is bounded above by $C F^2$ since every neighboring plane Gram has size at most $CF$. This gives the angular Wronskian upper rate and $N^{-1}\log\lambda_{\min}\mathcal W(t)\to0$. The original positive spin gap and its strengthened rate thus coexist with the exact sign reversals (2).

[Exact finite replay of the equal marginals, reversed spins, Wronskian and three sign choices on six odd and even periods](check_angular_sign_obstruction.py)

At each fixed period the original range-one Wilson operator gives $m^t p_\sigma(t,m)\to0$ at large positive mass. The comparison has strictly positive limit there. Rationality excludes equality on any open interval under the same bare-mass variable. Its data compare separate thermal spectral constraints. [Independent Wilson mass test](../reviews/angular_secant_obstruction_scope.md)
