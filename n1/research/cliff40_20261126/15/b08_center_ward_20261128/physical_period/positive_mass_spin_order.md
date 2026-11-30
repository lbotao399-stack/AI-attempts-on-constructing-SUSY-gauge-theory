# Electric and magnetic spin ordering in the positive-endpoint Ward test

Issue 149, Wilson–Majorana B08.3.4. Human operator Li Botao. Calculation by OpenAI Codex on input `804ab6c`. Use the original full clover spectator, the centered time difference and two independently integrated histories. At the fixed positive bare endpoint $m=1/2592$, set $M=\log(2593/2592)$ as in the [signed transfer-frequency calculation](../reviews/positive_endpoint_frequency.md). The squared mass-spinor norms in the temporal projections are $p_\sigma=(c_2+\sigma c_1)/2$, $\sigma=\pm1$. The six rows are vacuum-normalized. The raw numerator $P$ and determinant $\widehat\delta$ carry the square of the signed vacuum $Z_N$.

At the prescribed coupling $g^2=K/\log N$ for each fixed $K>0$ there are increasing integers $L_N\to\infty$ with $L_N/N\to0$ such that for every sequence $t\to\infty$, $t\le L_N$,
$$
 \frac{P(t)}{2 Z_N^2 p_+(t)p_-(t)}\longrightarrow \sinh^2 M,\qquad
 \frac{\widehat\delta(t)}{2 Z_N^2 p_+(t)p_-(t)}\longrightarrow \sinh M,\qquad
 \frac{P(t)}{\widehat\delta(t)}\longrightarrow\frac{5185}{13442112}.
$$
In particular, both physical products are strictly positive on that growing range. At the required $t=N/3$ there is a separate exact sign test below.

## Original two-spin algebra

Write $G_{\sigma,EE}$ and $G_{\sigma,BB}$ for the diagonal electric and magnetic entries of the original [projected Gram matrix](../reviews/subpole_projected_spectrum.md). The symbols $+$ and $-$ below select the temporal spin label. In each equation $\partial$ denotes the original centered time difference. The two projected real mixed electric readouts follow by inserting $(I+\sigma\gamma_0)/2$ in the [original spin dictionary, (23)–(24)](../../b08_running_mass_20261128/inputs/electric_magnetic_derivative_gram.md). Polarizing the squared norm of $\chi=\chi^E+\chi^B$ gives exactly
$$
 \tau_1+\sigma\tau_2
 =\partial(p_\sigma+G_{\sigma,EE}-G_{\sigma,BB}).
$$
Indeed half the right side is the centered difference of the real inner product of the projected electric row with the projected full row. The identities $s_1+2\tau_1=\partial c_2$ and $s_2+2\tau_2=\partial c_1$ then give
$$
 \begin{aligned}
 P/Z_N^2&=(\partial p_+)\partial(G_{-,EE}-G_{-,BB})
              -(\partial p_-)\partial(G_{+,EE}-G_{+,BB}),\\
 \widehat\delta/Z_N^2
 &=-p_+\partial(p_-+G_{-,EE}-G_{-,BB})
   -p_-\partial(p_++G_{+,EE}-G_{+,BB}).
 \end{aligned}
$$
At $t=N/3$ both $\partial p_\sigma$ are strictly negative for all sufficiently large periods by the [positive endpoint theorem, (2)](../reviews/positive_endpoint_frequency.md). Thus on the actual ensemble
$$
 P>0\quad\Longleftrightarrow\quad
 \frac{\partial(G_{-,EE}-G_{-,BB})}{\partial p_-}>
 \frac{\partial(G_{+,EE}-G_{+,BB})}{\partial p_+}.
$$
Each ratio involves only selfcorrelations. All quantities use the same full physical law. The sign equivalence requires no replacement of a centered difference by its limiting slope.

## Massive free comparison on increasing gaps

Use the infinite-lattice massive Wilson gluino and free Maxwell clover obtained at each fixed gap after division of the Gram entries by $g^2$. For spatial photon momentum $k$, the gluino has momentum $-k$. At $k=0$ its positive-time pole projector is $(I+\gamma_0)/2$. At small $k$ its difference from that projector in norm is bounded by $C_m|k|$, by the gapped pole numerator. The positive gluino energy differs from $M$ by at most $C_m|k|^2$. Indeed, with $A=1+m+\sum_{i\ {\rm spatial\ axes}}(1-\cos k_i)$, its hyperbolic cosine is $(A^2+1+\sum_{i\ {\rm spatial\ axes}}\sin^2 k_i)/(2A)$. This is at least $\cosh M$, since $A\ge1+m>1$. The photon has $2\sinh(E_{\rm g}/2)=(\sum_{i\ {\rm spatial\ axes}}4\sin^2(k_i/2))^{1/2}$; its energy vanishes only at $k=0$. The only minimum of the total energy on the Brillouin torus is therefore $M$.

For a real unit transverse polarization $\epsilon$, write $\gamma(\epsilon)$ for its spatial Clifford matrix and $\hat k=k/|k|$. One may choose the polarization transverse to the lattice momentum $2\sin(k_i/2)$ in each local polarization frame. At the pole the temporal electric curl multiplier is $-|k|\epsilon_i$ to error $O(|k|^2)$, and the spatial curl is $\mathrm i(k_i\epsilon_j-k_j\epsilon_i)$ to the same error. The four-leaf clover factors tend to one. After removing their common positive residue factors, the electric and magnetic spin amplitudes divided by $|k|$ thus differ by $O_m(|k|)$ from
$$
 -\gamma_0\gamma(\epsilon)(I+\gamma_0)/2,\qquad
 \mathrm i\gamma(\hat k)\gamma(\epsilon)(I+\gamma_0)/2 ,
$$
respectively. The electric blade reverses the temporal spin and the magnetic blade preserves it. Each limiting amplitude is an isometry on the two-dimensional rest projector, since Euclidean Clifford multiplication by a real unit vector is unitary. These estimates are uniform in direction and polarization. Consequently in the minus projection the electric–full mixed integrand divided by the full squared integrand tends to one, and in the plus projection it tends to zero. In both projections the full squared spin amplitude divided by $|k|^2$ tends to the same strictly positive trace after the common residues have been removed.

The free spatial integral at time $t$ multiplies each spectral weight by $\exp[-t(E_{\rm f}+E_{\rm g})]$. Its centered derivative contributes the factor $-\sinh(E_{\rm f}+E_{\rm g})$. For every ball about zero the energies on the complement have a strict gap above $M$ by compactness. A smaller open set inside the ball has positive full projected weight and strictly smaller energy than the complement. Comparison of their exponentials shows that the complement contributes a vanishing fraction to each full norm. The mixed numerator there is bounded by the two finite diagonal spectral masses and the same exponential. Sending the ball radius to zero gives, in the massive free calculation,
$$
 \frac{\partial p_\sigma}{p_\sigma}\to-\sinh M,\qquad
 \frac{\tau_1-\tau_2}{2p_-}\to-\sinh M,\qquad
 \frac{\tau_1+\tau_2}{2p_+}\to0 .
$$
The displayed limits for the Ward products now follow directly from the two-spin algebra. For each integer $j$, fixed-gap convergence of all spin-plane entries and their two neighbors transfers each of these ratios to the true signed ensemble at all disjoint gaps through $j$ within $1/j$ for sufficiently large $N$. Their finitely many positive free denominators allow this division. Choose successive increasing thresholds also satisfying $N\ge j^2$. Taking the last attained $j$ as $L_N$ proves the assertion. The missing comparison for $t=N/3$ is the strict ordering in the preceding section.

## Two spectral measures with the same gap data and opposite signs

Start with the infinite-volume massive free projected positive spectral measures. Reflect the positive-frequency measure at the far thermal end, exchanging the two spin projections. Thus a matrix weight $H_\sigma$ at positive energy $E$ contributes $e^{-tE}H_\sigma+e^{-(N-t)E}H_{-\sigma}$ at gap $t$. The free spectral measures are finite, are supported on $E\ge M$ and give the single point $M$ zero mass. For the following test use divided-clover units throughout.

Add one atom at $E=M$. Give it the diagonal matrices $\operatorname{diag}(1,3)$ in the plus projection and $\operatorname{diag}(3,1)$ in the minus projection in the order electric, magnetic. Form a second measure by swapping those matrices. Use the same positive coefficient tending to zero in both cases. For example take the square root of the integral of $e^{-(N/3-1)(E-M)}$ against the sum of traces of both free positive measures. This integral tends to zero by dominated convergence. Its logarithm divided by $N$ tends to zero by the positive weight in every band $(M,M+a)$, $a>0$. At $t=N/3,t\pm1$ the free part divided by the forward atom tends to zero (the lattice free energies have a finite upper bound). The reversed atom is smaller than the forward atom by the factor $e^{-(N-2t)M}$. At fixed disjoint gaps the additions tend to zero. Both sequences have the same fixed-gap limits, the same spin-summed plane matrix at every gap, the same two full spin norms at every gap, and the same projected decay and relative slope limits (1)–(2) of the positive endpoint theorem. The latter follow also by bounding positive quadratic forms between the two free rates and the positive atom before using log convexity.

In units of the forward atom, $p_+,p_-\to4$ in both sequences. For the first sequence $(\tau_1+\tau_2,\tau_1-\tau_2)\to-2\sinh M(1,3)$ in those units. For the second sequence exchange $1$ and $3$. In units of the forward atom squared the two normalized numerators therefore tend to $+16\sinh^2 M$ and $-16\sinh^2 M$; both determinants tend to $32\sinh M$. These are positive thermal spectral measures satisfying the specified tests. The gauge integral fixes its own matrix weights in the rest-frequency band. Determining their spin ordering at physical separation is still necessary.

[Exact projected-spin and thermal-image calculation](check_spin_order.py) · [Independent histories under the October kernel](../OctoberProjectedWard.lean)
