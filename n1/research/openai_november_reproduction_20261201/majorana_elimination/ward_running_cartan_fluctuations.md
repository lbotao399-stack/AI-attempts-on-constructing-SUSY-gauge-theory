# Opposite Ward numerators at the running mass with independent Cartan link fluctuations

Wilson–Majorana B08.3.3, [issue 107][issue], input [28ed2663][input]. Keep the [two-history signed normalization, clover planes, cubic torus and original centered current](ward_signed_anisotropic_neighborhoods.md). At $\beta=4\log N$ put $d=12/(25\beta)$, $m=-d$, $N=3t$, $V=N^4$ and $b=\sqrt d$ in this note. The November [Schur formula with transported insertions][qcd] and [normalized marked integral][su5] fix the block inverse and the physical denominator. There are two gauge-, center- and translation-saturated events $\mathcal A$ with opposite restricted numerators at every sufficiently large cutoff. Each satisfies
$$
\begin{aligned}
 \log(Z_{\mathcal A}/Z_N)&=-3V\log N+\tfrac32V\log\log N+O(V),\\
 \log(|P_{\mathcal A,\mathcal A}|/Z_N^2)
 &=\log(|\widehat\delta_{\mathcal A,\mathcal A}|/Z_N^2)+O(N)
 =-6V\log N+3V\log\log N+O(V).
\end{aligned}                                                     \tag{1}
$$

## Periodic electric clovers and the charged gap

Choose the magnetic flux angle $\theta_N$ nearest to $5b$ in $(2\pi/N^2)\mathbb Z$ as in the [Cartan flux construction](ward_matched_flux_orbits.md), and the direction-one link angle $u z$ with $u=b/10$. In each of three identical time blocks of length $t$ use $q=\lfloor(t-1)/8\rfloor$ complete words, followed by zeros. Take these two possible link words and their corresponding electric clovers in units $\sin u$:
$$
\begin{array}{c|c|c}
 z & (z_{j+1}-z_{j-1})_{j=0}^7 &
 (t X(t),t X(t\pm1))/\sin^2u\\ \hline
 (0,1,1,0,0,-1,-1,0)&(1,1,-1,-1,-1,-1,1,1)&(8q,4q-1)\\
 (0,1,0,0,1,0,0,0)&(1,0,-1,1,0,-1,0,0)&(4q,-q)
\end{array}
$$
Here $X(j)$ is the origin-averaged electric autocorrelation at lag $j$. The magnetic clover $B=2\sin\theta_N$ is constant. Both words have four nonzero increments per repeat, each of absolute angle $u$, and the same Wilson action. Let $a=1-d$, $f=a^{t-1}/(1+a^N)$, and use $f_{\rm rev}=a^{2t-1}/(1+a^N)$ for the reverse arc (called $b$ in the [spin calculation](ward_signed_anisotropic_neighborhoods.md)). With $\kappa=(a-a^{-1})/2$ the original numerator and denominator in orbit vacuum units are respectively
$$
 8\kappa^2 X(t+1) B^2(f^2-f_{\rm rev}^2),\qquad
 8\kappa X(t+1) B^2(f^2-f_{\rm rev}^2).                          \tag{2}
$$
The numerator has signs $+,-$ and size bounded below by a constant times $d^2 b^4 f^2$. The denominator has opposite signs and size at least a constant times $d b^4 f^2$.

Fix a tree to its anchor links. On each off-tree link allow a Cartan perturbation of angle at most $\delta=c b$ and a transverse rotation of radius $\eta=c\sqrt{b/N}$, with $c>0$ fixed and sufficiently small. The mean plaquette angle in plane $(2,3)$ at the anchor is $\theta_N$. For every permitted Cartan perturbation the charged commutator error is at most $8\delta$. The [spatial Wilson form bound](ward_signed_anisotropic_neighborhoods.md) now reads
$$
 \frac{2\sin\theta_N-8\delta}{2+4\sin\theta_N}\ge4b .
$$
Indeed $\theta_N/b\to5$, $b\to0$ and $c<1/100$. After subtracting $d$ and tilting time by $5b/4$, the charged inverse has operator norm at most $C/b$. Transverse mixing is $O(\eta)=o(d)$, so the oriented Pfaffian is positive by the same interpolation to the Cartan reference. In particular the singular gap is at least $c_0 d$ uniformly on the event. The charged time kernel costs $(C/b)e^{-5br/4}$ at cyclic distance $r$.

## Centered response of the neutral propagator

For any time $j_0$ conjugate by $w_j=a^{-\mathrm{dist}(j,j_0)}$. In the neutral inverse write the correction as $-G_0 H G_0$, with $G_0$ the free neutral inverse. The Schur perturbation before inversion has weighted operator norm at most $C\eta^2/b$. Since $\|wG_0w^{-1}\|\le CN$, summing the Neumann series gives
$$
 \|wHw^{-1}\|\le C\eta^2/b\le Cc^2/N .
$$
The correction between any two time slices is bounded by $Cc^2a^r$ using the $C\sqrt N$ row and column estimates. For spatially constant vectors there is a further bound on each adjacent-time difference of this correction, in either endpoint, of
$$
 Cc^2(d+N^{-1/2})a^r.                                             \tag{3}
$$
At zero spatial momentum each temporal spin of $G_0$ is a single geometric branch in $a$, with the antiperiodic continuation. Changing the time by one costs at most $Cd\,a^{\mathrm{dist}}$ except at the contact, where the cost is bounded by $C$. Multiplying both terms by the same endpoint weight before subtracting gives the row norm $C(1+d\sqrt N)$, or the same column norm for a moved source. With the other free endpoint costing $C\sqrt N$ and the fixed middle operator costing $Cc^2/N$, this proves (3). Use $j_0$ at the source; a one-step shift changes the weight by at most $1/a$. Across the seam use the antiperiodic continuation at the moving endpoint. Simultaneously shifting both endpoints by $N$ leaves the product periodic.

For two anchor clovers denote the electric word value at origin $j$ by $e_j$, including the factor $\sin u$, so $e_{j+t}=e_j$. In a centered electric–electric row the two endpoint coefficients are $e_{j+1}e_j$ and $e_{j-1}e_j$. Change index from $j$ to $j+1$ in the second origin sum. The two coefficients are now identical and the two inverse blocks occur at $(j+t+1,j)$ and $(j+t,j+1)$. Their difference satisfies twice (3). With one magnetic endpoint, a shift by at most two times aligns the sole electric coefficient; with two magnetic endpoints the coefficients are constant. Fixed spin matrices preserve these operator bounds. Thus the neutral correction to each centered anchor row is $O(c^2 d b^2 f)$ since $N^{-1/2}=o(d)$. The correction to each undifferentiated anchor row is $O(c^2 b^2 f)$.

## Independent angular coordinates on the off-tree section

Use the normalized product Haar measure on the permitted charts to choose a subset of the section. In the coordinates given by a transverse rotation multiplying a Cartan link on the left, right Cartan translation preserves the local Haar density. Thus the angular variables are independent and uniform on $[-\delta,\delta]$, independent of the transverse coordinates. Tree-link perturbations are zero. At zero transverse rotation each sine leaf has expectation equal to its anchor sine times a product of at most four expectations of the cosines of the angle perturbations. Each link on a leaf is distinct for the periods in question. The mean clover differs from its anchor by at most $Cb\delta^2$, including leaves meeting the tree. Its centered randomness has magnitude at most $C\delta$ per site.

Use the original spatial normalization $N^{-3/2}$ on each endpoint vector. Two spatial components of a centered random endpoint have zero covariance when their finite sets of clover links are disjoint. Each overlaps at most a fixed number of others. Each covariance entry has absolute value at most $C\delta^2/N^3$, so the covariance operator has norm at most $C\delta^2/N^3$. At the three physical cuts the entire random source and sink arrays depend on disjoint time slices and are independent. Conditioning on one endpoint and using the free slice kernel bound yields variance at most $C a^{2r}\delta^2 b^2/N^3$ for their contraction under $G_0$. For example, subtract the conditional mean over the sink, apply its covariance bound to $G_0$ on the source vector of norm at most $Cb$, then bound the variance of the remaining deterministic-sink contraction in the same way. Its expectation differs from the anchor contraction by $C b^2\delta^2 a^r$. Averaging over origins cannot increase the variance beyond this bound by Cauchy–Schwarz. Chebyshev's inequality at threshold $c\,d b^2 a^r$ has exceptional fraction at most $C/(N^3 d^2)$.

For the Schur correction, the angular fluctuations can be correlated with $H$. Keep the deterministic middle bound above. For a centered random sink vector $\xi$ at time $j$, the mean square of its weighted free block row is at most
$$
 C\delta^2 N^{-3}
 \sum_{\substack{k\ \mathrm{in\ the\ spatial}\\\mathrm{Brillouin\ cube}}}
 \min\{N,(E_{\rm f}(k)-M)^{-1}\}\le C'\delta^2,\qquad M=-\log a.       \tag{4}
$$
Use $N$ for the zero momentum. Indeed Fourier diagonalization and the endpoint covariance bound estimate the expected square by the trace of the squared free row with weights $a^{-2\mathrm{dist}(j,l)}$ at time $l$. Both temporal pole residues are bounded uniformly and summing the geometric series gives the displayed minimum up to an absolute constant. The [pole equation](finite_thermal_negative_ward.md#pole-and-spatial-zero-mode) gives $E_{\rm f}(k)-M\ge c_1 |k|^2$ on the centered cube: its numerator is bounded below by a positive constant times the spatial Wilson sum, $A$ is bounded above, and $\sinh E_{\rm f}$ is bounded above. The three-dimensional sum of $|k|^{-2}$, divided by $N^3$, stays bounded by summing spherical shells. The weighted column obeys the same bound. This proof dominates all choices of the base point of the time weight by $a^{-\mathrm{dist}(j,l)}$.

Apply Markov's inequality to the origin averages of these squared endpoint norms. There are a fixed number of clover and spin components and shifted clocks. Choosing a sufficiently large fixed multiple of $C'\delta^2$ in (4) leaves at least half of the product section after also imposing the preceding Chebyshev bounds for large $N$. On that retained set use Cauchy–Schwarz over origins. A centered random endpoint and an anchor endpoint in $-G_0 H G_0$ cost at most $C c^2\delta b\,a^r/\sqrt N$; two centered random endpoints cost $C c^2\delta^2 a^r/N$. A mean-bias endpoint costs at most $C b\delta^2$ in spatial norm and the whole Schur block costs $C c^2a^r$. All these terms are bounded by $C c^2 d b^2 a^r$ for large $N$. Replacing the two actual clovers by their Cartan clovers costs $O(\eta b)a^r=o(d b^2 a^r)$ on the neutral block. Restoring the charged and mixed inverse blocks gives the [previous block bounds](ward_signed_anisotropic_neighborhoods.md) with $C/b^2$ for the charged weighted row sum. At the physical distances $\eta/b^2=o(d)$ and $b^{-1}e^{-5br/4}=o(d a^r)$. Every fundamental lift is included by the same Wilson-weighted center sum; the representative plaquette half-traces exceed $15/16$, and every lifted traceless clover costs $Cb$.

Consequently all origin-averaged undifferentiated and centered rows on the retained set differ from their respective anchor values by at most $Cc b^2 f$ and $Cc d b^2 f$. This statement holds after conditioning on the adjoint links and summing every center lift. Positivity of the restricted vacuum preserves the bounds after integration. Choosing $c$ small proves both strict signs in (2), now for the original independent restricted histories.

## Signed mass of the retained sections

Saturate each retained section under gauge transformations, center flips and translations. The off-tree chart Haar volume per link is bounded above and below by constants times $\delta\eta^2=c^3b^2/N$. Each representative has $E/V\le C b^2$ since all plaquette chords are $O(b)$, so $\beta E=O(V)$ on the running line. The admitted chart fraction is at least $1/2$; the rooted rotation net, all centers and translations increase the upper Haar bound by at most $e^{CV}$ as in the [tree-section proof](ward_signed_anisotropic_neighborhoods.md). Use the positive Pfaffian floor $e^{-CV}$ proved there by the singular count, its global upper bound $8^{6V}$, and $\log Z_N=-(9/2)V\log\beta+O(V)$. The logarithm of the original event probability is therefore
$$
 (3V+1)\log(b^2/N)+\tfrac92 V\log\beta+O(V).
$$
Since $b^2=d=12/(25\beta)$, this proves the first line of (1). Equation (2) and the row bounds give the two-history formulas in (1). The weights and signs of the other gauge histories in the physical Ward numerator remain open.

## The signed mixture and its exterior

Alternatively take $c=c_*/\log\log N$ with $c_*$ fixed and small. Each row error divided by its displayed scale then tends to zero. The Chebyshev bound above remains uniform in $c$ because the angular variance and the squared threshold both contain $c^2$. The additional terms in the logarithms in (1) are $-9V\log\log\log N+O(V)$ and $-18V\log\log\log N+O(V)$ respectively, from the three link coordinates and the two histories. Equation (2) gives **in either event separately**
$$
 \lim_{3\mid N,\,N\to\infty}\beta\,
 \frac{P_{\mathcal A,\mathcal A}}{\widehat\delta_{\mathcal A,\mathcal A}}
 =\lim_{N\to\infty}\beta\kappa=-\frac{12}{25}.
$$
Indeed $|P-\kappa\widehat\delta|$ in the event's vacuum units is $o(d^2 b^4 f^2)$ and its absolute denominator is bounded below by a fixed multiple of $d b^4 f^2$.

Let $\mathcal A$ now be the union of the two narrowed events. They are disjoint because the translated, center-averaged first mixing row is $2\kappa X(t+1)(f_{\rm rev}-f)+o(d b^2f)$ with opposite strict signs throughout the two events. Its unrestricted values elsewhere are immaterial for this separation. All anchor rows are affine in $X(t)$ and $X(t+1)$ with the same $B,f,f_{\rm rev}$. In the normalized union means these two autocorrelations are consequently replaced by their convex averages, up to the same row errors. Each word has $X(t)+X(t+1)\ge 3q\sin^2u/t$. The [original full-clover Wronskian](ward_signed_anisotropic_neighborhoods.md) in union vacuum units is
$$
 8\kappa B^2 [X(t)+X(t+1)](f^2-f_{\rm rev}^2)+o(d b^4 f^2)
$$
with the averaged autocorrelations. It is strictly negative with magnitude bounded above and below by positive multiples of $d b^4 f^2$ for every choice of the two event masses. The full physical Wronskian is nonnegative. For $W_{\rm ext}$ integrated on $(\mathcal A\times\mathcal A)^c$ and $W$ on all histories, both in original $Z_N^2$ units, subtraction gives
$$
 W_{\rm ext}-W>0,\qquad
 \log(W_{\rm ext}-W)
 =-6V\log N+3V\log\log N-18V\log\log\log N+O(V).
$$
Both mixed-history rectangles inside the union square enter this identity. The signed numerator of the full theory still requires the exterior marked integrals.

Li Botao, human operator. OpenAI Codex, calculation. Internal OpenAI Codex reviewer transfer_review independently checked the two periodic words, the charged and neutral weighted estimates, the spatial covariance calculation, the disjointness and the logarithmic coefficients. [Integer and symbolic checks](check_ward_anisotropic_neighborhoods.py)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/28ed2663
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L49-L78
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
