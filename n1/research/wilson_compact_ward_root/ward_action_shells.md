# The Wilson–Majorana Ward mass on Wilson-action shells

Li Botao (human operator), OpenAI Codex. Wilson–Majorana B08-wilson, [Issue 15][issue], input [639aebf4][input]. The missing sign is the lower-endpoint numerator at $\beta=4\log N$ on the full gauge integral. We use the November massive-QCD definition of a transported marker, which starts with the original density times the complete physical insertion, and the chiral SU(5) marked reading with its common partition. The calculations below use the original signed Majorana cofactor, four clover leaves, antiperiodic time seam and both traces at $t=N/3$. [QCD, Calibration.Transported][nov] · [SU(5), paid][su5] · [Compact Ward coefficients][compact]

## Independent energy restrictions

For one history write $E$ for the sum of the fundamental Wilson deficits $1-q_p$, where $q_p$ is the half-trace of plaquette $p$. Keep the original weight $e^{-\beta E}$ and multiply it by the same nonnegative bounded measurable function of $E$ in each of the two independent histories. Fix the function independently of the bare mass $m$. Suppose it is supported in $0<E<h$ and positive on a set of positive Lebesgue measure there.

For each of the following four fixed periods and **every** sufficiently small $h>0$, the following conclusions hold uniformly over all such functions. The mass cap is $|m|\le1/2592$. The denominator of the Ward ratio is strictly positive on the cap for each period. At $N=36$ the Ward mass is greater than $119/10^6$ on the whole cap. At the three remaining periods the mass has exactly one simple zero on the cap. Its bare mass satisfies the strict bounds below.

| Period | Lower bound on $10^9m$ | Upper bound on $10^9m$ |
|---:|---:|---:|
| 39 | $-360841$ | $-360839$ |
| 42 | $-265250$ | $-265247$ |
| 45 | $-199450$ | $-199447$ |

The same statement applies to an arbitrarily thin interval of **total one-history action** inside $(0,h)$. The permitted outer radii have not been computed. Outside these intervals the original Majorana theory has its own signed source contributions.

**Proof.** Let $V=N^4$ and $p_O(U,m)$ be any of the undivided two-clover row polynomials. Use $r_{\rm n}=9V-3$ from the fixed-period Wilson vacuum calculation. For positive test stiffness $\lambda$ tending to infinity, its unmarked integral has leading term $A_N(m)\lambda^{-r_{\rm n}/2}\log\lambda$, with $A_N(m)>0$ throughout the cap. For the marked integral the source computation gives
$$
 \lim_{\lambda\to\infty}
 \frac{\lambda^{r_{\rm n}/2+1}}{\log\lambda}
 \int e^{-\lambda E}p_O(U,m)\,dU
 =4A_N(m)c_O^0(m).
$$
Here $dU$ is product probability Haar and $c_O^0$ is the source's coupling-divided compact row, including the constant curvature of flat holonomies. The factor four comes from $g^2=4/\lambda$. [Vacuum and row residue, eqs. (1), (5)][log]

Consider the signed one-dimensional measure obtained by putting each field at its energy $E$ with weight $p_O\,dU$. Its cumulative mass up to any energy is a constructible function of that energy (a finite sum of products of globally subanalytic functions and their logarithms). Indeed partition each unit quaternion sphere into patches on which a largest absolute coordinate is selected with a fixed sign. It has magnitude at least $1/2$. Haar volume there has a constant multiple of the reciprocal magnitude of that coordinate as density in the three others. The patch, integrand and energy sublevel condition are semialgebraic. Integrating the resulting compactly supported functions in the link coordinates gives the assertion by the theorem of Cluckers and Miller. The energy is nonconstant and real analytic on the connected product of spheres. Its critical locus has volume zero, since at least one analytic derivative is nonzero somewhere. On its regular locus the energy is a local coordinate. The signed measure therefore has a Lebesgue density. [Stability under integration][cm]

On a sufficiently short open interval at zero, each one-variable globally subanalytic factor has a convergent Laurent–Puiseux germ. A positive factor inside a logarithm is a power of $E$ times an analytic unit in a common fractional power. Differentiating the cumulative expression gives a density that is either identically zero there or has a leading term $cE^r(\log(1/E))^k$, with $c\ne0$, rational $r>-1$ and integer $k\ge0$. Integrability excludes $r\le-1$. Its Laplace integral divided by $\lambda^{-r-1}(\log\lambda)^k$ tends to $c\Gamma(r+1)$, where $\Gamma(r+1)=\int_0^\infty u^re^{-u}du$. Substitute $u=\lambda E$ in a fixed short interval and dominate using $u^re^{-u}(1+|\log u|^k)$. The integral at energies above that interval decays exponentially. Thus the density of the row, including when its compact coefficient is zero, satisfies
$$
 \lim_{E\downarrow0}
 \frac{d\!\int_{E(U)\le E}p_O(U,m)\,dU /dE}
      {E^{r_{\rm n}/2}\log(1/E)}
 =\frac{4A_N(m)c_O^0(m)}{\Gamma(r_{\rm n}/2+1)} .                  \tag{1}
$$
For zero compact coefficient a nonzero leading germ of the same or larger magnitude would contradict the zero transform limit. At fixed $N$ the cofactor is a polynomial of bounded degree in $m$. Interpolate the exact raw row at degree plus one distinct masses in the cap. This gives a common density representative polynomial in $m$ and promotes (1) to convergence uniform with its first mass derivative, since the interpolating basis has bounded derivatives on the cap. The same argument for the unmarked density gives leading coefficient $A_N(m)/\Gamma(r_{\rm n}/2)$ with energy power $r_{\rm n}/2-1$. In particular the restricted vacuum is positive.

Divide each restricted raw row by the same positive integral of $e^{-\beta E}E^{r_{\rm n}/2}\log(1/E)$ times the chosen profile. The error in (1), in value and derivative, is bounded by its supremum on $0<E<h$, independently of the profile. The limiting common row factor $4A_N(m)/\Gamma(r_{\rm n}/2+1)$ cancels from the ratio of the two determinants. The compact denominator has a strict uniform margin on the cap, and the compact Ward mass has derivative greater than $1/2$ there. Its endpoint and bracket signs are strict. Uniform convergence with one derivative transfers all these signs, strict monotonicity and the brackets. The determinant products here integrate each history separately. [Compact denominator, derivative and brackets][period]

For the hard cut $0<E<h$, let $Z_{m,h}$ and $Z_m$ be its integrated vacuum and the full integrated vacuum at the same physical stiffness. Integrating the unmarked density in (1)'s proof gives
$$
 \lim_{h\downarrow0}\frac{Z_{m,h}/Z_m}{h^{r_{\rm n}/2}\log(1/h)}
  =\frac{A_N(m)}{Z_m\,\Gamma(r_{\rm n}/2+1)} .
$$
The convergence is uniform on the cap at fixed period by the same polynomial interpolation and the positive minimum of $Z_m$. The fraction carried by these shells tends to zero.

## The two-history action distribution at the physical stiffness

Write $F(U,U')$ for the original real undivided numerator integrand with its two independent Haar variables, and $P_\beta$ for its integral with both Wilson weights. The same construction gives $\widehat\delta_\beta$ from the denominator integrand. Push both Haar marks forward under $E(U)+E(U')$ and write their densities as functions of this energy. This partitions the original product integral. A joint energy bin generally couples the histories within the bin.

Both densities divided by $E^{9V-2}(\log(1/E))^2$ have finite limits at zero. For the numerator the limit is $16A_N(m)^2P^{(0)}/\Gamma(9V-1)$, where $P^{(0)}$ is the determinant of the compact rows in the original bare-row units, and likewise for the denominator. Indeed the two-history Laplace transform is the corresponding determinant of the one-history transforms. Its power is $r_{\rm n}+2=9V-1$. The same one-variable proof used in (1) applies. The common Wilson weight at fixed physical $\beta$ multiplies each density by $e^{-\beta E}$.

At $m=-1/2592$ the denominator density is strictly positive for all sufficiently small positive energies at each of the four periods. The limiting ratio of numerator to denominator densities, multiplied by $10^{12}$, lies in these strict intervals.

| $N$ | Lower endpoint | Upper endpoint |
|---:|---:|---:|
| 36 | $119536912$ | $119536913$ |
| 39 | $-25175538$ | $-25175537$ |
| 42 | $-121447230$ | $-121447229$ |
| 45 | $-187564774$ | $-187564773$ |

At $N=36$ there is also an exact sign test at $\beta=4\log36$. In the two histories let $S$ be the sum of all $12V$ fundamental plaquette half-traces and let $\nu$ be the signed Haar numerator measure of $x=S^2$. At even period a periodic link-center change reverses every plaquette half-trace. Each two-leaf one-history mark is unchanged, so the Haar measure of $S$ is even. Also a Haar row with zero or one action face vanishes. Averaging the individual link-center signs kills it because the two separated clover leaves have disjoint boundaries and no one square cancels both. Expanding across the independent histories gives $\int d\nu=\int x\,d\nu=0$. The support is $0\le x\le(12V)^2$. The density near the upper end is strictly positive by the low-energy result and the even symmetry. [Center identities][strong]

For $H(y)=\int(x-y)_+\,d\nu(x)$, with $(x-y)_+=\max(x-y,0)$, the original sign is exactly the sign of
$$
 e^{12V\beta}P_\beta =
 \int_0^{(12V)^2} H(y)\frac{d^2}{dy^2}\cosh(\beta\sqrt y)\,dy .        \tag{2}
$$
Subtract the affine Taylor polynomial at zero and use the integrated second derivative. The kernel is strictly positive, including its limit $\beta^4/12$ at zero. Equation (2) preserves the signed orientations. A negative lower endpoint requires $H<0$ on an open interval; $H>0$ sufficiently close to the upper end. It also requires **at least three sign changes** in the folded signed density. Indeed the two zero moments force at least two changes by testing against linear polynomials. Exactly two would give the ordered signs $+,-,+$. On the first segment $H(y)=\int(y-x)_+\,d\nu(x)\ge0$ by the two zero moments. On the last segment its defining expression is nonnegative. Between them $H$ is concave, since its distributional second derivative is $\nu$. That would give $P_\beta>0$ for every $\beta>0$. Constructibility on the interior gives a finite sign partition. A strict negative contribution to a bin in $x$ alone does not settle (2).

[Odd periods and the first winding contribution](ward_action_parity.md) · [Finite replay](verify_ward_action_shells.py). The sign of (2) for the full measure has not been evaluated.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/639aebf46861d378c55eafcb994cd383737131de
[nov]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[compact]: README.md
[period]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/fixed_period_compact_ward_sign.md
[strong]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/strong_stiffness_ward_haar.md
[log]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b3b30aa366f6eab57bb95daf1226164fc4b7686f/n1/research/stage45_ordered_physical_ward_20261128/fixed_period_compact_ward_log.md
[cm]: https://doi.org/10.1215/00127094-2010-213
