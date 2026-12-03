# A simple running Ward root and its Wilson cost on one adjoint field

Wilson–Majorana B08, [Issue 107][issue], input [9e86949f][input]. The November [QCD mass calibration][qcd] tests the signed response of a prescribed source at the mass of the same fermionic history. The [SU(5) marked normalization][su5] retains that history's vacuum weight. Here one fixed fundamental sign pattern, independent of the mass variable, produces a simple zero of the full translation-averaged original Ward numerator. On a smooth family of adjoint fields the original signed Gibbs law restricted to an open event has its simple root exactly at $-12/(25\beta)$, with a negative Ward determinant. The Wilson probability of sign reversal under the temporal layer sum has an exact exponential rate.

Use the [uniform Cartan field][flux] with unit electric $01$ and magnetic $12$ fluxes at period $N=3t$, $t\ge12$, with the direction-three toron of that construction. Each flux plaquette has angle $\theta=2\pi/N^2$. The gluino has its original antiperiodic temporal seam. Its Pfaffian is strictly positive throughout $m>-1$ on this adjoint field; every center lift has the same vacuum. Average each of two independent histories over all space and time translations, and exchange their order. Write $P_0$ for the undivided numerator when both histories have no defect. On $-1<m<0$ it is positive. All ratios below retain its vacuum factors.

## A finite sign test

In one history write $n_h\in\{0,1\}$ for the negative electric layer indicator, $k=\sum_{h\;\mathrm{time\ layers}}n_h$, which is even. The other two layer orientations have zero electric clover and integrate out. Relative to the all-positive pattern the Wilson weight is $e^{-2\beta\cos\theta\,k N^3}$ at $\beta=4\log N$. Put $w_h=n_h+n_{h-1}$. The electric clover after the flip is $B(1-w_h)$, where $B=2\sin\theta$ is also the magnetic clover. At the two neighboring lags its normalized correlations are
$$
 c_\pm=\frac{X_\pm}{B^2}=1-\frac{4k}{N}
          +\frac1N\sum_{h\;\mathrm{time\ layers}} w_h w_{h+t\pm1}.
$$
With $a=1+m$, the two neutral Wilson arcs are $f=a^{t-1}/(1+a^N)$ and $b=a^{N-t-1}/(1+a^N)$. In the numerator the electric supercurrent cancels the mixing current and the remaining supercurrent is magnetic. Taking the centered differences of the [original spin rows][center] gives, when both patterns are equal,
$$
 \frac{P}{P_0}=c_--H_N(c_+-c_-),\qquad
 H_N=\frac{b^2/a+af^2}{(1/a-a)(f^2-b^2)}
     =\frac{a^2+a^{2t}}{(1-a^2)(1-a^{2t})}.
$$
For different patterns take the arithmetic mean of the two right sides: exchange pairs each electric mixing row with the other history's unchanged magnetic current. The bound needed for the cost is
$$
 N(c_+-c_-)\le 2k.                                                        \tag{1}
$$

To verify it put $x_h=(n_h,n_{t+h},n_{2t+h})$, with components counted cyclically modulo three. Advancing $h$ by $t$ rotates the components. For triples of binary columns define $A(x,y)=\sum_{i\;\mathrm{cyclic\ bands}}(x_i y_{i+1}-y_i x_{i+1})$. Expanding $w_h w_{h+t\pm1}$ cancels the terms at displacement $t$. The left side of (1) is the sum, over $t$ successive columns, of $2A(y,z)+A(x,z)$ for three consecutive columns $x,y,z$. Give the pair $(x,y)$ value one on the simultaneous cyclic rotations of
$$
 (000,000),\quad(100,000),\quad(100,010),\quad(110,010)
$$
and zero elsewhere. Denote this value by $p(x,y)$. For all $8^3$ triples the [integer certificate][check] verifies
$$
 2A(y,z)+A(x,z)-2|z|\le p(y,z)-p(x,y),
$$
where $|z|$ is the number of ones. The right side telescopes exactly across the rotated boundary, proving (1). It follows that $P/P_0\ge1-(4+2H_N)k/N$ for equal patterns, and with $(k_1+k_2)/2$ in place of $k$ for two different patterns.

## A fundamental lift with a simple mass zero

Insert consecutive repetitions of the six columns $100,100,010,010,001,001$ between at least two zero columns at both ends. For $k$ ones the word has $k/6$ repetitions. In each full cyclic repeat the forward reward is $12$, and the backward overlap at $t-1$ vanishes. At the two ends the first two columns lose rewards $3,1$, respectively. Thus the actual word has $\sum_h w_h w_{h+t-1}=0$ and $N(c_+-c_-)=2k-4$. These claims also follow by the direct cyclic dot products in the replay. For two identical words,
$$
 \frac{P}{P_0}=1-\frac{4k+(2k-4)H_N}{N}.
$$
For $6\le k<N/4$, subject to the stated padding, this has exactly one root $-1<m<0$. Indeed $H_N$ strictly increases from zero to infinity as $a$ increases from zero to one, and its required value is $(N-4k)/(2k-4)$. At the root the slope of $P$ is strictly negative. For the signed denominator $\widehat\delta$ the original trace identity in vacuum-divided units is
$$
 \widehat\delta-P/\kappa=-4X_0(X_+-X_-)bf(a+a^{-1}),\qquad
 \kappa=(a-a^{-1})/2 .
$$
Here $X_0$ is the central electric autocorrelation, at least $B^2(1-4k/N)>0$. Multiplying the identity by the positive squared vacuum restores undivided units. Thus $\widehat\delta<0$ at the root and the derivative of the Ward quotient $P/\widehat\delta$ there is strictly positive.

Given a target $m=-d$ with $d\downarrow0$ and $Nd\to\infty$, evaluate $H_N$ there and choose $k$ to be a nearest multiple of six to $(N+4H_N)/(4+2H_N)$. Since $a^{2t}\to0$ and $dH_N\to1/2$, one has $k/(Nd)\to1$, so the padded construction fits. Rounding changes the required value of $H_N$ by at most $C/(Nd^2)$, by differentiating $(N-4k)/(2k-4)$ in $k$. The root lies between $-2d$ and $-d/2$ for large $N$, by the same limit at both bounding masses. On that interval $dH_N/dm\ge c/d^2$ by the derivative of $a^2/(1-a^2)$ and the nonnegative derivatives of the other factors. The mean value theorem gives an error at most $C/N$ in the root. In particular this applies to $d=12/(25\beta)$. During the mass scan both histories keep the chosen word, action, and temporal weights fixed. The root is on that fundamental lift of the adjoint field.

## Summing all center lifts on a smooth field

The root above can be realized after summing **every** fundamental lift with its original Wilson probability on a smooth adjoint field. Retain the same six-column word and replace the electric plaquette angles by $(1-2n_h)\alpha$ where
$$
 \alpha=\frac{2\pi}{N(N-2k)} .
$$
Choose direction-one Cartan link angles with temporal primitive of these increments. Its total change is $2\pi/N$. On the last temporal slice the temporal link angle $-(2\pi/N)x_1$, with $x_1$ the first spatial coordinate, supplies the compensating seam. Keep the commuting unit $12$ flux and the direction-three toron. The fundamental Wilson action of the representative is $N^4(1-\cos\alpha+1-\cos\theta)=O(1)$ because $k<N/4$. Every individual face has half-trace at least $1-C/N^4$. The charged Dirac block has the spectator-direction gap $\sin(\pi/(2N))$; the neutral thermal gluino stays free. Continuation from positive mass gives positive oriented vacuum.

The full-center law on this adjoint field has orientation-dependent but position-independent plaquette couplings. Its one-face means are constant within each plane, independent of mass and greater than $1/2$ for all large periods by the [empty-surface estimate][center]. For the moment replace the mean product of the two clover signs in a row by the product of their means. This multiplies the magnetic amplitude $2\sin\theta$ and electric amplitude $2\sin\alpha$ by their respective positive constants. Each determinant formula in the previous section still holds with those amplitudes: $P_0$ is rescaled by a positive factor, while the root equation, its strict slope, and the sign of the denominator at the root persist.

For the error take two independent full center lifts. Their disagreement is an exact binary two-cochain. Swapping their two face signs on an exact connected component of the disagreement preserves the pair weight and lifts back to link signs with equal multiplicity. The [two-copy identity][covariance] bounds the covariance of two leaf signs by twice the probability that their disagreement component connects them or is nonexact. A component connecting the original time-separated leaves has at least $t-3$ faces by their time coordinates and elementary-cube adjacency. A nonexact component has at least $N^2$ faces by its nonzero period on $N^2$ parallel two-tori. Either event produces a connected component of at least $t-3$ faces in the **union** of the two defect sets.

For each face of a connected union choose its membership in the first set, second set, or both. A union component of size $l$ has at most $12N^4(1200)^l$ marked-support choices, by the twenty-neighbor spanning-tree walk and the three memberships. Its relative weight is at most $N^{-8(1-C/N^4)l}$. All other union components have at least six faces because each contains a closed component in at least one lift. Summing arbitrary collections bounds their total factor by $\exp[O(N^4(1200N^{-8(1-C/N^4)})^6)]$. The empty pair has weight one. Hence the covariance error at any required leaf pair is bounded by $e^{-cN\log N}$. All clovers and their transports on these lifts stay in neutral Cartan color. The neutral full inverse has norm at most $C N$ on the cap by the free thermal chord estimate; its first two mass derivatives cost at most $C N^2,C N^3$. Summing the polynomially many spatial marks and dividing out the common vacuum therefore gives $C^1$ errors in the six rows, and in their determinants, below $e^{-c'N\log N}$. The normalization by the orbit vacuum is exact since it is constant on the center fiber.

At the factorized root, $|\partial_m P|$ and $|\widehat\delta|$, in vacuum units, both exceed $e^{-C'N}$ on the running line for large $N$. For the derivative use $P_0(2k-4)H_N'/N$ in magnitude, $|m|\ge c/N$, $f^2-b^2\ge c f^2$, and the electric and magnetic amplitudes bounded below by $c/N^2$. For the denominator use $X_0\ge cN^{-4}(1-4k/N)$, $X_+-X_-\ge c N^{-4}(2k-4)/N$ and $bf=a^{N-2}/(1+a^N)^2$. The same bounds hold at a fixed negative cap target. The second mass derivatives of the factorized rows and determinants grow at most polynomially by the same neutral resolvent bound. On an interval of radius $e^{-K N}$ around the factorized root with $K$ sufficiently large, its numerator derivative and its denominator retain their strict negative signs and at least half these margins. The superexponentially small errors are smaller than the numerator values at both ends of this interval. The fully center-averaged original numerator has a unique zero there, negative denominator, and positive Ward quotient derivative. Its distance from the prescribed running or fixed negative cap target is at most $C/N$.

At each sufficiently large fixed period, take a small positive-radius neighborhood of the resulting **adjoint** field, together with its gauge and translation orbits, and pull it back to fundamental links. Use the original signed Wilson–Majorana probability restricted to this event, with independent histories. On the central orbit the spatially and temporally averaged rows and vacuum have the same respective values on every translated or gauge-equivalent representative after center integration. The orbit is compact. Continuity of the undivided rows and partition with their first mass derivatives, and strict positivity of the orbit vacuum on the compact root bracket, give convergence of the restricted normalized rows and their derivatives as the neighborhood shrinks. Indeed after disintegration over adjoint links the center sums are finite and smooth; normalized Haar averages over the shrinking tube have errors bounded by the supremum of the deviations from the constant orbit values. Thus a positive radius at each period preserves the root bracket, negative denominator and positive quotient slope under the **full signed restricted measure**. The estimate gives no lower bound on the Gibbs mass of the tube or on the contribution of its complement.

### Exact tuning of the mass on an open adjoint event

One can remove the $C/N$ tuning error. Fix $m=-d$ in the negative cap, either fixed or with $d\downarrow0$, $Nd\to\infty$. Choose two padded words with $k$ respectively between six and twelve below and above $(N+4H_N)/(4+2H_N)$, allowing the endpoints of these intervals. Use the same word placement in both fields. Interpolate their signed electric **angles** linearly. Their total remains $2\pi/N$ and every angle is bounded by $C/N^2$, so the construction, orientation and full-center covariance estimate above apply throughout. The endpoint full-center numerators have opposite signs at the prescribed mass. In fact their factorized ratios have magnitude at least $6(4+2H_N)/N$.

After factoring separated center signs, each endpoint clover is spatially constant. Let $X_-,X_0,X_+$ be the three temporal autocorrelations of the electric clover and $Y_-,Y_0,Y_+$ those of the magnetic clover, including the one-face conditional means at the actual layers. These means differ from one by at most $C N^{-44}$, by the same connected-surface sum. They are independent of $m$ but may vary in time. Thus $Y_\ell=B^2(1+O(N^{-44}))$ for each lag. Throughout the interpolation $c B^2\le X_\ell\le C B^2$: the two words coincide off the largest word's negative layers and their neighbors, and the complement has positive electric angle of the same magnitude up to the endpoint normalizations. More explicitly, the two words are nested, since additional repeats are appended. At most twelve new negative layers occur per additional two repeats, and the two word lengths differ by at most 24 layers. Away from these differing layers and adjacent clover sites the interpolated electric amplitude is a common positive magnitude times its original smoothed sign. For either endpoint $X_\ell/B_E^2\ge1-4k/N$ with $B_E=2\sin\alpha$; the differing layers change a correlation by $O(B^2/N)$, and the one-face means add $O(B^2 N^{-44})$. On the negative cap $k/N$ stays below $1/100$ eventually.

For either family $Z=X,Y$ put $A_Z=a Z_+-Z_-/a$ and $B_Z=Z_+/a-a Z_-$. In the coordinates of the two spin readouts along $(1,1),(1,-1)$ the centered mixing row, the sum of supercurrent and mixing rows, and the mass row are respectively
$$
 (-fA_X,-bB_X),\qquad (bB_Y,fA_Y),\qquad
 2(bY_0-fX_0,\ bX_0-fY_0).
$$
The [spin replay][check] retains both temporal arcs. With $r=b/f=a^t$ and $R=B_Y/A_Y$, the numerator is $2 f^2 A_Y(A_X-r^2 B_X R)$. One has $-A_Y\ge c d B^2$, $R=-1+o(1)$, and $|\partial_m R|\le C/d$. At an exact factorized zero, $A_X=r^2 B_XR$. Using $B_X-A_X=(a^{-1}-a)(X_++X_-)$ gives $c d B^2\le B_X\le C d B^2$. The denominator there equals
$$
 4bfB_X\,[rY_0(1+R)-X_0(1+r^2 R)]\le-c bf d B^4 .
$$
The derivative of $A_X-r^2B_XR$ is $X_++X_-/a^2+o(B^2)>cB^2$. Indeed the three terms in $\partial_m(r^2B_XR)$ are bounded by $C(Nd+1)r^2 B^2$, and $Nd\,a^{2t}\to0$. The numerator derivative is consequently below $-c f^2 d B^4$ at the zero.

The same strict signs hold at every zero of the true center-averaged numerator along the interpolation. At such a zero the factorized residual $A_X-r^2B_XR$ is bounded by the covariance error divided by $2f^2|A_Y|$; the exact determinant and derivative identities above acquire only errors below $e^{-c''N\log N}$. All inverse margins used here grow at most exponentially in $N$, including $1/(bf)$, on this mass cap. The full-center numerator is continuous in the interpolation parameter. Its opposite endpoint signs give a field where the **prescribed** mass is a simple root with negative denominator and positive quotient derivative.

The interpolation can be carried out directly for the original Gibbs law restricted to open tubes. Use a product bi-invariant Riemannian metric on the adjoint links and saturate the radius-$e^{-N}$ neighborhood of each center under local gauge transformations and translations before pulling back to fundamental links. The whole family has gap at least $c/N$ by the neutral and charged estimates. Moving each link by at most $C e^{-N}$ changes the divided cofactor rows and their first two resolvent factors by at most a polynomial in $N$ times $e^{-N}$ (use $\partial_m D_m^{-1}=-D_m^{-2}$). Each center Wilson action changes by at most $C N^4 e^{-N}$, so the conditional probabilities change in total variation by at most $C\beta N^4 e^{-N}$. The log-Pfaffian mass derivative varies by at most $C N^6 e^{-N}$ by the resolvent identity and the trace dimension. Its contribution to the derivative of the normalized tube average is a covariance, bounded by its oscillation times a polynomial row norm. The normalized tube rows and their derivatives therefore differ from the corresponding orbit readings by at most a polynomial times $e^{-N}$, uniformly along the interpolation. On the cap $bf\ge c(2591/2592)^N$, $f\ge c(2591/2592)^t$ and $d\ge1/N$ eventually. Even after dividing the errors by $f^2|A_Y|$ and multiplying by the row or derivative bounds, they are smaller than the displayed derivative and denominator margins.

The distance to a compact orbit varies continuously as the orbit center moves. Its positive radius level set has zero Haar volume: off the orbit the distance has unit gradient almost everywhere for the Riemannian product metric. The integrals over these tubes are therefore continuous in the interpolation parameter by dominated convergence. The endpoint signs and the simple-root estimates just proved persist. At every sufficiently large period an **unweighted, positive-volume adjoint event** saturated under all gauge transformations, translations and fundamental center lifts gives exactly the prescribed root, in particular $m=-12/(25\beta)$ on the original running stiffness. The event is fixed during the mass derivative. Its center and hence the choice of event depend on the target mass and period.

Along $d\downarrow0$, $Nd\to\infty$, each $X_\ell/B^2$ and $Y_\ell/B^2$ tends to one on this construction. At the exact root, $A_Y/(dB^2)\to-2$, $\partial_m A_X/B^2\to2$ and $B_X/(dB^2)\to4$. The error bounds for the original restricted law give, in its signed vacuum units,
$$
 \frac{\partial_m P}{d f^2 B^4}\longrightarrow -8,\qquad
 \frac{\widehat\delta}{d bf B^4}\longrightarrow -16,\qquad
 a^{N/3}\partial_m(P/\widehat\delta)\longrightarrow\tfrac12 .
$$
In particular on $m=-12/(25\beta)$ the limits of $(\beta/N)\log|\widehat\delta|$, $(\beta/N)\log|\partial_m P|$, and $(\beta/N)\log\partial_m(P/\widehat\delta)$ are $-12/25,-8/25,4/25$, respectively. The tuned quotient has a growing slope even though the undivided signed numerator derivative and determinant in vacuum units both tend to zero. The sign and conditioning in the unrestricted Gibbs law still require an estimate over the complementary adjoint fields.

## Probability on the uniform reference orbit

Condition on the complete temporal-layer orbit of the original uniform representatives in the two histories. Let $p_-$ be its Wilson probability that $P<0$, and let $L=1-|\mathbb E P|/\mathbb E|P|$ be the relative absolute weight removed there. At fixed $-1<m<0$, set $H=a^2/(1-a^2)$. Then
$$
 \lim_{N\to\infty}\frac{\log p_-}{\beta N^4}
 =\lim_{N\to\infty}\frac{\log L}{\beta N^4}
 =-\frac4{4+2H}.
$$
At $m=-1/2592$ the constant is $-10366/6723647$. For $m=-d$, $d\downarrow0$, $Nd\to\infty$, the corresponding limits with denominator $\beta d N^4$ both equal $-4$. On the physical running line this reads
$$
 \lim_{N\to\infty}N^{-4}\log p_-=
 \lim_{N\to\infty}N^{-4}\log L=-48/25,\qquad m=-12/(25\beta).           \tag{2}
$$

For the upper bound, (1) requires $k_1+k_2>2N/(4+2H_N)$ to reverse the sign. Sum the Wilson odds over at most $2^{2N}$ electric patterns. Their partition is at least one and at most $(1+e^{-2\beta\cos\theta\,N^3})^{2N}$, so the empty pair has probability tending to one. For the lower bound put the saturated word in both histories, with $k$ within six of $(1+\varepsilon)N/(4+2H_N)$ for fixed sufficiently small $\varepsilon>0$. The word fits within the three bands at either mass scale. Its numerator divided by $P_0$ tends to $-\varepsilon$ because $H_N/N\to0$. Its log odds are $-4\beta\cos\theta\,kN^3$. Taking the limit and then $\varepsilon\downarrow0$ matches the upper bound. All patterns satisfy $|P/P_0|\le1+2H_N$ since each normalized correlation is in $[-1,1]$. Thus the positive mean tends to $P_0$ in relative units: the probability of any nonempty electric pattern is at most $(1+e^{-2\beta\cos\theta N^3})^{2N}-1$. The one negative word supplies the same logarithmic lower bound for $L$, and the probability bound times $2(1+2H_N)$ supplies the upper one.

The same prepared negative word occurs among **all** fundamental lifts with the stated individual odds. The full-center empty probability also tends to one by the closed-surface count. On the running line the full-center probability of $P<0$ therefore has lower logarithmic rate per volume at least $-48/25$. Other fundamental defects can change its rate. Neither the full-center law here nor the temporal law in (2) integrates over the adjoint field in the physical Gibbs numerator.

Li Botao, human operator. OpenAI Codex calculation. Internal OpenAI Codex reviewer scope_review independently checked the twisted column sum, integer potential, cost, mass signs and the smooth complete-center extension, and derived the variable-profile spin test, exact tube tuning and slope rates. Run the [exact replay][check] with Python isolated mode and bytecode disabled.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9e86949f4e670a23890164ec033cd0cfb94deed9
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[flux]: ward_matched_flux_orbits.md
[center]: ward_temporal_center.md
[covariance]: separated_center_ward_covariance.md#the-two-center-copies
[check]: check_ward_center_mass_cost.py
