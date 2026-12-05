# Nonvanishing of the two unrestricted massless Ward readings

Issue #305. Human operator Li Botao. OpenAI Codex. Input main `6efdd39587b3e389dc55120e251261527efd5f2a`. We use the [original thermal supercurrent prescription](ward_mass_response.md), with $N\ge6$ divisible by six and separation $t=N/3$. The coupling specified by this prescription is the bare $g_N^2=K_0/\log N$. Line 141 of the cited version separately considers a fixed terminal coupling. The statement here concerns the former prescription. [Original conditions RC and RC′](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6efdd39587b3e389dc55120e251261527efd5f2a/n1/research/team_20261124/b08/README.md#L63-L141)

## The fixed-period interacting residue

For any fixed permitted $N$, $\beta=4/g^2$, the plaquette law is exactly $e^{6\beta N^4}e^{-S_W/g^2}\prod_p w(U_p)$. The extra scalar and the complete two-row Majorana cofactors enter the compact gauge integrals. For clarity remove only the common exponential in numerator and denominator. At each of the sixteen central flat orbits the adjoint links are gauge equivalent to identity with the original temporal spin seam. The central value of the collar is $w(1)^{6N^4}>0$, and the central thermal overlap Pfaffian is strictly positive. Open-index cofactors have the same color-diagonal value in the central frame. The normalized ordered covariance there is $-D^{-1}C^{-1}$.

For the two-clover residue write $V=N^4$. The rooted mean-zero transverse dimension is $d=9(V-1)$. In the central chart with constant radius $r$, transverse coordinates $Y$ and six perpendicular constant components $z$, the gauge bound is $S_W\ge c_N(r^2|z|^2+\|Y\|^2)$. The unmarked pure integral has positive leading order $g^{d+6}\log(1/g)$. The absolute product of any two specified clover rows is bounded by $C_NS_W$. Thus, after dividing a two-clover coefficient by $g^2$, the core $r\le\sqrt g$ and the part outside a fixed central neighborhood contribute at most $C_N g^{d+6}$, since $S_W e^{-S_W/g^2}\le Cg^2e^{-S_W/(2g^2)}$. In a shrinking central neighborhood, replacing the continuous collar times the open-index cofactor by its value at the center costs its modulus of continuity times a bounded normalized absolute clover integral. First let $g$ tend to zero at fixed neighborhood, then shrink it. The weighted coefficients extend by zero off their compact support inside the Wilson-kernel gap. Gauge covariance contracts the open indices in the rooted frame. This also applies to the finitely many translated rows in the centered difference.

The logarithmic central contribution is therefore the original pure-gauge curl covariance plus the constant commutator covariance, evaluated against the central **overlap** inverse. The common scalar $w(1)^{6V}$ and vacuum Pfaffian cancel only after this limiting argument. The color-traced constant term is $1/V$ on each diagonal oriented plane. In the mixed time/spatial Fourier convention its contribution is $1/N$ at zero spatial momentum. The remaining matrix $X$ is the temporal transform of three times the clover curl Gram matrix divided by $\sum_\mu 4\sin^2(p_\mu/2)$, omitting the four-dimensional zero mode. These are the exact gauge constants from the finite-period compact calculation. [Central chart bounds and logarithmic coefficient, §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/821398225e4c723f63680dd737ca4ac22a3abdbd/n1/research/wilson_thermal_mass_root/README.md) · [Two-clover residue, §1 and Eq. (4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/821398225e4c723f63680dd737ca4ac22a3abdbd/n1/research/wilson_compact_ward_root/README.md)

## A quantitative comparison at physical separation

For momentum $p$ use $b=\sum_{\mu\;\mathrm{axes}}(1-\cos p_\mu)$, $s_\mu=\sin p_\mu$, $G=b^2+|s|^2$, and $R=\sqrt{(b-1)^2+|s|^2}$, the free donor norm. With $\gamma\cdot s$ the usual Clifford contraction, the inverse symbols at an antiperiodic momentum are
$$
 D^{-1}=1-\frac{i\gamma\cdot s}{R+b-1},\qquad
 D_W^{-1}=\frac{b-i\gamma\cdot s}{G}.
$$
These are matrix inverses in the two source conventions. Any scalar component makes zero contribution to $c_2$ and $\tau_1$: the Clifford traces contain an odd number of vector factors. The factor of two in the following comparison is fixed by the literal half-normalized overlap. Since $G=2(R+b-1)+(R-1)^2$, the difference between the overlap vector component and twice the Wilson vector component equals
$$
 -i\gamma\cdot s\,\frac{(R-1)^2}{G(R+b-1)} .
$$
Near zero, $R^2-1=2\sum_{\mu<\nu\;\mathrm{axis\ pairs}}(1-\cos p_\mu)(1-\cos p_\nu)$ vanishes to order four. Both denominator factors are bounded below by $c|p|^2$ there. For $0\le j\le6$ the $j$th temporal derivative of this difference has norm at most $C_j |p|^{5-j}$: the numerator and its derivatives have orders $9-j$, and each differentiated inverse denominator has order $-2-j$. These inequalities follow by Taylor's formula for the analytic numerators and by differentiating their products with the reciprocals. All derivatives are bounded away from the origin; the zeros of the sine at doubler momenta have $b\ge2$. On the axis with zero spatial momentum the difference vanishes identically.

Every nonzero spatial grid momentum has norm at least $2\pi/N$ in its principal cube. The temporal integral of the sixth derivative is bounded by $C(1+\log N)$. Six periodic integrations by parts bound its Fourier coefficient at nonzero integer frequency $u$ by $C(1+\log N)|u|^{-6}$. Sampling on the antiperiodic time grid gives the sum at frequencies $t+lN$ with signs $(-1)^l$. At any of $t,t-1,t+1$ the absolute sum is bounded by $C'(1+\log N)N^{-6}$ for $N\ge12$. All entries of $X$ are uniformly bounded because each real-momentum clover curl row has norm at most the square root of the gauge denominator. Thus the normalized spatial sum and the finite spin traces preserve this bound for the error before and after the centered time difference. The positive overlap exponent reverses the common sign of the two contractions compared with Wilson Eq. (4).

In particular, if $c_2^{W},\tau_1^{W}$ denote the two original Wilson readings at its zero bare mass, then for all sufficiently large $N$,
$$
 \left|\lim_{g\downarrow0}(c_2+2c_2^{W})/g^2\right|
 +\left|\lim_{g\downarrow0}(\tau_1+2\tau_1^{W})/g^2\right|
 \le C(1+\log N)N^{-6}.
$$
The Wilson limits of $N^4 c_2^W/g^2$ and $N^5\tau_1^W/g^2$, first at weak coupling and then large period, are respectively strictly positive and strictly negative at $t/N=1/3$. In the source formulas the former is $18+48\sum_x w$ and the latter $24\sum_x w'$, where $x$ runs over nonzero continuum spatial momenta and each $w>0$, $w'<0$. The uniform error above vanishes after either rescaling. Hence the two **overlap** weak-coupling residues are nonzero for every sufficiently large fixed period. The proof has used no simultaneous weak-coupling error estimate. [Ordered Wilson limits, Eqs. (5)–(7) and the summable bounds immediately below them](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/821398225e4c723f63680dd737ca4ac22a3abdbd/n1/research/wilson_compact_ward_root/README.md)

## Finite periods and the common coupling

The [thermal spectral calculation](ward_mass_thermal_signs.md) gives the signs of both ordered coefficients at each $N\ge12$. For $N=6$ the centered $T_4$ row reaches separation one and its gauge contact contributes. The [interval replay](check_ward_mass_compact_residue.py) at 128-bit Arb precision gives
$$
 -101<\lim_{g\downarrow0}N^4 c_2/g^2<-100,\qquad
 -283<\lim_{g\downarrow0}N^5\tau_1/g^2<-282.
$$
It evaluates the periodic curl covariance and antiperiodic overlap symbol at the original grid, includes the constant commutator at zero momentum, performs the centered difference on the full product and encloses both spin traces. Grouping by signed spatial permutations is allowed by the cubic spatial symmetry of these full scalar projections. The sign reversal at the smallest period leaves the reading nonzero.

The positive normalization and the two nonzero limiting coefficients at each fixed period imply each undivided **interacting** massless reading is nonzero at some finite $\beta$. The [entire-transform criterion](ward_mass_equal_action.md) now applies separately to the two functions. For every positive $K_0$ outside a countable set, $\beta_N=4\log N/K_0$ gives $c_{2,N}(0)\tau_{1,N}(0)\ne0$ simultaneously for **all** permitted $N$. No prescribed numerical $K_0$ has been tested by this exceptional-set argument. The exact finite chiral identity then yields
$$
 m_N=0,\qquad
 \delta_N(0)=-c_{2,N}(0)\tau_{1,N}(0)\ne0,\qquad
 \mathfrak m_N(0)=0,\qquad N\mathfrak m_N(0)=0.
$$
For every fixed physical side $\ell>0$ the spacing is $\ell/N$, so the mass in physical units vanishes on this same family. In the original bare-coupling prescription no additive shift of the bare mass is needed. Identification with a coefficient of the full renormalized local action, conditioning of a preassigned terminal coupling, and physically rescaled all-source estimates remain separate questions. [Certified domains for one common coupling](ward_mass_calibrated_domains.md)
