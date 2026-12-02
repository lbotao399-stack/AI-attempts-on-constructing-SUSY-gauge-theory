# Onsite charge and transfer-log mixing in the original Gauss trace

Li Botao, human operator. OpenAI Codex, calculation on [b1334f26][input], Wilson–Majorana B08/C14, [Issue 107][issue]. Take $3\mid N$, $N\ge36$, $\beta=4\log N$, periodic space, antiperiodic time and $|m|\le1/2592$. The [November QCD normalized insertion][qcd] divides by the partition of the same functional. The [chiral SU(5) reflected estimate][chiral] follows by applying its positive form to a mark plus a scalar. Here the positive form is the original Gauss transfer trace. Its two time arcs retain both fermion parities and the signed Majorana normalization.

## Moving an onsite mark between the two cuts

Write $K$ for the link convolution, $A=vF$ for the spatial gauge weight times the full positive Majorana Fock multiplier, and $Y=A^{1/2}K^{1/2}$. The kinetic and spatial cuts are respectively $X=Y^\dagger Y$ and $T=YY^\dagger$. Their common partition is $Z=\operatorname{Tr}X^N$ on the Gauss space. Write $\omega_X,\omega_T$ for the normalized $N$-step traces. The onsite projection $Q$ onto nonzero matter color charge commutes with $K$ and $v$. With $\rho_x^2$ the color Casimir of the six onsite canonical modes, its eigenvalues are $0,2,6$ and $Q=2\rho_x^2/3-(\rho_x^2)^2/12$. For a fixed gauge-independent invariant onsite canonical polynomial $O$, put $B=F^{1/2}OF^{-1/2}$. Then $YO=BY$ and $YX=TY$. Trace cyclicity gives
$$
 \omega_X(O)=\omega_T(B),\qquad
 C_N(R;O)=\frac{\operatorname{Tr}(X^{N-R}O X^R O)}{Z}
 =\frac{\operatorname{Tr}(T^{N-R}B T^R B)}{Z} .                    \tag{1}
$$
For $0\le R<N$ move $Y$ from one of the $N-R$ factors through the marked product, and close the trace with $Y^\dagger$. These identities allow different ordered polynomials in the two positions. For $R=1$, using $O X O=K^{1/2}O A O K^{1/2}$ gives the further identity
$$
 C_N(1;O)=\omega_T(F^{-1/2}O F O F^{-1/2}).                        \tag{2}
$$
In particular only bounded multiplication operators occur at a spatial mark.

On every sequence $m_N\to m_*$ in the cap, the spatial trace of these fixed-offset words tends to its flat infinite-volume vacuum value. Here are the inputs to this step. On doubled canonical creation and annihilation rows the conjugation by $F$ acts by a positive matrix with itself and its inverse uniformly bounded. Its fixed real powers have gauge-covariant, finite-range polynomial approximations in row norm, uniformly on the cap. Products of fixed degree retain the approximation after each of finitely many further conjugations. The [rooted CAR theorem](rooted_electric_gluino.md) and the [signed pressure comparison](routed_signed_pressure.md) give the pure flat spatial marginal on every such subsequence. The positive one-body spatial factor has spectrum in $[1+m,7+m]$. Excitation-density control selects the flat maximizing polarization at nonzero mass and also at zero, where the energy vanishes only at one momentum of Lebesgue measure zero. Finite closed spatial path factors tend to identity in the rooted frame. See the [equal-time proof][slice] and [fixed-mass extension][fixed].

For completeness, at fixed integer $R$ use $TO-(FOF^{-1})T=A^{1/2}[K,F^{1/2}OF^{-1/2}]A^{1/2}$ on the spatial side. For each fixed polynomial approximant the finite link-spin shifts have relative kinetic commutator of vanishing mean square by equations (1)–(3) of the [multitime argument][clocks]. The required large-spin moment recurrence holds throughout the cap by the [rooted proof](rooted_electric_gluino.md). The exterior empty arc has length $N-O(R)$, so trace Cauchy–Schwarz at this boundary removes the commutator; Schatten Hölder on the remaining arcs costs at most the other operator norms. First apply this to a fixed polynomial, then send its row-norm error to zero on the two bounded sides of the displayed identity. Repeating $R$ times and applying the rooted spatial limit gives, for $O=O^\dagger$,
$$
 \lim_{N\to\infty} C_N(R;O)
    =\langle O\Omega,e^{-R H_{\rm flat}}O\Omega\rangle.             \tag{3}
$$
Here $\Omega$ is the flat vacuum at $m_*$ and $H_{\rm flat}$ its energy operator above the vacuum. In the flat expression the outer half conjugations in (1) cancel against the vacuum eigenvalue and the intervening free transfer. Equation (2) suffices for all the one-lag estimates below.

## Six local modes

Use the $b,d,\Delta_p,E_p$ of the [flat onsite calculation](../continuum/FLAT_LOCAL_CHARGE_CONTACT.md) at $m_*$. Its vacuum occupation at spatial momentum $p$ is $n_p=(1-\Delta_p/\sinh E_p)/2$ off the zero set. Let $n$ be its integral against $d^3p/(2\pi)^3$ on $[-\pi,\pi]^3$, and $u=n(1-n)$. The anomalous onsite covariance integrates to zero by oddness. The local state has six independent Bernoulli occupations of probability $n$. For each spin row, occupations zero and three give a color singlet with combined probability $1-3u$, and occupations one and two give color spin one with combined probability $3u$. The spin-one tensor square contains the three color spins $0,1,2$ with dimensions $1,3,5$. Thus the limiting local probabilities in the physical trace are
$$
 p_0=(1-3u)^2+u^2,\qquad p_1=6(1-3u)u+3u^2,\qquad p_2=5u^2.
$$
Writing $q_N=\omega_X(Q)$, this gives
$$
 q_N\longrightarrow q=6u-10u^2,\qquad
 \omega_X(\rho_x^2)\longrightarrow 2p_1+6p_2=12u .                \tag{4}
$$
The sum of the two [charge-spinor anticommutators][charge] is $3\rho_x^2$ and its limiting expectation is $36u$. The shell $p_i\in[\pi/3,2\pi/3]$ for each momentum component bounds both occupations below there by $(1-\sqrt{1444/1453})/2$. Thus $n,1-n$, $q$, and $1-q$ have strictly positive uniform lower bounds.

## The one-step drop and the true logarithmic gap measure

The measure $\mu_Q$ of the [native criterion](../continuum/NATIVE_CHARGE_FOCK_GAP_CRITERION.md) assigns to each absolute log gap $s=|\log\lambda_i-\log\lambda_j|$ the weight $(\lambda_i^N+\lambda_j^N)|Q_{ij}|^2/(2Z)$, where $\lambda_i$ are physical transfer eigenvalues. Its mass is $q_N$. The difference between the first two clock readings is
$$
 q_N-C_N(1;Q)=\int
 \frac{(1-e^{-s})(1-e^{-(N-1)s})}{1+e^{-Ns}}\,d\mu_Q(s).
 \tag{5}
$$
By (2)–(4), its limit is the vacuum expectation of $1-e^{-H_{\rm flat}}$ in $(Q-q)\Omega$, with no division by that vector's norm. This vector has squared norm $q(1-q)$ and finite even excitation ranks $2,4,6,8$. In infinite volume its nonvacuum spectral mass at energy zero is zero because each tuple of momenta in its wavefunction has positive total energy almost everywhere. Equivalently the [flat charge estimate](../continuum/FLAT_LOCAL_CHARGE_CONTACT.md) bounds its mass below $a$ by $Ca^6$ uniformly in the cap. Hence the limit of (5) is strictly positive, uniformly in $m_*$. Compactness by mass subsequences gives a common positive lower bound for (5) for all sufficiently large $N$.

Since its kernel is between zero and $\min(s,1)$, Cauchy–Schwarz gives
$$
 \omega_X\big(|[-\log X,Q]|^2\big)
 =\int s^2\,d\mu_Q(s)\ \ge\ \frac{[q_N-C_N(1;Q)]^2}{q_N}.         \tag{6}
$$
The polar unitary $Y=UX^{1/2}$ gives $X^{-1/2}[Q,X]X^{-1/2}=U^\dagger F^{-1/2}[Q,F]F^{-1/2}U$. The two half-conjugated terms have uniformly bounded norm, say the difference has bound $C$. Hence $\int 4\sinh^2(s/2)\,d\mu_Q(s)\le C^2$. If (5) exceeds $\kappa$, the part of (5) below $a$ is at most $a$, and the part above $L$ is at most $C^2/[4\sinh^2(L/2)]$. Taking these bounds below $\kappa/4$ gives $\mu_Q([a,L])\ge\kappa/2$ for fixed $0<a<L$. Also the [neutral array inequality](../continuum/NATIVE_NEUTRAL_DEFECT_PRESSURE.md) now gives $Z_{1,k}/Z\le1-q_N$ for every divisor $k$ of $N$, a uniform loss from one.

For each integer $R\ge0$ the spectral kernel of (1) is $(e^{-Rs}+e^{-(N-R)s})/(1+e^{-Ns})$. Its difference from $e^{-Rs}$ is at most $2Rs e^{-(N-R)s}\le 2R/[e(N-R)]$ for $R<N$. Polynomial density on $e^{-s}\in[0,1]$ and (3) identify the weak limit of $\mu_Q$ with the spectral measure of $H_{\rm flat}$ in $Q\Omega$. This measure has mass $q$ and includes the atom $q^2$ at zero. The exponential tail bound just proved gives uniform integrability of $s^k$ for every fixed $k\ge0$. Thus the left side of (6) converges to $\|H_{\rm flat}Q\Omega\|^2$. For the relative mixing itself, transport its squared bounded spatial multiplier through the polar unitary and use the rooted one-slice limit as above. Its limit is the integral of $4\sinh^2(s/2)$ against the same flat measure. No higher exponential moment is used.

## The massless connected charge edge

Write $A(R),B(R)$ for the Brillouin integrals of $n_p e^{-R E_p}$ and $(1-n_p)e^{-R E_p}$. These are the normal onsite temporal contractions. The anomalous temporal contractions vanish by oddness. In Wick order with respect to $\Omega$, $Q$ is number conserving at this site: all onsite anomalous pairings vanish. Spin and color invariance make its quadratic part $\alpha$ times the centered total occupation. Its coefficient is fixed by differentiating the six Bernoulli weights, since the covariance with total occupation is $u\,dq/dn$ and its variance is $6u$. Higher Wick degrees have zero such covariance. Therefore
$$
 \alpha=\frac16\frac{dq}{dn}=(1-2n)(1-10u/3).
$$
There is also a finite polynomial for the entire connected reading at any $m_*$. Put $x=A(R)B(R)$. Wick monomials of degree $2r$ have $r$ creation and $r$ annihilation rows. Only equal degrees contract across the two points, giving their equal-time squared weights times $(x/u)^r$. In the six-mode calculation this gives
$$
 \begin{aligned}
 \lim_N C_N(R;Q-q_N)={}&
 \tfrac23(1-4u)(10u-3)^2 x\\
 &+\tfrac23(380u^2-200u+27)x^2
 +\tfrac{80}{3}(1-4u)x^3+20x^4 .                                \tag{7}
 \end{aligned}
$$
One exact extraction of the coefficients uses the even-algebra generator
$$
 \mathcal L(B)=\sum_{\ell\ {\rm onsite\ modes}}\left[
 (1-n)\left(c_\ell^\dagger Bc_\ell-\tfrac12\{c_\ell^\dagger c_\ell,B\}\right)
 + n\left(c_\ell Bc_\ell^\dagger-\tfrac12\{c_\ell c_\ell^\dagger,B\}\right)\right].
$$
Mix each mode with an independent copy in the same quasi-free state by the canonical row $e^{-t/2}c_\ell+(1-e^{-t})^{1/2}c'_\ell$, and take expectation over the copy. The derivative at zero on even words is the displayed generator by expanding to two copy rows and applying the CAR. A locally Wick-ordered monomial of degree $2r$ acquires exactly $e^{-rt}$: Wick order for the common covariance is preserved under the mixing and only the words without a remaining Wick-ordered copy row survive. Thus the five traces of $Q\mathcal L^kQ$ for $k=0,1,2,3,4$ are the moment transform with entries $(-r)^k$ of the five equal-time weights, including $q^2$ at $r=0$. The [exact matrix replay](check_local_gauss_charge.py) evaluates them in the 64 occupation states. Each trace is polynomial in $n$ of degree at most $6+k$, so eleven rational evaluations, the distinct eigenvalues $0,-1,-2,-3,-4$, and the same degree bound for the displayed weights certify the polynomial for all $n$.

In particular the one-step drop has an explicit uniform lower limit. On the shell $|p_i|\in[\pi/3,2\pi/3]$ for all three components, put $c_0=(1-\sqrt{1444/1453})/2$. The shell fraction is $1/27$, both occupations are at least $c_0$, and $E_p\ge\log b>\log2$. Hence $A(1)\le n-c_0/54$, $B(1)\le1-n-c_0/54$, and $u-A(1)B(1)\ge c_0/108$. On $|p_i|\ge\pi/2$ for all components (fraction $1/8$), $b>3$ and $\Delta_p/\sinh E_p\ge8/\sqrt{76}>9/10$. The negative part can occur only at $b<1$, hence $|p|<\pi/72$ by $1-\cos p_i\ge2p_i^2/\pi^2$. It follows that $1-2n\ge9/80-72^{-3}>1/10$ and $\alpha\ge1/60$. The quadratic Wick term alone gives a one-step drop at least $6\alpha^2[u-A(1)B(1)]\ge c_0/64800$. The other Wick ranks contribute nonnegatively. Equations (5) and (6) therefore yield an explicit positive lower limit on the whole cap. The cutoff at which half this constant holds is qualitative.

The finitely many preceding periods also have a positive floor on the compact cap. In the finite flat Fock space take the invariant maximizing Gaussian vacuum, emptying the zero modes if present. Three component shell counts give $1-2n\ge (9/10)(1/2-1/N)^3-(1/72+1/N)^3>0$ for $N\ge36$. A nonempty interior occupation shell then gives a strict drop by the same quadratic Wick term on the finite mesh. Hence $[Q,F(I)]$ is nonzero on a global color singlet. To see this on the local-Gauss space, use this singlet as a constant vector in a spatial spanning-tree frame and undo the frame on each configuration. The resulting equivariant section is continuous and agrees with the singlet at identity links. By continuity $[Q,F]$ applied to it is nonzero on an open set of positive Haar measure. Multiplication by the positive $v$ preserves this. The physical $K^{1/2}$ is injective with dense range, so $[Q,X]=K^{1/2}[Q,A]K^{1/2}\ne0$. Faithfulness and (5) give a positive drop. At fixed $N$ the bounded spatial multiplier is norm continuous in $m$, and the traces are continuous by the trace-ideal bounds for the original Wilson convolution. The minimum over each compact finite-period cap is positive. Together with the large-$N$ limit this yields one strictly positive floor for every admitted period and mass.

Wick degrees $4,6,8$ require at least four cross contractions. At $m_*=0$, $E_p/|p|\to1$ and $n_p\to1/2$ at the origin. The dispersion is bounded below off any ball there and by $c|p|$ inside, so rescaling the integrals gives $R^3 A(R),R^3 B(R)\to 1/(2\pi^2)$. Also $\Delta_p>0$ almost everywhere, hence $\alpha>0$. For the centered physical mark $Q-q_N$ this proves
$$
 \lim_{R\to\infty} R^6\lim_{N\to\infty} C_N(R;Q-q_N)
  =\lim_{R\to\infty}6\alpha^2 R^6 A(R)B(R)
  =\frac{3\alpha^2}{2\pi^4}.
$$
The corresponding limiting measure on $(0,h]$, divided by $h^6$, tends to $3\alpha^2/(2\pi^4\,6!)$ as $h\downarrow0$, by the positive Laplace-transform Tauberian theorem. The trace for $Q-q_N$ is positive and log convex as a sum of positive exponentials in the time separation. Extrapolating from fixed $R,R+1$ to $N/3$ and then sending $R\to\infty$ gives $N^{-1}\log C_N(N/3;Q-q_N)\to0$ for any $m_N\to0$ in the cap. The same-time upper is at most one. The [separated odd spinor calculation](local_charge_spinor_spectrum.md) treats the charge-carrying canonical rows themselves. The original negative Ward numerator still requires its two distinct current columns.

Independent OpenAI Codex AI checks by scope_review and transfer_review covered the transfer cuts, character multiplicities, bounded-lag transport, thermal gap kernel and massless charge coefficient. [Exact finite replay](check_local_gauss_charge.py)

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/b1334f26f8d091958b4852ff2341197471719346
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean#L55-L86
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean#L22-L70
[slice]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_slice_gluino_hierarchy.md
[fixed]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md
[clocks]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_multitime_gluino_singlets.md
[charge]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f35d18f50eeecaa7f0ccca39aa6f5d87672a57aa/n1/research/openai_november_reproduction_20261201/continuum/LOCAL_ODD_NATIVE_PARITY_REDUCTION.md
