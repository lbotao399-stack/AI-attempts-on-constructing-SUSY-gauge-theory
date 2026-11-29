# Electric excess in the original compact Wilson residue

Issue 149, Wilson–Majorana B08.3. Human operator Li Botao. Calculation by OpenAI Codex on `9b2b66c2bf155a6590552a8bd86e509806048b42`. At each fixed $N\ge12$, $3\mid N$, take $t=N/3$ and $|m|\le1/2592$. Use the original electric and magnetic selfcorrelations $G_{EE},G_{BB}$, their signed vacuum partition and the centered difference $\partial_0^c$ of the [electric readout identity (24a)](../../b08_running_mass_20261128/inputs/electric_magnetic_derivative_gram.md). Then
$$
 \lim_{g\downarrow0}\frac{-\partial_0^cG_{EE}(t)+\partial_0^cG_{BB}(t)}{g^2}
 >2^{-11}N^{-7}\exp[-(t+1)|\log(1+m)|].                               \tag{1}
$$
Consequently for each such $N$ there is $g_*(N)>0$ such that $0<g<g_*(N)$ implies $\tau_1<\tfrac12\partial_0^c c_2<0$ throughout the **whole mass cap**. In particular any zero of the actual numerator there has nonzero physical determinant, by the [original common-zero criterion (28)](../../b08_running_mass_20261128/inputs/electric_magnetic_derivative_gram.md). The running family requires a separate signed comparison; a quantitative loss of relative accuracy is given below.

## Finite-period electric and magnetic spin traces

Use the exact original [compact Wilson residue, (4)](../../b08_actual_tuning_20261128/inputs/compact_ward_root.md), with spatial momentum $\boldsymbol k$, $\widehat k_i=2\sin(k_i/2)$ and $h_i=\cos(k_i/2)$ on the three spatial axes. For the trace with $\gamma_0$, both purely electric and purely magnetic selfcorrelations select only the $\gamma_0$ coefficient of the Wilson inverse $Y$. The scalar contribution has an odd number of Dirac factors. A spatial-vector contribution in either selfcorrelation has an odd number of temporal indices in its trace and vanishes. The surviving trace $-\operatorname{tr}(\gamma_0 P_A\gamma_0 P_B)$ equals $-4\delta_{AB}$ on electric planes and $4\delta_{AB}$ on magnetic planes, with $P_{(i,j)}=\gamma_i\gamma_j$ for $i<j$.

For $\boldsymbol k\ne0$ both boson poles give the same diagonal clover coefficients. Write $\omega_b$ for their positive energy, fixed by $2\cosh\omega_b=2+\sum_{j\ {\rm spatial}}\widehat k_j^2$. At either pole $\widehat k_0^2=-\sum_{j\ {\rm spatial}}\widehat k_j^2$ and $h_0^2=1+\sum_{j\ {\rm spatial}}\widehat k_j^2/4$. After removing the common positive boson factor, minus the electric clover diagonal trace minus the magnetic clover diagonal trace is exactly
$$
 \begin{aligned}
 &h_0^2\sum_{i\ {\rm spatial}}h_i^2\sum_{j\ne i\ {\rm spatial}}\widehat k_j^2
 -\sum_{i<j\ {\rm spatial}}h_i^2h_j^2(\widehat k_i^2+\widehat k_j^2)\\
 &\hspace{1cm}=\sum_{i\ {\rm spatial}}\widehat k_i^2(h_0^2-h_i^2)\sum_{j\ne i\ {\rm spatial}}h_j^2
 =\tfrac14\sum_{i\ {\rm spatial}}\widehat k_i^2
 \left(\widehat k_i^2+\sum_{j\ {\rm spatial}}\widehat k_j^2\right)
 \sum_{j\ne i\ {\rm spatial}}h_j^2\ge0 .                                 \tag{2}
 \end{aligned}
$$
Its two remaining factors are the color-traced periodic boson Green function and the temporal Dirac coefficient,
$$
 \frac{3(e^{-t\omega_b}+e^{-(N-t)\omega_b})}{2\sinh\omega_b(1-e^{-N\omega_b})},\qquad
 \frac{e^{-t\omega_f}+e^{-(N-t)\omega_f}}{2b(1+e^{-N\omega_f})}.
$$
Here $b=1+m+\sum_{i\ {\rm spatial}}(1-\cos k_i)$ and $2b\cosh\omega_f=b^2+1+\sum_{i\ {\rm spatial}}\sin^2 k_i$ as in the original Wilson inverse. Both factors are positive and decrease for $0<t<N/2$. The original contribution to (1) is $4/N^3$ times (2) times minus the centered difference of their product. At zero spatial momentum the compact logarithmic residue includes its constant commutator. The original separated clover covariance is $\operatorname{diag}(-2,-2,-2,1,1,1)/N$. Thus its coefficient after the same spin contraction and removal of $4/N^3$ is $3/N$ times the temporal Dirac coefficient at $\omega_f=|\log(1+m)|$. Its contribution to (1) is nonnegative, including its vanishing at $m=0$.

## A uniform axial mode and the massless limit

At $\boldsymbol k=(2\pi/N,0,0)$, (2) equals $\widehat k_1^4\ge256/N^4$. Moreover $2<N\omega_b=2N\operatorname{arsinh}(\sin(\pi/N))\le2\pi$ by $\sin(\pi/N)\ge2/N$ and $\operatorname{arsinh}(v)\ge v/\sqrt2$ on $[0,1]$. Minus the centered difference of the first thermal factor is $3e^{-t\omega_b}(1-e^{-(N-2t)\omega_b})/[2(1-e^{-N\omega_b})]>1/45$. Here $e^{-t\omega_b}>1/27$ and $1-e^{-(N-2t)\omega_b}>2/5$.

For this mode $1/2<b<2$. The identity $\omega_f=2\operatorname{arsinh}(\sqrt{(b-1)^2+\sin^2(2\pi/N)}/(2\sqrt b))$ and the unit Lipschitz bound for $\operatorname{arsinh}$ give
$$
 \omega_f\le|\log b|+|\sin(2\pi/N)|/\sqrt b
 \le |\log(1+m)|+4\pi^2/N^2+2\sqrt2\pi/N
 < |\log(1+m)|+13/N.
$$
Since $t+1\le N/2$, the second thermal factor at $t+1$ exceeds $2^{-15}e^{-(t+1)|\log(1+m)|}$. Positivity and monotonicity bound minus the centered difference of the product below by this value times minus the centered difference of the boson factor. Multiplication by $4\cdot256/(45N^7)$ proves (1). At fixed $N$ the compact convergence is uniform on the cap by the domination for mixed clover pairs of the original residue. Half the minimum of (1) therefore persists in the actual $g^{-2}$-scaled difference for all sufficiently small positive $g$. Equation (24a) and strict negativity of $\partial_0^c c_2$ give the stated strict bound on $\tau_1$.

At $m=0$ the exact limiting coefficient of $N^{-7}$ in (1) is
$$
 \lim_{N\to\infty}N^7\lim_{g\downarrow0}
 \frac{-\partial_0^cG_{EE}(t)+\partial_0^cG_{BB}(t)}{g^2}
 =3\sum_{\substack{x\in2\pi\mathbb Z^3\setminus\{0\}\\\rm spatial\ momenta}}
 \left(q^4+\sum_{i\ {\rm spatial}}x_i^4\right)
 \frac{e^{-2q/3}-e^{-4q/3}}{1-e^{-2q}},\qquad q=|x|.                     \tag{3}
$$
Indeed $N^4$ times (2) converges at $x=N\boldsymbol k$ to $(q^4+\sum_i x_i^4)/2$. The first thermal factor divided by $N$ converges to $3G$ of the compact residue and the second to $U$ at $E=q$. At $u=t/N$ one has $-\partial_u(GU)=(e^{-2qu}-e^{-2q(1-u)})/[2(1-e^{-2q})]$. The centered lattice difference converges to this derivative with the respective $N$ factor. In the centered zone the two pole energies are between $c|\boldsymbol k|$ and $C|\boldsymbol k|$ at zero mass. The boson denominator costs at most $CN/q$, the time difference on the product costs $Cq/N$, and both images decay exponentially in $q$ near $u=1/3$. Since $N^4$ times (2) is bounded above by $Cq^4$, a summable $Cq^4e^{-cq}$ dominates the sum. The zero spatial mode has zero difference here.

## Crossover before the prescribed coupling

Write $\rho=1/3$ as in the compact source, and fix $M,K_0>0$. Uniformly in $|m|\le M/N$ inside the mass cap and in
$$
 \frac{36\cdot146279772979200}{\rho}\frac{\log N}{N}\le g^2\le\frac{K_0}{\log N},
$$
the ratio of the actual scaled electric excess on the left of (1), before taking its limit, to its fixed-period $g\downarrow0$ value has absolute value at most $C_{M,K_0}/(\log N)^2$ for all sufficiently large $N$. To check this apply [the original bound (9)](../../b08_actual_tuning_20261128/inputs/compact_ward_root.md) to every centered self-pair. Equivalently use its proof with the two corresponding bounded clover rows; both odd insertion times stay at distance at least $t-1$. Its auxiliary mass is $b=m+g^2/146279772979200$ in this comparison only. At the lower coupling endpoint, $(t-1)\log(1+b/4)=9\log N+O_M(1)$ uniformly. At the same mass the exponent increases with the coupling. The exceptional factor $\eta N^{3/2}$ tends uniformly to zero since its largest value is at $g^2=K_0/\log N$, and the period condition holds already at the lower endpoint. The prefactor after multiplying (9) by $N^7/g^2$ is at most $CN^9/(\log N)^2$. On $|m|\le M/N$ the exponential in (1) is bounded below by a positive constant depending only on $M$. Together these estimates prove the ratio bound. Continuity in positive coupling and the compact endpoint limit give, for each such mass and sufficiently large period, a coupling at or below the lower endpoint where the scaled electric excess equals half its compact value. Its sign on the prescribed family remains undetermined.

[Exact finite replay](check_ordered_electric_excess.py) checks the complete electric and magnetic Clifford traces and the original finite time inverse on the two periodicity choices, with nonzero spatial modes at periods 12, 39 and 42, both signed endpoints, zero mass, and the compact zero-mode contribution.
