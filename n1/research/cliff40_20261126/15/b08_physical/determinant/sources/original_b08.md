# B08, Wilson–Majorana: a Ward-functional condition for zero soft gluino mass

Task `B08-wilson`, Issue #15. Input `a25ea6491ecb34f4d2ba52b31e75d47cc308b63a`. Operator lbotao399-stack; derivation and replay by Claude Code (Anthropic, `claude-fable-5-2`). Preparatory packet: one renormalization condition, its exact finite-regulator response, a conditional existence statement and the hypothesis table. No critical trajectory is proved and no milestone change is requested.

Model, normalization and notation are those of the Wilson packet: compact $SU(2)$ links with Haar measure, weight $e^{-S_W/g^2}$, one adjoint Majorana field with $S_f=\tfrac12\lambda^TCD_W(m)\lambda$, periodic links, spatially periodic and temporally antiperiodic gluino, $N^4$ sites with $3\mid N$, $I=[-\varepsilon,\varepsilon]$, $\varepsilon=1/2592$. Equation numbers prefixed CW refer to [current_and_ward.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/ward/current_and_ward.md), TM to [thermal_mass_endpoint.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md), TC to [thermal_channels.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/ward/thermal_channels.md).

## 1. Operators and the exact timeslice identity

With $\gamma(F^a)=\sum_{\rho<\sigma}\gamma_\rho\gamma_\sigma F^a_{\rho\sigma}$ (clover curvature CW(4)), $S_\mu$ of CW(5), $W$ of CW(9), $R$ of CW(8), $B$ of CW(19):

$$
\chi=\sum_a\gamma(F^a)\lambda^a=\chi^E+\chi^B,\qquad
\chi^E=\sum_{i,a}\gamma_0\gamma_iF^a_{0i}\lambda^a,\qquad
\chi^B=\sum_{i<j,a}\gamma_i\gamma_jF^a_{ij}\lambda^a ,
$$

$$
T_0=\sum_{i,a}\gamma_iF^a_{0i}\lambda^a,\qquad
S_0=\gamma(F^a)\gamma_0\lambda^a=-T_0+\sum_{i<j,a}\gamma_0\gamma_i\gamma_jF^a_{ij}\lambda^a ,
$$

$$
B=B_0+m\chi,\qquad
B_0=-R+\sum_a\gamma(F^a)(W\lambda)^a
+\frac{g^2}{4}\sum_{\mu,a}\gamma_\mu\lambda^a_x
\Big[\lambda^TC\big(X_{(x,\mu),a}D_W+(\operatorname{Ad}U^{-1}_{x-\mu,\mu})^{ab}X_{(x-\mu,\mu),b}D_W\big)\lambda\Big].
$$

$B_0$ is a polynomial in the fields independent of $m$; $\{S_0,T_0\}$ spans the two temporal $F\lambda$ contractions and $\{\chi^E,\chi^B\}$ is the list TC(2). Timeslice sums $\Phi_t=\sum_{\vec x}\Phi(t,\vec x)$, $(\partial_0^c\Phi)_t=\tfrac12(\Phi_{t+1}-\Phi_{t-1})$.

**Lemma 1.** Let $2\le t\le N-2$ and let $O$ be a polynomial in $\lambda$ on slice $0$ and in links with both endpoints in slices $\{N-1,0,1\}$. For every real $m$ before normalization, and for $m\in I$ after division by $Z_N(m)>0$ (TM(8)), for each free spinor component,

$$
\big\langle\big[(\partial_0^cS_0)_t+B_{0,t}+m\chi_t\big]\,O\big\rangle_m=0. \tag{1.1}
$$

*Proof.* In CW(21) take $\xi_x=e_\alpha\mathbf 1[x_0=t]$. Then $\partial^c_j\xi=0$, $(\partial^c_0\xi)_x=\tfrac12e_\alpha(\mathbf 1[x_0=t-1]-\mathbf 1[x_0=t+1])$, so the left side of CW(21) is $e_\alpha^TC\langle(\partial^c_0S_0)_tO\rangle$; no difference crosses the seam. $Q_\xi$ of CW(15) changes only $\lambda$ on slice $t$ and links with an endpoint on slice $t$, hence $Q_\xi O=0$. CW(21) gives $e_\alpha^TC\langle[(\partial^c_0S_0)_t+B_t]O\rangle=0$ for all $\alpha$; $C$ is invertible. $\square$

## 2. The condition

Probe $O_\beta=\chi_\beta(0)$ at the origin (its clover leaves lie in slices $N-1,0,1$). For a spinor-valued odd local polynomial $\Phi$ put $\mathcal G^\Phi_{\alpha\beta}=\langle\Phi_{t,\alpha}O_\beta\rangle_m$ and

$$
\ell_1(\mathcal G)=\operatorname{tr}(C\mathcal G),\quad \ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G);\qquad
s_i=\ell_i(\mathcal G^{\partial_0^cS_0}),\ \ \tau_i=\ell_i(\mathcal G^{\partial_0^cT_0}),\ \ c_i=\ell_i(\mathcal G^{\chi}),\ \ b_i=\ell_i(\mathcal G^{B_0}).
$$

$$
(1.1)\ \Longrightarrow\ s_i+b_i+m\,c_i=0,\qquad i=1,2. \tag{2.1}
$$

With $\delta=c_1\tau_2-c_2\tau_1\neq0$ the system $s_i+A\tau_i+\mathfrak m\,c_i=0$ has the unique solution

$$
\mathfrak m=\frac{s_2\tau_1-s_1\tau_2}{\delta},\qquad A=\frac{s_1c_2-s_2c_1}{\delta}, \tag{2.2}
$$

$$
(2.1)\ \Longrightarrow\ b_i=A\tau_i+\hat\mu\,c_i,\qquad
\mathfrak m=m+\hat\mu,\qquad \hat\mu=\frac{b_1\tau_2-b_2\tau_1}{\delta}. \tag{2.3}
$$

**Condition RC.** At period $N$, coupling $g$ and separation $t$, a bare mass $m\in I$ is critical when $\delta_N(m)\ne0$ and $\mathfrak m_N(m)=0$. Prescription: $N\ge6$, $t=t_N=N/3$ (so that $2\le t_N\le N-2$ in Lemma 1; $N=3$ is excluded), $g_N^2=K_0/\log N$; a trajectory $m_N$ has zero soft mass when $N\,\mathfrak m_N(m_N)\to0$.

No contact term enters (Lemma 1); odd$\times$odd amplitudes have no vacuum subtraction. $\mathfrak m$ and $A$ are unchanged by an invertible change of $(\ell_1,\ell_2)$, by a common rescaling of the probe and by moving the seam; $S_0\to S_0+\zeta T_0$ gives $A\to A-\zeta$, $\mathfrak m\to\mathfrak m$. By formal power counting the dimension-$11/2$ remainder of the identity shifts $\mathfrak m$ by $O(t^{-2})$ in lattice units; the choice $t_N=N/3$ keeps $N t_N^{-2}\to0$, a fixed lattice separation does not.

## 3. Exact response to the bare mass

$\Sigma=\tfrac12\sum_x\lambda_x^TC\lambda_x=\partial_mS_f$. For an $m$-independent polynomial $\Phi$, $\widehat\Phi(m)=\int dU\,e^{-S_W/g^2}\int d_C\lambda\,e^{-S_f(m)}\Phi$ is a polynomial in $m$ and

$$
\partial_m\widehat\Phi=-\widehat{\Phi\Sigma},\qquad
\partial_m\langle\Phi\rangle_m=-\langle\Phi\,\Sigma\rangle_m+\langle\Phi\rangle_m\langle\Sigma\rangle_m\quad(m\in I). \tag{3.1}
$$

The first identity holds at every real $m$ and on every kernel stratum ($\Sigma$ is even; the integrand is polynomial on a compact domain). Let hats denote unnormalized amplitudes, $\hat x_i=Z_Nx_i$, and $\hat x^\Sigma_i$ the same amplitude with $\Sigma$ inserted. Then $Z_N$ cancels in (2.2)–(2.3):

$$
\mathfrak m=\frac{P}{\hat\delta},\qquad
P=\hat s_2\hat\tau_1-\hat s_1\hat\tau_2=(\hat b_1\hat\tau_2-\hat b_2\hat\tau_1)+m\hat\delta,\qquad
\hat\delta=\hat c_1\hat\tau_2-\hat c_2\hat\tau_1, \tag{3.2}
$$

$$
\partial_m\mathfrak m=1+\partial_m\hat\mu,\qquad
\partial_m\hat\mu=\frac{-(\hat b^\Sigma_1\hat\tau_2+\hat b_1\hat\tau^\Sigma_2-\hat b^\Sigma_2\hat\tau_1-\hat b_2\hat\tau^\Sigma_1)
+\hat\mu\,(\hat c^\Sigma_1\hat\tau_2+\hat c_1\hat\tau^\Sigma_2-\hat c^\Sigma_2\hat\tau_1-\hat c_2\hat\tau^\Sigma_1)}{\hat\delta}. \tag{3.3}
$$

$\hat b_i$ is the sum of two-gluino minors (from $-R+\gamma(F)W\lambda$) and $g^2$ times four-gluino minors (cubic term of CW(19)); $\hat b_i^\Sigma$ contains four- and six-gluino minors. $P$ and $\hat\delta$ are polynomials in $m$ of degree at most $12N^4$; the critical set in $I$ is the zero set of $P$ off the zeros of $\hat\delta$.

## 4. Conditional existence, uniqueness and tuning

**Proposition 2.** Fix $N,g,t$ and $J=[m_-,m_+]\subset I$ with $\delta\neq0$ on $J$.

1. $\mathfrak m(m_-)<0<\mathfrak m(m_+)$ $\Rightarrow$ there is a critical $m_*\in(m_-,m_+)$.
2. $\partial_m\mathfrak m\ge\kappa>0$ on $J$ $\Rightarrow$ at most one critical point in $J$, and $|m-m_*|\le|\mathfrak m(m)|/\kappa$ for $m\in J$.
3. If $J=[-\mu^0-r',-\mu^0+r']$ and $\sup_J|\hat\mu-\mu^0|\le r<r'$, then 1 holds and $|m_*+\mu^0|\le r$; if also $\sup_J|\partial_m\hat\mu|\le\theta<1$, then 2 holds with $\kappa=1-\theta$.
4. For a second probe datum with functional $\mathfrak m'$ and critical $m'_*\in J$, under 2: $|m_*-m'_*|\le\sup_J|\mathfrak m-\mathfrak m'|/\kappa$.

*Proof.* $\mathfrak m=P/\hat\delta$ is real analytic on $J$ (reality of $s_i,\tau_i,c_i,b_i$: Cliff40 13 §1.1, PR #158, through $B=C\gamma_5$; the same involution is $J$ of W1 R.1–R.4, PR #129). 1: intermediate value theorem, with $\mathfrak m(m_\pm)=\pm r'+(\hat\mu-\mu^0)$ in case 3. 2: mean value theorem. 4: $|\mathfrak m(m'_*)|=|\mathfrak m(m'_*)-\mathfrak m'(m'_*)|$ and 2. $\square$

## 5. Position relative to the proved mass windows

Inputs, each with its own scope and review: W1, [bare-coupling window, §4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7a44ebc9390f7c99a4be9e8adf090a20d219eef2/n1/research/wilson_bare_coupling_window/README.md): on $|m|\le c_dg_N^2/2$ the normalized absolute integral of a complete minor of fixed separated clusters with an odd cluster is $\le C_PN^{-P}$ for every $P$. W2, [local gauge marginal, §5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ecf4bf18270a3bc73b8352c063baa08c694e0895/n1/research/wilson_local_gauge_marginal/README.md): on $-c_{24}g_N^2/2\le m\le\varepsilon$ the odd thermal probability is $\le Ce^{-c(\log N)^2}$ and a trajectory with a nonvanishing covered odd two-point limit has $m_N<-\tfrac12c_{24}g_N^2$ eventually. W3, [one-loop mass](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/88f1891ae032b842649df4456ab73ad47d77da05/n1/research/wilson_one_loop_mass/README.md): the formal infinite-volume coefficient $[g^2]m_{\rm crit}=-2\int(\hat k^{-2}+2F^{-1})<-9/20$ (value $-0.65143$).

$s_i,\tau_i,c_i$ at $t=N/3$ are sums of $N^3$ translates of one separated odd–odd two-gluino minor with clover rows. Let $d\ge24$ bound the single-link degree of the vacuum Pfaffian and of these minors. In the finite-range Wick representative of W2 §3 no pairing joins clusters at distance $N/3>2\lceil(\log N)^4\rceil$, and its constants are translation invariant; by (2.1) the bound passes to $b_i$:

$$
-\tfrac12c_dg_N^2\le m\le\varepsilon\ \Longrightarrow\ |s_i|,|\tau_i|,|c_i|,|b_i|\le Ce^{-c(\log N)^2}. \tag{5.1}
$$

Canonical scaling of a propagating $\chi$ is $c_2\sim N^{-4}$ (physical $\chi$ has dimension $7/2$; the Gaussian replay gives $N^4c_2\to\approx42$ per unit $g^2$). For any sequence of sets $J_N\subset I$ with $\liminf_N\inf_{m\in J_N}N^{4}|c_{2,N}(m)|>0$:

$$
J_N\subset[-\varepsilon,-\tfrac12c_{d}g_N^2)\quad\text{eventually}. \tag{5.2}
$$

For a single trajectory with $\liminf_NN^4|c_{2,N}(m_N)|>0$ the same argument gives only $m_N<-\tfrac12c_dg_N^2$ eventually.

So $J_N$ consists of negative bare masses. The statements proved only for $0\le m\le\varepsilon$ (Pfaffian sign theorem and E03 contact of [positive_mass_contact.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage35_20261124/currents/positive_mass_contact.md), E05 subtraction of [local_high_energy_subtraction.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage35_20261124/currents/local_high_energy_subtraction.md)) are not available on $J_N$. The statements on all of $I$ (TM(8), TM(10), the transfer interval $0<\kappa<1/6$, the fine-block gap, CW(21)) are available exactly when $J_N\subset I$. With the formal center $\mu^0=0.65143\,g^2$ of W3, $\mu^0<\varepsilon$ reads $g^2<5.92\times10^{-4}$, i.e. $\log N>1688.6\,K_0$ on $g_N^2=K_0/\log N$; this is arithmetic on a formal coefficient, not a bound on $m_*$.

## 6. Hypothesis table

| | Statement | Needed for | Status |
|---|---|---|---|
| P1 | $Z_N(m)>0$ on $I$ | normalized amplitudes | proved, TM(8) |
| P2 | finite Ward functional with the cubic defect, all sources | (1.1), (2.1) | proved, CW §§5–7 |
| P3 | response (3.1)–(3.3) | (3.3), Prop. 2 | proved here; exact replay |
| P4 | Proposition 2 | reduction of existence to H1–H3 | proved here |
| P5 | W1, W2 | (5.1), (5.2) | W1, W2 proved in #61, #66 (open PRs, AI-reviewed); (5.1) is drawn here from W2 §3 and awaits confirmation by its reviewer |
| H1 | $\delta_N\ne0$ on $J_N$ | definition of $\mathfrak m_N$ | open; Gaussian replay $\delta/(c_2\tau_1)\in[-1.0003,-0.951]$ |
| H2 | $\sup_{J_N}|\hat\mu_N-\mu^0_N|\le r_N<r'_N$, $J_N\subset I$ | existence; mass domain | open; only the formal W3 center |
| H3 | $\partial_m\mathfrak m_N\ge\kappa>0$ on $J_N$, $\kappa$ uniform | uniqueness; tuning error $|m-m_*|\le|\mathfrak m|/\kappa$ | open; (3.3) is the quantity to bound |
| H4 | $\sup_{J_N}N|\mathfrak m_N-\mathfrak m'_N|\to0$ for probes $\chi^E,\chi^B$, other $(\ell_1,\ell_2)$-independent data, $t/N\in(0,1)$ fixed, and $\ell$ | identification with one soft mass; TC(2) allows two power-divergent coefficients and $m$ tunes one | open; Gaussian replay spread $\le0.115$ at $N=24$ |
| H5 | $\liminf N^4|c_{2,N}(m_N)|>0$ on the trajectory; for a window, $\liminf_N\inf_{J_N}N^4|c_{2,N}|>0$ | nontrivial odd sector; (5.2) in the corresponding form | open |
| H6 | E03, E05 and the nonnegative-mass low-band bounds extended to $J_N$ | B09, E07 on the critical trajectory | open; $J_N$ is outside their proved scope by (5.2) |

Not chosen: bare $m=0$ or a free pole (excluded by the task; by W2 the odd sector vanishes there); the connected adjoint-pion amplitude (one Wick pairing weighted by the Pfaffian, not a complete source minor, no absolute integrability at kernel strata shown); the kink of $\partial_m\log Z_N$ (source-free, no relation to the current identity without an infinite-volume first-order theorem; its exact convexity structure is in [mass_convexity.md](mass_convexity.md)); the single amplitude $c_1=0$ (does not involve the current; replay value $c_1/c_2$ is listed as a cross-check).

**Variant RC′ (fixed terminal coupling).** Condition RC fixes the bare coupling $g_N^2=K_0/\log N$. The route W-Oct and Cliff40 13 (PR #158, (15)–(23)) impose instead a fixed terminal coupling $\beta_0(\beta,m)=\bar\beta$ and $\mathfrak m_N=0$ on that graph; the two prescriptions give different bare couplings in general (review of PR #158, O1). For RC the fixed-bare slope H3 is the required quantity; for RC′ the slope along $\beta_0=\bar\beta$ (PR #158 (15)–(18)) replaces H3, and the existence of $(\beta_0,\mu_0)$ as interacting coordinates (C15/C16; W6 Proposition 4.1, PR #169) is an additional hypothesis.

## 7. Finite replay

From the repository root, input revision as above, Python 3.13, NumPy 2.2.6, SymPy 1.14.0:

~~~sh
python3 -I -B n1/research/team_20261124/b08/verify_b08.py
~~~

Output of the run recorded in [b08_verification.json](b08_verification.json) (18 s):

- (2.2)–(2.3), probe-plane covariance, $S_0\to S_0+\zeta T_0$ and (3.3): 9 exact identities.
- CW(10)–(12) at linear order in the link field in Fourier variables $e^{ik},e^{ip}$: all 16 entries vanish identically.
- (3.1): 31 even Grassmann monomials of degree $\le4$ on a six-generator Majorana Gaussian, polynomial identity in $m$; the family has a real kernel point.
- Gaussian (order $g^2$, trivial vacuum, zero mode removed) thermal lattices $N=12,18,24$, $t=N/3$, $mN\in\{-1,0,1\}$, probes $\chi,\chi^E,\chi^B$: residual of (2.1) $\le10^{-13}$ relative; for probe $\chi$:

| $N$ | $N\mathfrak m$ at $mN=-1$ | $mN=0$ | $mN=1$ | $A$ at $m=0$ | $N^4c_2$ at $m=0$ |
|---:|---:|---:|---:|---:|---:|
| 12 | $-0.00241$ | $0.98910$ | $2.01871$ | $0.18695$ | $46.19$ |
| 18 | $-0.83803$ | $0.20213$ | $1.21164$ | $0.06442$ | $43.86$ |
| 24 | $-0.96412$ | $0.07063$ | $1.07215$ | $0.03256$ | $42.98$ |

The Gaussian replay checks normalization and nondegeneracy of RC at leading order only. It contains no interacting estimate, no toron sector and no uniformity statement.

## 8. Remaining gap and excluded conclusions

H1–H6 are unproved. In particular no existence of a critical trajectory, no bound on $\hat\mu_N$ beyond the formal one-loop center, no control of (3.3), and no statement that $J_N\subset I$ at any finite $N$ is claimed. B08, B09 and E07 are unchanged. First missing estimate: a lower bound for $|\hat\delta_N|/Z_N^2$ and an upper bound for $|\partial_m\hat\mu_N|$ on a window below $-\tfrac12c_{d}g_N^2$.
