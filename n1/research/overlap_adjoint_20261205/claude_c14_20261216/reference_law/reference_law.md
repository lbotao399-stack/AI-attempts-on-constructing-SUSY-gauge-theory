# C14 clause 3, adjoint-overlap route: the reference law ν of #607 and the bound on p

Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input main `397427bbd188951c91b805dde453ac65c30004ca` (after #607); branch `work/305-claude-c14-regime-finetags` head `46e6d64` (PR #600). Distinct (non-Anthropic) analytic review requested.

Paths relative to `n1/`; `OA` = `research/overlap_adjoint_20261205`. Every `@397427b` file below is byte-identical at `46e6d64`.

Tags: **[R]** proved here or cited theorem; **[N]** floating-point evaluation of an exactly defined quantity (convergence checked); **[H]** perturbative/one-loop, not proved.

## 0. Imported definitions

$$
p=\inf_N E_\nu f,\qquad \Delta_n=\big|E_\mu\operatorname{Tr}_{\rm adj}P^n-E_\nu\operatorname{Tr}_{\rm adj}P^n\big|,\qquad
\text{(5a)}:\ \tfrac12\sum_{n\le K_0}|a_n|\Delta_n\le\tfrac p8,\quad K_0\ge\tfrac{64}{\pi(H-h)p}
$$

`OA/overlap_toron_perturbative_margin_dec16.md@397427b:25-28,34-38,63-75`; ν = "any flat-holonomy reference law" in (4) of `OA/overlap_toron_smooth_test_dec16.md@397427b:62-76`; μ = unrestricted terminal top law (density $p_c/Z_c$), `OA/claude_c14_20261216/clause3_normalization.md@46e6d64:27-32,242`.

$$
\Delta(\theta)=d\big(2\theta,(2\mathbb Z+1)\pi\big),\quad
f=\operatorname{clip}\Big(\tfrac{\Delta-h}{H-h},0,1\Big),\quad
a_n=\tfrac{2[\cos nH-\cos nh]}{\pi(H-h)n^2},\quad
\cos(n(\pi-2\theta))=\tfrac{(-1)^n}{2}[\operatorname{Tr}_{\rm adj}P^n-1]
$$

(`OA/overlap_toron_smooth_test_dec16.md@397427b:34-50,128-132,145-149`), θ = conjugacy angle of the physical temporal Polyakov loop $P$ (`:19-32`). Benchmark $h=\pi/3,\ H=\pi/2$ (`:200-206`): $g_h=1/289$, $a_0/2=1-\frac{H+h}{2\pi}=\frac7{12}$.

Gauge weight (`OA/gauge_weight.md@397427b:21-47`):

$$
\prod_pW_\beta(U_p),\quad W_\beta(U)=e^{\frac\beta2\operatorname{Tr}U}w(U),\quad w=f_{240}*f_{240},\quad
f_{240}(U)=\exp\!\Big[-\frac1{1-240^2(2-\operatorname{Tr}U)}\Big]_+ .
$$

Flat abelian links $e^{i\theta_\mu\sigma_3/N}$, adjoint charge $q\in\{0,\pm1\}$, overlap symbol $D^{-1}=1-i\gamma\cdot s/(R+w)$, $w=\sum(1-\cos k)-1$, $x_c=2/(c+1)$, $p_c/p_0=\prod_{q,K}(1+x^2|u|^2)$ (`clause3_normalization.md@46e6d64:32,84-88,130-131`, `OA/claude_c14_20261216/flat_terminal.py@46e6d64:4-6`).

## 1. Quadratic plaquette stiffness

$w$ central, smooth at 1 ⇒ with $\varepsilon=2-\operatorname{Tr}U$:

$$
-\log W_\beta(U)=\text{const}+\tfrac{\lambda}{2}\varepsilon+O(\varepsilon^2),\qquad
\lambda:=\beta+2\kappa_w,\qquad \kappa_w:=-\partial_\varepsilon\log w\big|_{\varepsilon=0}.
$$

Exponential chart $V=e^{iv\cdot\sigma}$, $\varepsilon\simeq|v|^2$, $F(s)=e^{-1/(1-s^2)}$:

$$
w(u)=w(0)-\frac{|u|^2}{6}\int|\nabla F|^2\ \Rightarrow\
\kappa_w=\frac{240^2}{6}\,\frac{\int_0^1F'^2s^2}{\int_0^1F^2s^2}=\frac{240^2}{6}\cdot12.30174=118096.66,\qquad
2\kappa_w=236193.3 .
$$

[N] (`consts.out`; exact SU(2) Haar quadrature at $u=2\cdot10^{-4}$: $117782.5$). [R] lower bound: $\operatorname{Hess}_{S^3}(-\log w)\ge57597$ (`OA/original_collar_one_link_connected.md@397427b:60-75`) ⇒ $2\kappa_w\ge57597$, hence

$$
\lambda\ \ge\ \lambda_{\min}:=57597\qquad(\beta\ge0).
$$

Both trajectories, $\beta_N=\frac3{\pi^2}\log N+\frac1{\pi^2}\log\log N+\beta_*$ and $\beta=4\log N/K_0$ ($g^2=K_0/\log N$, `OA/thermal_flat_determinants.md@397427b:58`), have $\beta\ll2\kappa_w$: $\lambda=2\kappa_w(1+O(\log N/10^5))$.

## 2. Exact one-loop factors at a flat connection

$\lambda_k(\theta)=\sum_\mu4\sin^2\frac{\pi k_\mu+\theta_\mu}{N}$ (charged periodic scalar symbol at momentum $(2\pi k+2\theta)/N$), $a_\mu:=N^2\sin^2(\theta_\mu/N)$, $\lambda_0=4\sum_\mu a_\mu/N^2$.

Charged gauge (4 complex components, Feynman background gauge) × charged ghosts:

$$
\prod_k\lambda_k^{-4}\cdot\prod_k\lambda_k^{2}=\lambda_0^{-2}\prod_{k\ne0}\lambda_k^{-2}
=\frac{N^4}{16(\sum a)^2}\,e^{-2H_P(\theta)}\times\text{const},
\qquad H_P(\theta):=\sum_{k\ne0}\log\frac{\lambda_k(\theta)}{\lambda_k(0)} .
$$

Collar Hessian ∝ Wilson Hessian at a flat background (central, $\varepsilon$ quadratic in fluctuations) ⇒ θ-dependence independent of λ.

Heat kernel, $S(t,\vartheta)=\sum_{k=0}^{N-1}e^{-4t\sin^2((\pi k+\vartheta)/N)}=N\sum_me^{-2t}I_{mN}(2t)\cos2m\vartheta$:

$$
H_P(\theta)=-\int_0^\infty\frac{dt}{t}\Big[\prod_\mu S(t,\theta_\mu)-S(t,0)^4-e^{-t\lambda_0(\theta)}+1\Big].
$$

Check against brute-force momentum sums, $N=8,12,16$: $|\Delta|\le6.1\cdot10^{-10}$ (`bos_check.out`). Chebyshev tensor interpolation on $[0,\pi/2]^4$, 15 vs 19 nodes: $1.4\cdot10^{-11}$ (`bos.out`). $N$-dependence $O(N^{-2})$:

| θ | $H_P$, $N=96$ | 288 | 864 | 2592 |
|---|---|---|---|---|
| $(\pi/4,0,0,0)$ | −0.1837623 | −0.1838448 | −0.1838539 | −0.1838549 |
| $(\pi/2,0,0,0)$ | −0.8506939 | −0.8508982 | −0.8509209 | −0.8509234 |
| $(\pi/2)^4$ | −1.5116729 | −1.5123550 | −1.5124307 | −1.5124391 |

Uniform-in-$N$ convergence to the ζ-determinant: `OA/thermal_flat_continuum_coefficient.md@397427b:48-55` [R, constant not explicit].

Charged gluino. Pfaffian per charged momentum $A^2$, $A=\frac{R+w}{2R}$; $|\det_{\rm spin}D|=A^2$, two charged colours equal (`OA/thermal_flat_determinants.md@397427b:42-48`):

$$
L_A(\theta)=\sum_{p\in\Lambda_{\rm AP}}2\log A\big(p+\tfrac{2\theta}N\big),\qquad
L_T(\theta)=\sum_{K}2\log\big(1+x^2|u(K+\tfrac{2\theta}N)|^2\big),\qquad
\log\frac{p_c}{p_0}\Big|_{\rm charged}=L_T .
$$

Exact lattice sums, $c=3$, $N=96$ (`topF.out`):

| θ | $L_A-L_A(0)$ | $L_T-L_T(0)$ | $(L_A+L_T)-(\cdot)(0)$ |
|---|---|---|---|
| $(\pi/4,0,0,0)$ | −1.439014075 | +1.439014077 | $+1.5\cdot10^{-9}$ |
| $(\pi/2-0.01,0,0,0)$ | −18.526348598 | +18.526348595 | $-3.1\cdot10^{-9}$ |
| $(\pi/2-0.1,0,0,0)$ | −9.321565036 | +9.321565047 | $+1.1\cdot10^{-8}$ |
| $(0,\pi/2,0,0)$ | +0.757998977 | −0.757998979 | $-2.0\cdot10^{-9}$ |
| $(\pi/3,0.2,0.7,1.3)$ | +0.426617121 | −0.426617117 | $+3.8\cdot10^{-9}$ |
| $(\pi/2-0.01,(\pi/2)^3)$ | +1.169283284 | −1.169283292 | $-7.9\cdot10^{-9}$ |

$$
\boxed{\ |\operatorname{Pf}(CL_c)|_{\rm charged}(\theta)=\text{const}\cdot(1+\epsilon(\theta)),\quad|\epsilon|\le10^{-8}\ \ (c=3)\ }
$$

[N]. Mechanism [H, sketch]: per alias class $G(K')=\sum_m2\log A(\kappa_m)+2\log(1+x^2|u(K')|^2)$, $\kappa_m=K'+2\pi m/c$; at $\kappa_0\to0$: $(R+w)|u|^2=(R-w)+2s\cdot r+(R+w)|r|^2$, so $A\,(1+x^2|u|^2)\to x^2>0$: $G$ is real-analytic and $(2\pi/c)$-periodic; Poisson in $K'$ leaves only Fourier modes of order 32 per coarse period ⇒ θ-dependence $O(e^{-\eta N})$, $\eta>0$. The massless factor alone: $L_A$ vanishes like $d(2\theta+\tau)^4$ at the 16 resonant points (`OA/thermal_flat_determinants.md@397427b:50`); $L_A-2[\log\lambda_{k^*}+H_A]=O(10^{-3})$ at $N=96$ (overlap correction, `:29-36`).

Consequence: the reference law of the **top law** has bosonic flat weight only; the supersymmetric cancellation of the massless Pfaffian is absent at flat connections.

## 3. Constant-mode quartic and the corrected ν

Constant links $U_\mu=e^{iX_\mu\cdot\sigma/N}$, $X_\mu=\theta_\mu n_\mu$, $\theta_\mu=|X_\mu|\in[0,\pi/2]$ (fundamental cell: reflections $\theta_\mu\to-\theta_\mu$ and centre $\theta_\mu\to\theta_\mu+\pi$ are exact symmetries of $H_P$, $L_A$, $L_T$; $f$ invariant). Exact SU(2) identity (`consts.out` (b), $8.9\cdot10^{-16}$):

$$
\tfrac12\operatorname{Tr}(U_\mu U_\nu U_\mu^{-1}U_\nu^{-1})=1-2\sin^2\tfrac{\theta_\mu}N\sin^2\tfrac{\theta_\nu}N|n_\mu\times n_\nu|^2
\ \Rightarrow\
N^4\sum_{\mu<\nu}\tfrac\lambda2\varepsilon_{\mu\nu}=2\lambda\sum_{\mu<\nu}a_\mu a_\nu|n_\mu\times n_\nu|^2 .
$$

Haar in the exponential chart: $\prod_\mu N^2\sin^2(\theta_\mu/N)\,d\theta_\mu\,dn_\mu$. Temporal holonomy $U_0^N=e^{iX_0\cdot\sigma}$ ⇒ $\theta_P=|X_0|=\theta_0$ exactly.

**Definition.** On $(\theta,n)\in[0,\tfrac\pi2]^4\times(S^2)^4$:

$$
\boxed{\;
d\tilde\nu_{\beta,N}=\frac1{Z_{\beta,N}}\prod_\mu\Big[a_\mu\,d\theta_\mu\frac{dn_\mu}{4\pi}\Big]
\exp\Big(-2\lambda\sum_{\mu<\nu}a_\mu a_\nu|n_\mu\times n_\nu|^2\Big)\,e^{-2H_P(\theta)}\,\frac{F_N(\theta)}{F_N(0)},\qquad
\nu_{\beta,N}=\text{law of }\theta_0,\;}
$$

$a_\mu=N^2\sin^2(\theta_\mu/N)$, $\lambda=\beta+2\kappa_w$, $F_N=e^{L_A+L_T}$ (top law; $=$ const by §2) or $e^{L_A}$ (massless variant). Extended to $\theta_P\in[0,\pi]$ by $\theta_P\mapsto\pi-\theta_P$.

θ-marginal: $J_\lambda(\theta)=\prod_\mu a_\mu\cdot I_\lambda(a)$, $I_\lambda=\int\prod\frac{dn_\mu}{4\pi}e^{-2\lambda\sum a_\mu a_\nu|n_\mu\times n_\nu|^2}$.

Gaussian (one-loop) regime $\lambda a_\mu a_\nu\gg1$: $n_\mu=\pm n_0+\epsilon_\mu$ ($2^3$ sign sectors), weighted Laplacian on $K_4$ with weights $2\lambda a_\mu a_\nu$; Kirchhoff with product weights $\sum_T\prod_{e\in T}a_ia_j=\prod a_i(\sum a_i)^{2}$:

$$
I_\lambda\simeq\frac{2^3\pi^3}{(4\pi)^3(2\lambda)^3\prod a(\sum a)^2}\ \Rightarrow\
64\lambda^3J_\lambda\simeq j(\theta):=\Big(\sum_\mu a_\mu\Big)^{-2}=\frac{16}{N^4\lambda_0(\theta)^2},
$$

i.e. the one-loop $\lambda_0^{-2}$ of §2 (6 transverse charged modes $\lambda_0^{-3}$, orbit Jacobian $\lambda_0^{+1}$, 4 neutral moduli). Near a central point $j\simeq|\theta-\theta_c|^{-4}$ and

$$
\int_{|\theta|<r}j\,d^4\theta\Big|_{\text{orthant}}=\frac{2\pi^2}{16}\int_0^r\frac{d\rho}{\rho}=\infty
\qquad(\text{clause3 §6, `clause3\_normalization.md@46e6d64:211-216`, confirmed}).
$$

Exact constant-mode integral. $Z=\lambda^{1/4}X\in\mathbb R^{3\times4}$, $\sum_{\mu<\nu}|Z_\mu\times Z_\nu|^2=e_2(ZZ^T)$, singular-value measure (`OA/holonomy_tube_terminal_hierarchy.md@397427b:27-32`) with constant fixed by Selberg ($\int_{x>y>z>0}\Delta\,e^{-\sum x}=\frac14$, `consts.out` (c)):

$$
d^{12}Z=4\pi^6(x-y)(x-z)(y-z)\,dx\,dy\,dz\ (\text{ordered})\times\text{frames},\qquad
|Ze_0|^2=xv_1^2+yv_2^2+zv_3^2,\ (v_i^2)\sim\mathrm{Dir}(\tfrac12^{\,4}),
$$

$$
M_Z(R):=\int_{|Z|<R}e^{-2e_2(ZZ^T)}d^{12}Z=\frac{\pi^6}2\log R+B_Z+o(1),\qquad B_Z=-161.4344,
$$

[N] (`consts.out`: $B_Z(R)=-161.4560,-161.4303,-161.4341,-161.4344$ at $R=8,16,32,64$). Tail coefficient $\frac{\pi^6}{2}=4\pi^6\cdot\frac1{16}\cdot2$ ($\int_{0<w<v}(v-w)e^{-2(v+w)}=\frac1{16}$) matches $(4\pi)^4\cdot\frac{2\pi^2}{16}\cdot\frac1{64}$ of the Gaussian $j$. Same $\lambda^{-3}\log\lambda$ as `OA/holonomy_tube_terminal_hierarchy.md@397427b:21-25`.

**Integrability [R].** $J_\lambda\le\prod a_\mu\le(\pi/2)^8$, $e^{-2H_P}$ continuous on the compact cell ⇒ $Z_{\beta,N}<\infty$ for every $\lambda>0$; ν is a probability. The $|\theta-\theta_c|^{-4}$ is the large-$\lambda|\theta|^4$ asymptotics only; the cut-off is at $|\theta-\theta_c|\sim\lambda^{-1/4}=0.0454$.

**Normalization** (one loop + exact corner; smooth cut-off $\chi(\lambda^{1/4}|\theta|)$, $\chi=1$ on $[0,4]$, $0$ on $[8,\infty)$):

$$
64\lambda^3Z_{\beta,N}=\tilde Z
=\int_{[0,\frac\pi2]^4}j\,(B-\chi)\,d^4\theta+\frac{1}{4\pi^4}\int e^{-2e_2}\chi\,d^{12}Z
=\frac{\pi^2}{32}\log\lambda+z_N,\qquad B=e^{-2H_P}F_N/F_N(0),
$$

$z_{96}=3.02961$, $z_{2592}=3.03170$ (top; `final_checks.out` (iv)); slope check $\Delta\tilde Z/\Delta\log\lambda=0.30842$ for $\lambda=10^7\to10^{10}$ ($\pi^2/32=0.30843$).

$$
E_\nu f=1-\frac{Y_N}{\frac{\pi^2}{32}\log\lambda+z_N},\qquad Y_N=\int(1-f)\,j\,B=1.0804\ (N=96),\ 1.0812\ (N=2592).
$$

## 4. Bounds on $p=\inf_NE_\nu f$

Star bounds [R]. Sine distance between lines is a metric ($\sin(\alpha+\beta)\le\sin\alpha+\sin\beta$, $\alpha,\beta\in[0,\frac\pi2]$) ⇒ $|n_\mu\times n_\nu|^2\le2|n_\mu\times n_r|^2+2|n_\nu\times n_r|^2$; dropping edges increases $I$. With $r=\arg\max a$, $A_\mu=a_r+2\sum_{\nu\ne r,\mu}a_\nu$, $g(s)=\int_0^1e^{-s(1-t^2)}dt$, $\phi(s)=sg(s)=\sqrt sD(\sqrt s)\in[\frac{1-e^{-2s}}2,\,0.642375]$:

$$
\prod_{\mu\ne r}g(2\lambda a_\mu A_\mu)\ \le\ I_\lambda\ \le\ \prod_{\mu\ne r}g(2\lambda a_ra_\mu),
$$

$$
\lambda^3J_\lambda\ \ge\ a_r\prod_{\mu\ne r}\frac{1-e^{-4\lambda_{\min}a_\mu A_\mu}}{4A_\mu},\qquad
\lambda^3J_\lambda\ \le\ a_r\prod_{\mu\ne r}\frac{\phi^*(2\lambda_{\min}a_ra_\mu)}{2a_r},\quad \phi^*(s_0)=\sup_{s\ge s_0}\phi(s),
$$

uniformly in $\lambda\ge\lambda_{\min}$. $E_\nu f=\frac{X}{X+Y}$ is increasing in $X=\int fJB$, decreasing in $Y=\int(1-f)JB$ ⇒

$$
E_\nu f\ \ge\ p_{\rm rig}(N):=\frac{X_{\rm low}}{X_{\rm low}+Y^*_{\rm up}}\qquad\forall\,\lambda\ge57597 .
$$

Values (`analyze_nu.out`, `integ2_test.out`: grid refinement changes $p_{\rm rig}$ by $8\cdot10^{-5}$, $E_\nu f$ by $<10^{-6}$):

| $N$ | $E_\nu f$ top [N, one loop+exact corner] | $\nu(\mathcal E_H)$ | $\nu(\Delta<h)$ | $\nu(\lvert X\rvert<8\lambda^{-1/4})$ | $p_{\rm rig}$ top [R+N] | $E_\nu f$ massless | $p_{\rm rig}$ massless |
|---|---|---|---|---|---|---|---|
| 96 | 0.842180 | 0.801604 | 0.120528 | 0.6064 | 0.3173 | 0.854932 | 0.2991 |
| 288 | 0.842121 | 0.801535 | 0.120575 | 0.6063 | 0.3172 | 0.854879 | 0.2990 |
| 864 | 0.842114 | 0.801527 | 0.120580 | 0.6063 | 0.3172 | 0.854873 | 0.2990 |
| 2592 | 0.842114 | 0.801526 | 0.120581 | 0.6063 | 0.3172 | 0.854872 | 0.2990 |

($\lambda=2\kappa_w$.) λ-dependence ($N=96$, top): $\lambda=57597,\ 2.36\cdot10^5,\ 10^7,\ 10^{10}$: $E_\nu f=0.831464,\ 0.842180,\ 0.864968,\ 0.893363$; $1-E_\nu f\sim1/\log\lambda$ (§3 formula). Haar comparison: $E_{\rm Haar}f=0.27937$ ($\ge\frac12-\frac1\pi$, `OA/overlap_toron_smooth_test_dec16.md@397427b:203-206`). Small λ, star bounds at fixed λ ($N=96$): $\lambda=1,10,10^2,10^3,10^4$: $\ge0.0595,0.1295,0.1961,0.2484,0.2904$ (`final_checks.out` (i)).

Gaussian evaluation error: layers $\theta_\mu\lesssim(\lambda\sum a)^{-1/2}\approx2\cdot10^{-3}$ where $2\phi(s)\ne1$; relative effect $O(\lambda^{-1/2})\lesssim2\cdot10^{-3}$ [estimate, not bounded].

Both trajectories: $\lambda\in[2\kappa_w,2\kappa_w+O(\log N)]$, $E_\nu f$ increasing in λ (formula §3), decreasing in $N$ to its limit:

$$
\boxed{\;p=\inf_NE_{\nu_{\beta,N}}f=0.84211\ \ [\text{N; one loop + exact quartic}],\qquad
p\ \ge\ 0.3172\ \ [\text{R inequalities, N evaluation}, N=96\cdot3^{i},\ i\le3]\;}
$$

for $\beta_N=\frac3{\pi^2}\log N+\frac1{\pi^2}\log\log N+\beta_*$ and for $\beta=4\log N/K_0$ alike ($\beta\ge0$ is all that enters). $i\ge4$: $N$-variation $<10^{-7}$ between $N=864$ and $2592$; uniformity for all $i$ rests on `OA/thermal_flat_continuum_coefficient.md@397427b:48-55` (non-explicit constant).

[H] One-loop running of the constant-mode quartic (gauge+ghost $-\frac{11}{3\pi^2}\log N$; gluino $+\frac{2}{3\pi^2}\log N$ massless, cf. $c(H)$ in `OA/noncommuting_radial_source_normalization.md@397427b:14-24` and $\lambda=\beta+\frac{2}{3\pi^2}\log N$ in `OA/holonomy_tube_terminal_hierarchy.md@397427b:12-15`; top-law gluino runs only to its terminal mass): $\lambda_{\rm eff}=\beta+2\kappa_w-\frac3{\pi^2}\log N+O(1)$. Matched trajectory: $\lambda_{\rm eff}=2\kappa_w+O(\log\log N)$. $\beta=4\log N/K_0$: $\lambda_{\rm eff}\ge57597$ unless $K_0>4\pi^2/3$ and $\log N\gtrsim1.8\cdot10^5/(\frac3{\pi^2}-\frac4{K_0})$.

Observation: the gauge weight's quadratic stiffness is $\beta+2\kappa_w\ge\beta+57597$; the running formula $\frac1{g_b^2}=\frac\beta4-\frac{3}{4\pi^2}\log b+R_b$ (`OA/overlap_toron_event_dec16.md@397427b:168,174`) then has $R_b\ni\kappa_w/2\approx5.9\cdot10^4$. Not checked against the repo's matching.

## 5. Perimeter smearing of the physical Polyakov loop

$P$ is the product of the original fine links (`OA/overlap_toron_smooth_test_dec16.md@397427b:21-24`); ν above is the law of the constant-mode angle. Neutral $k_0=0$ fluctuations (gauge invariant; $F_{0j}=-\nabla_jA_0$; weight $e^{-\frac\lambda2\sum F^2}$):

$$
\theta_P=\theta_0+\phi,\qquad \operatorname{Var}\phi=\sigma_N^2=\frac{N\,G_3^{(N)}(0)}{\lambda},\qquad
G_3^{(N)}(0)=\frac1{N^3}\sum_{k_s\ne0}\Big(\sum_j4\sin^2\tfrac{k_j}2\Big)^{-1}=0.25038\ (N=96)\to0.25273
$$

[H, one loop]. $E\cos2n\theta_P=c_n\,e^{-2n^2\sigma_N^2}$, $c_n:=E_\nu\cos2n\theta_0$. $\sigma_N=0.0101,0.0175,0.0304,0.0527$ ($N=96,\dots,2592$); $\sigma_N^2=1$ at $N\approx9.3\cdot10^5$.

Unsmeared ν against the one-loop perimeter factor alone [H]:

$$
\tfrac12\sum_{n\le47}|a_n|\,2|c_n|(1-e^{-2n^2\sigma_N^2})=0.0129,\ 0.0403,\ 0.0893,\ 0.1795\quad(N=2592,10^4,3\cdot10^4,10^5)\quad\text{vs}\quad\tfrac p8=0.1053
$$

⇒ (5a) fails for the unsmeared ν at $N\gtrsim4\cdot10^4$ on both trajectories. Corrected reference law:

$$
\boxed{\nu^\sharp_{\beta,N}:=\nu_{\beta,N}*\mathcal N_{\rm wrapped}(0,\sigma_N^2)\ \text{(angle mod }\pi\text{)},\qquad
E_{\nu^\sharp}f=\frac{a_0}2+\sum_{n\ge1}a_n(-1)^ne^{-2n^2\sigma_N^2}c_n .}
$$

One loop [N]: $E_{\nu_\sigma}f$ decreasing in σ from $0.8421$ to $a_0/2=0.58333$ ($\sigma=0.003,\dots,2$: $0.8422,0.8422,0.8420,0.8407,0.8360,0.8259,0.7759,0.6750,0.6019,0.5834$), all $N$.

Law-free [R]: $|c_n|\le1$ ⇒ $E_{\nu_\sigma}f\ge\frac{a_0}{2}-\sum_n|a_n|e^{-2n^2\sigma^2}$ ($\ge0.5766$ for $\sigma\ge1.5$). Combined with the star bounds [R+N] (`sigscan.out`): $\inf_{\sigma\ge0}\max(\text{star},\text{Fourier})=0.2373$ (at $\sigma=0.55$).

$$
\boxed{\;p^\sharp=\inf_NE_{\nu^\sharp_{\beta,N}}f=\frac{a_0}{2}=1-\frac{H+h}{2\pi}=\frac7{12}\ \ [\text{H/N; limit }N\to\infty,\ \sigma_N\to\infty],\qquad p^\sharp\ge0.2373\ \ [\text{R+N}]\;}
$$

on both trajectories ($\sigma_N\to\infty$ since $\lambda$ stays $\approx2\kappa_w$). The limit $a_0/2$ is the uniform-angle value; a non-abelian randomization would instead tend to $E_{\rm Haar}f=0.27937>0$ [H].

## 6. Condition (5a) under the corrected law

Under $\nu$, $\nu^\sharp$: $E\operatorname{Tr}_{\rm adj}P^n=1+2c_n(e^{-2n^2\sigma_N^2})$ finite and explicit ($c_n$ at $N=2592$, top, unsmeared):

| $n$ | 1 | 2 | 3 | 5 | 10 | 15 | 20 | 30 | 40 | 50 |
|---|---|---|---|---|---|---|---|---|---|---|
| $c_n$ | 0.544245 | 0.373983 | 0.290920 | 0.194555 | 0.073142 | 0.019594 | −0.004958 | −0.023351 | −0.021647 | −0.016468 |

Check: $\frac{a_0}2+\sum_{n\le60}a_n(-1)^nc_n=0.842114=E_\nu f$.

Sufficient uniform tolerance $\Delta_n\le\frac{p}{4\sum_{n\le K_0}|a_n|}$:

| $p$ used | $K_0$ | $\sum_{n\le K_0}\lvert a_n\rvert$ | tolerance |
|---|---|---|---|
| 0.842114 (ν, one loop) | 47 | 1.228935 | 0.17131 |
| 0.583333 ($\nu^\sharp$, $N\to\infty$) | 67 | 1.235046 | 0.11808 |
| 0.317227 (rigorous, ν) | 123 | 1.241722 | 0.06387 |

Status: (5a) is a statement about $E_\mu\operatorname{Tr}_{\rm adj}P^n$ under the interacting top law; not proved. Under ν (unsmeared) it is false at one loop for $N\gtrsim4\cdot10^4$ (§5) [H]. Under $\nu^\sharp$ the one-loop constant-mode, determinant and perimeter terms are matched by construction; the residual is two-loop and constant/non-constant mixing at non-commuting constant modes [H], with no uniform remainder available. (5b) as stated stays false at flat points (`clause3_normalization.md@46e6d64:150-187`); the repaired comparator $H^\sharp$ (`:189-195`) is unaffected by the choice of ν.

## 7. Status

- [R] ν, $\nu^\sharp$ are probabilities for every $\lambda>0$, $N$; the one-loop $|\theta-\theta_c|^{-4}$ is the Gaussian limit of the exact constant-mode marginal; corner mass $\frac{\pi^2}{32}\log\lambda\cdot B(0)/(64\lambda^3)$ + finite.
- [R] star bounds; monotonicity bound; law-free Fourier bound; $2\kappa_w\ge57597$ (cited).
- [N] $\kappa_w$, $H_P$, $L_A+L_T$ constancy ($\le10^{-8}$, $c=3$ only), $B_Z$, all expectations; $N\in\{96,288,864,2592\}$.
- [H] ν (or $\nu^\sharp$) approximates the holonomy law of μ; top-law gluino factor constant for all $c$; perimeter smearing; running of the quartic; any bound on $\Delta_n$.

## Replay

From this directory, `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1`, one process at a time:

```sh
python3 consts.py > consts.out              # ~4 s
python3 bos_check.py > bos_check.out        # <1 s
python3 bos.py > bos.out                    # ~20 s, writes H_N*.npz
python3 topF.py > topF.out                  # ~8 s
python3 corner.py > corner.out              # ~10 s, writes corner.npz
for N in 96 288 864 2592; do python3 run_nu.py $N > run_nu_$N.out; done   # ~25 s each, writes marg_N*.npz
python3 integ2.py > integ2_test.out         # ~45 s, grid refinement
python3 analyze_nu.py > analyze_nu.out      # <1 s
python3 final_checks.py > final_checks.out  # ~65 s
python3 sigscan.py > sigscan.out            # <1 s
```

Peak RSS ≤ 0.45 GB per run (`integ2.py`), ≤ 0.24 GB otherwise. Outputs byte-identical apart from timing fields. No interacting gauge integration.
