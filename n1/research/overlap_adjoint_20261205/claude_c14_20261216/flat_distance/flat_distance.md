# C14 clause 3, adjoint-overlap comparator route: the term T and the distance of A from a flat comparator

Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input main `397427bbd188951c91b805dde453ac65c30004ca` (after #607); PR #600 head `3e6d525615b17a13fd28109419108103334c9f1b` (branch `work/305-claude-c14-regime-finetags`). Distinct (non-Anthropic) analytic review requested.

Paths relative to `n1/`; `OA` = `research/overlap_adjoint_20261205`, `CC` = `OA/claude_c14_20261216`. `gauge_weight.md`, `uv20_exact_blocking.md` byte-identical at `397427b` and `3e6d525`.

Tags: [R] proved here or cited; [N] floating-point evaluation of an exactly defined quantity; [H] one-loop / model / extrapolation.

## 0. Imported

$$
T:=E_\mu\big[f\,1\{\|A-A_{\rm flat}(H^\sharp)\|_{\rm op}>g_h/2\}\big]\le \tfrac p4,\qquad
\Pr_\mu\{\sigma_{\min}(A)\ge g_h/2\}\ge E_\nu f-\eta_f-T
$$
(`CC/clause3_normalization.md@3e6d525:191-197,246-252`).

$$
A=(1+\alpha)(1-\alpha QL^{-1}Q^*)=(1+ixY)^{-1},\quad L=D+\alpha Q^*Q,\quad Y=Q\operatorname{Im}(D^{-1})Q^*,\quad x=\tfrac{\alpha}{1+\alpha}=\tfrac2{c+1}
$$
(`CC/clause3_normalization.md@3e6d525:69,76-86`). $Q$: tree-transported block average, $QQ^*=1$ (`uv20_exact_blocking.md@3e6d525:33-46`). Collar: $\|1-U_p\|<1/120$, $H^2\ge\frac12$, $\|H\|\le13$ on the whole support (`gauge_weight.md@3e6d525:74-94`). $g_h=\frac h{h+96\pi}$, $\sigma_{\min}(A_{\rm flat})\ge g_h$ on $\mathcal E_h$ (`OA/overlap_toron_localized_event_dec16.md@397427b:42-59`). $\theta_P$ = angle of the physical Polyakov loop at the base point (`OA/overlap_toron_smooth_test_dec16.md@397427b:19-32`). $\lambda=\beta+2\kappa_w$, $2\kappa_w=236193.3$ [N], $\lambda\ge57597$ [R]; $\sigma_N^2=NG_3^{(N)}(0)/\lambda$ [H]; $p^\sharp=7/12$ (`CC/reference_law/reference_law.md@3e6d525:38-56,233-240,251-260`). Review heuristic (`CC/review_codex_601_607/review.md@3e6d525:183`). Sup-type small-field statements fail under $\mu_\beta$ (`CC/gaussian_domination_gauge.md@3e6d525:198-202`).

Flat symbol (`CC/clause3_normalization.md@3e6d525:125-138`): block $(q,K)$, aliases $\kappa_m$, $b_m=B(\kappa_m)$, $d_m^2=\frac{R+w}{2R}$ (eigenvalue of $D^*D$), $u_K=\sum_m|b_m|^2\frac{s}{R+w}$.

## 1. Exact deterministic inequality

**(1.1)** [R]. $L^{-1}-L'^{-1}=-L^{-1}(L-L')L'^{-1}$, $L-L'=D-D'$ (same $Q$):

$$
A-A'=(1+\alpha)\alpha\,QL^{-1}(D-D')L'^{-1}Q^*=-ix\,A(Y-Y')A' .
$$

Second form: $QL^{-1}=(1+\alpha)^{-1}AQD^{-1}$, $L'^{-1}Q^*=(1+\alpha)^{-1}D'^{-1}Q^*A'$, $Q(D'^{-1}-D^{-1})Q^*=X'-X=-i(Y-Y')$. Check `s3_check.out`: $1.1\cdot10^{-15}$.

**(1.2)** [R]. $V=2D-1$ unitary $\Rightarrow\operatorname{Re}D=\frac{2+V+V^*}4=D^*D$, $\operatorname{Re}L=D^*D+\alpha Q^*Q=:\Gamma\ge\gamma$. For $L^*w=Q^*u$:

$$
\|Dw\|^2+\alpha\|Qw\|^2=\operatorname{Re}\langle Qw,u\rangle\le\|Qw\|\|u\|
\Rightarrow \alpha\|Qw\|\le\|u\|,\quad \gamma\|w\|^2\le\|u\|^2/\alpha ,
$$

$$
\|QL^{-1}\|=\|L^{-*}Q^*\|\le(\alpha\gamma)^{-1/2},\qquad \|L^{-1}Q^*\|\le(\alpha\gamma)^{-1/2},\qquad \|L^{-1}\|\le\gamma^{-1}.
$$

**(1.3) Gauge form** [R]. $D(U^g)=GDG^{-1}$, $Q(U^g)=G_cQ(U)G^{-1}$, $G_c=g|_{\rm roots}$ $\Rightarrow A(U^g)=G_cA(U)G_c^{-1}$. Tree gauge $g_{\rm tr}$ (tree links $\to1$, $g_{\rm tr}|_{\rm roots}=1$): $Q(U^{g_{\rm tr}})=Q_0$ (plain average), $A(U)=A_{Q_0}(U^{g_{\rm tr}})$. Frame-free bound (Weyl, singular values 1-Lipschitz):

$$
\inf_{G_c}\|A-G_cA^\sharp G_c^*\|_{\rm op}\ \ge\ \max_i|\sigma_i^\uparrow(A)-\sigma_i^\uparrow(A^\sharp)|\ \ge\ |\sigma_{\min}(A)-\sigma_{\min}(A^\sharp)| ,\qquad A^\sharp:=A_{\rm flat}(H^\sharp).
$$

**(1.4) Lipschitz** [R]. $\operatorname{sgn}H=\frac1\pi\int_{\mathbb R}(H-it)^{-1}dt$; $|H|,|H^\sharp|\ge2^{-1/2}$ (collar; flat):

$$
\|\operatorname{sgn}H-\operatorname{sgn}H^\sharp\|\le\frac1\pi\|H-H^\sharp\|\int\frac{dt}{\frac12+t^2}=\sqrt2\,\|H-H^\sharp\| .
$$

Hopping: $\|P^-_\mu X+P^+_\mu Y\|\le(\|X\|^2+\|Y\|^2)^{1/2}$ ($P^\pm_\mu=\frac{1\pm\gamma_\mu}2$, orthogonal ranges), forward/backward link differences of norm $\le\varepsilon_\infty$:

$$
\varepsilon_\infty:=\max_\ell\|\operatorname{Ad}U^{g_{\rm tr}}_\ell-\operatorname{Ad}(H^\sharp)^{g'_{\rm tr}}_\ell\|,\qquad
\|H-H^\sharp\|\le4\sqrt2\,\varepsilon_\infty,\qquad
\|\Delta\|:=\|D-D^\sharp\|=\tfrac12\|\operatorname{sgn}H-\operatorname{sgn}H^\sharp\|\le4\varepsilon_\infty .
$$

**(1.5) Expansion** [R]. $L=L^\sharp+\Delta$, $\operatorname{Re}L\ge\gamma^\sharp-\|\Delta\|$, $\|L^{-1}\|\le(\gamma^\sharp-\|\Delta\|)^{-1}$; $L^{-1}=L^{\sharp-1}-L^{\sharp-1}\Delta L^{-1}$:

$$
A-A^\sharp=\mathcal C(\Delta)+\mathcal R,\qquad
\mathcal C(\Delta):=(1+\alpha)\alpha\,QL^{\sharp-1}\Delta L^{\sharp-1}Q^*,\qquad
\mathcal R:=-(1+\alpha)\alpha\,QL^{\sharp-1}\Delta L^{-1}\Delta L^{\sharp-1}Q^* ,
$$

$$
\kappa^\sharp:=(1+\alpha)\alpha\|QL^{\sharp-1}\|\|L^{\sharp-1}Q^*\|=x\max_K\frac{S_K}{1+x^2|u_K|^2},\quad S_K=\sum_m\frac{|b_m|^2}{d_m^2},\quad
\gamma^\sharp=\min_K\lambda_{\min}\big(\operatorname{diag}(d_m^2)+\alpha\,bb^*\big),
$$

$$
\boxed{\ \|A-A^\sharp\|_{\rm op}\ \le\ \|\mathcal C(\Delta)\|_{\rm op}+\frac{\kappa^\sharp\|\Delta\|^2}{\gamma^\sharp-\|\Delta\|}\ \le\ \frac{\kappa^\sharp\gamma^\sharp\,\|\Delta\|}{\gamma^\sharp-\|\Delta\|},\qquad \|\Delta\|\le4\varepsilon_\infty<\gamma^\sharp .\ }
$$

Flat block formula for $\kappa^\sharp$: $QL^{\sharp-1}=(1+\alpha)^{-1}A^\sharp QD^{\sharp-1}$, $QD^{-1}D^{-*}Q^*|_K=S_K$, $\|A^\sharp_K\|^2=(1+x^2|u_K|^2)^{-1}$; $\kappa^\sharp\le(1+\alpha)/\gamma^\sharp$ by (1.2).

Constants (`s4_det.out`, [N], block subsets: $\kappa^\sharp\ge$, $\gamma^\sharp\le$; $\theta_0\in\{0,\pi/3\}$ identical to 3 digits):

| $c$ | $\kappa^\sharp\ge$ | $1/x$ | $\gamma^\sharp\le$ | $c^2\gamma^\sharp$ | $g_{\pi/3}/(8\kappa^\sharp)$ |
|---|---|---|---|---|---|
| 3 | 2.000 | 2 | $2.50\cdot10^{-1}$ | 2.25 | $2.2\cdot10^{-4}$ |
| 9 | 5.53 | 5 | $3.02\cdot10^{-2}$ | 2.44 | $7.8\cdot10^{-5}$ |
| 27 | 17.4 | 14 | $3.38\cdot10^{-3}$ | 2.47 | $2.5\cdot10^{-5}$ |

Sup-norm sufficient condition for $1\{\cdot\}=0$: $\varepsilon_\infty\le g_h\gamma^\sharp/(8\kappa^\sharp\gamma^\sharp+2g_h)\approx g_h/(8\kappa^\sharp)\approx 0.2\,g_h/c$. One-loop link size $(4\cdot\frac34 G_4(0)/\lambda)^{1/2}=(0.4647/\lambda)^{1/2}=1.4\cdot10^{-3}$ per link (Landau, adjoint charge; $G_4(0)=0.15490$ at $N=64$, inline sum), tree-gauge path phases rms $\simeq1.1\sqrt c\,\lambda^{-1/2}$, sup $3.9$–$21\,\lambda^{-1/2}$ (`s3b_omega.out`); with (H̄0)-type failure of sup statements: the sup-norm route gives no bound on $T$ for any $N$.

The controlling quantity is $\mathcal C(\Delta)$: compression of $\Delta$ onto the mode functions $\Phi_v=L^{\sharp-1}Q^*v$ ($4n_c$-dimensional range, alias tails $\propto b_m D^{-1}(\kappa_m)$), first order exact. Neither $\sup|\Delta|$ (local) nor a projection onto low momenta (global) alone.

## 2. Flat comparator: exact data

$\sigma_{\min}(A_{\rm flat}(\theta_0,0,0,0))$, `s1_flat.out` [N]:

$$
\sigma_{\min}=\frac{(c+1)\,\Delta(\theta_0)}{128\,c}\,(1+O(10^{-3})),\qquad \frac{d\sigma_{\min}}{d\theta_0}=-\frac{c+1}{64c}=-0.02085,\ -0.01738,\ -0.01623\quad(c=3,9,27).
$$

$\tau_h:=\min_{\mathcal E_h}\sigma_{\min}(A_{\rm flat})$ at $\theta_0=\frac{\pi-h}2$, spatial angles $0$ (nonzero spatial angles increase it: $(0.5,0,0)\to1.51\cdot10^{-2}$, $(\pi/2)^3\to5.78\cdot10^{-2}$ at $c=3$):

| $h$ | $g_h$ | $\tau_h$, $c=3$ | $c=9$ | $c=27$ |
|---|---|---|---|---|
| $\pi/3$ | $3.460\cdot10^{-3}$ | $1.0909\cdot10^{-2}$ | $9.091\cdot10^{-3}$ | $8.485\cdot10^{-3}$ |
| $\pi/2$ | $5.181\cdot10^{-3}$ | $1.6364\cdot10^{-2}$ | $1.3637\cdot10^{-2}$ | $1.2728\cdot10^{-2}$ |

Temporal mismatch $\delta$: frame-free lower bound $|\sigma_{\min}(\theta_0+\delta)-\sigma_{\min}(\theta_0)|=\frac{c+1}{64c}|\delta|$ ($\delta\le0.5$); common Cartan frame, max over blocks ($c=3$): $\|A_{\rm flat}(\theta_0)-A_{\rm flat}(\theta_0+\delta)\|_{\rm op}=0.0467\,|\delta|$ (block $K_0=33\pi/N$, $K_s=0$).

## 3. Base-point Polyakov angle

**(3.1)** Op-norm cost of $\sigma_P=0.01$ at $N=96$: $\ge2.1\cdot10^{-4}$, $\le4.7\cdot10^{-4}$ $<g_h/2$. The HS heuristic of `review.md:183` does not transfer to the op-norm event at $N=96$.

**(3.2) Exact static model** (`s2_static.py`, [N]): links $U_0(x)=e^{i(\theta_0+\phi(x_1))\sigma_3/N}$, spatial $=1$; exact overlap, exact $Q$, exact $A$ on the lowest block $(K_0,K_2=K_3=0)$; $\phi$ i.i.d. $N(0,s^2)$; $b=\phi(x_b)$, $m=\overline\phi$:

| $c$ | $s$ | $\|A-A_{\rm flat}(\theta_0+b)\|$ | $\|A-A_{\rm flat}(\theta_0+m)\|$ | $\lvert\sigma_{\min}(A)-\sigma_{\min}(A_{\rm flat}(\theta_0+b))\rvert$ | $\lvert\sigma_{\min}(A)-\sigma_{\min}(A_{\rm flat}(\theta_0+m))\rvert$ |
|---|---|---|---|---|---|
| 3 | 0.05 | $3.17\cdot10^{-3}$ | $1.90\cdot10^{-3}$ | $2.09\cdot10^{-3}$ ($b-m=-0.1005$) | $4.2\cdot10^{-7}$ |
| 3 | 0.30 | $1.37\cdot10^{-2}$ | $1.08\cdot10^{-2}$ | $4.14\cdot10^{-3}$ ($-0.198$) | $1.1\cdot10^{-5}$ |
| 9 | 0.30 | $1.33\cdot10^{-2}$ | $1.14\cdot10^{-2}$ | $5.34\cdot10^{-3}$ ($+0.308$) | $8.0\cdot10^{-6}$ |

(all 20 samples in `s2_static_c3.out`, `s2_static_c9.out`; column 4 $=\frac{c+1}{64c}|b-m|$ to 3 digits, column 5 $\le2.4\cdot10^{-5}$.) $\sigma_{\min}(A)$ follows the averaged holonomy; the base-point angle carries the mismatch $\frac{c+1}{64c}|b-m|$.

**(3.3) One-loop split** (`s1b_perimeter.out`, separable lattice sums, brute check $N=24$: $10^{-10}$), $\lambda=2\kappa_w$:

$$
\operatorname{Var}\big(\phi(x_b)-\overline\phi_{\rm blk}\big)=\frac N\lambda\frac1{N^3}\sum_{p\ne0}\frac{|1-B_3(p)|^2}{\hat p^2},\qquad
\operatorname{Var}\overline\phi_{\rm blk}=\frac N\lambda\frac1{N^3}\sum_{p\ne0}\frac{|B_3(p)|^2}{\hat p^2}
$$

| $N$ | 96 | 288 | 864 | 2592 | 7776 | 23328 | 69984 |
|---|---|---|---|---|---|---|---|
| $\sigma_N$ | 0.01009 | 0.01753 | 0.03039 | 0.05265 | 0.09121 | 0.1580 | 0.2736 |
| sd$(\phi(x_b)-\overline\phi_{\rm blk})$ | 0.00919 | 0.01729 | 0.03030 | 0.05261 | 0.09119 | 0.1580 | 0.2736 |
| sd$(\overline\phi_{\rm blk})$ | 0.00461 | 0.00442 | 0.00440 | 0.00440 | 0.00440 | 0.00440 | 0.00440 |
| $q_N$ | 0 | 0 | 0.0004 | 0.0426 | 0.2420 | 0.4981 | 0.6924 |

$q_N=\Pr\{|\sigma_{\min}(A_{\rm flat}(\theta_0+\delta))-\sigma_{\min}(A_{\rm flat}(\theta_0))|>g_{\pi/3}/2\}$, $\theta_0=\pi/8$, $\delta\sim N(0,\operatorname{sd}^2)$ (`s5_T.out`).

**(3.4) Limit** [R given (H1)]. (H1): as $\sigma_N\to\infty$ the law of $\theta_P$ given $A$ tends to uniform on $[0,\pi)$. Then by (1.3)

$$
T\ \ge\ E_\mu\big[f(\theta_P)\,1\{|\sigma_{\min}(A_{\rm flat}(\theta_P))-\sigma_{\min}(A)|>g_h/2\}\big]
\ \to\ \ge\ \inf_{S\in\mathbb R}\frac1\pi\int_0^\pi f(\vartheta)\,1\{|\sigma_{\min}(A_{\rm flat}(\vartheta))-S|>g_h/2\}\,d\vartheta ,
$$

$$
=0.4472\ (c=27),\ 0.4439\ (c=81)\quad(h=\tfrac\pi3,H=\tfrac\pi2;\ \tfrac1\pi\textstyle\int f=\tfrac7{12})\ >\ \tfrac14\ \ge\ \tfrac p4 .
$$

Bound in closed form: excluded $\Delta$-window width $g_h\frac{128c}{c+1}$, $T_\infty\ge\frac7{12}-\frac{128\,g_h}{\pi}\frac{c}{c+1}\to0.4423$.

On both trajectories $\lambda\to2\kappa_w$ fixed, $\sigma_N\propto N^{1/2}$: $H^\sharp$ with $\theta_P$ gives $T\to\ge0.44>p/4$. Replacing $\theta_P$ by the block/space-averaged angle removes this term (sd $0.0044$, $N$-independent; $\sigma_{\min}$ cost $\frac{c+1}{64c}\times0.0044\le9.2\cdot10^{-5}$ per standard deviation); the #606 Fourier step then uses moments of the averaged holonomy.

## 4. One-loop size of $\mathcal C(\Delta)$

Model [H]: $U(1)$ Cartan sector, adjoint charge $+1$ (link phase $a=2v^3$), Gaussian Landau field $\operatorname{cov}(a)=4P_T/(\lambda\hat p^2)$, $p\ne0$ ($H^\sharp$ = free antiperiodic, constant mode absorbed); coarse lattice $M^4$, $N=Mc$, $x=\frac2{c+1}$; first order $\mathcal C$ via Daleckiĭ–Kreĭn ($\delta\operatorname{sgn}H=\int_0^\infty e^{-t|H_0|}(\delta H-\hat H_0\delta H\hat H_0)e^{-t|H_0|}dt$, 22-node exponential quadrature, rel. err. $2.1\cdot10^{-5}$), tree gauge (1.3). Validation `s3_check.out` ($M=2,c=2$, dense exact overlap): finite difference vs linear $4.6\cdot10^{-6}$; nonlinear remainder at $\lambda=2\kappa_w$: $0.34\%$, at $\lambda=57597$: $0.68\%$.

Frames: root = Landau frame at block roots; mean = block mean of the transport phase removed (coarse gauge rotation, allowed in $H^\sharp$); opt = least-squares coarse frame. Values $\sqrt\lambda\|\mathcal C\|_{\rm op}$ (λ-free):

| $M$ | $c$ | $N$ | root | mean | opt | D-part (no transport) | transport part | frame-free LB |
|---|---|---|---|---|---|---|---|---|
| 2 | 2 | 4 | 0.659 | 0.441 (0.37–0.56) | 0.441 | 0.201 | 0.513 | 0.047–0.098 |
| 2 | 3 | 6 | 0.919 | 0.536 (0.48–0.58) | 0.536 | 0.222 | 0.919 | 0.069–0.117 |
| 2 | 4 | 8 | 1.266 | 0.799 (0.63–1.03) | 0.797 | 0.263 | 1.485 | 0.060–0.192 |
| 2 | 6 | 12 | 1.677 | 0.840 (0.77–0.96) | 0.842 | 0.237 | 1.632 | 0.106–0.155 |
| 4 | 2 | 8 | 0.832 | 0.570 (0.55–0.58) | | | | |
| 4 | 3 | 12 | | 0.802 (0.72–0.85) | | | | |
| 4 | 4 | 16 | | 0.991 (0.96–1.02) | | | | |

(5/5/5/3 samples at $M=2$; 4/3/2 at $M=4$; Lanczos converged to 4 digits. D-part and transport part: one sample, root frame; transport part $=\|\mathcal C_{\rm root}-\mathcal C_{\rm D}\|$.)

Transport phases $\tilde\omega$ (tree path sums minus block mean, $\lambda=1$ units, `s3b_omega.out`): rms $0.90,1.39,1.82$ ($M=4$, $c=2,3,4$), $2.56,2.96,3.93$ ($M=2$, $c=6,8,12$); rms$/\sqrt c\to1.1$. $\|\mathcal C_{\rm mean}\|/{\rm rms}\,\tilde\omega=0.63,0.58,0.55$ ($M=4$).

$$
\sqrt\lambda\,\|\mathcal C\|_{\rm op}\ \approx\ 0.22\ (\text{D-part, }c\text{-independent})\ \oplus\ \kappa_M\,{\rm rms}\,\tilde\omega(c),\qquad {\rm rms}\,\tilde\omega\simeq1.1\sqrt c,\quad \kappa_4\approx0.55,\quad \kappa_4/\kappa_2\approx1.3\text{–}1.5 .
$$

Thresholds $\sqrt\lambda\times$: $g_{\pi/3}/2=0.841$, $g_{\pi/2}/2=1.259$; $\tau_{\pi/3}/2=2.65,2.21,2.06$; $\tau_{\pi/2}/2=3.98,3.31,3.09$ ($c=3,9,27$), $\lambda=2\kappa_w$ (at $\lambda=57597$ multiply thresholds by $0.494$).

Frame-free lower bound $\le0.19/\sqrt\lambda$: $\sigma_{\min}(A)$ moves by $\le0.19/\sqrt\lambda\approx4\cdot10^{-4}$; the op-norm distance is $5$–$10\times$ larger and not reduced by the coarse frame (opt = mean).

## 5. T along the trajectory

$$
T\ \ge\ \max\Big(E_\mu\big[f(\theta_P)1\{\tfrac{c+1}{64c}|\theta_P-\theta_{\rm eff}|>\tfrac{g_h}2+r\}\big],\ E_\mu\big[f\,1\{\|\mathcal C(\Delta)\|>\tfrac{g_h}2+\|\mathcal R\|\}\big]\Big),
$$

$r=|\sigma_{\min}(A)-\sigma_{\min}(A_{\rm flat}(\theta_{\rm eff}))|$ ($\le2.4\cdot10^{-5}$ in §3.2).

- Polyakov term: $\to\ge0.44>p/4$ for $N\to\infty$; $q_N\ge0.04$ at $N=2592$, $0.24$ at $7776$ [H1 + one loop].
- Transport term: $\sqrt\lambda\|\mathcal C\|\gtrsim0.6\sqrt{c}\to\infty$ at fixed $\lambda\approx2\kappa_w$ [H]; exceeds $\sqrt\lambda g_{\pi/3}/2=0.841$ at $M=4$, $c\ge4$ already ($0.99$), at $c=3$ equals $0.80$ with $M=4\to32$ still to grow; exceeds $\sqrt\lambda\tau_{\pi/3}/2\approx2.1$ for $c\gtrsim12$ by the $M=4$ coefficient.

Obstruction (exact form): $A(U)=A_{Q_0}(U^{g_{\rm tr}})$; the tree transports of $Q$ (`uv20_exact_blocking.md:33-46`) carry within-block Wilson-line phases $\tilde\omega$ with one-loop variance $\propto$ path length$/\lambda$ (perimeter self-energy); $\mathcal C$ contains $(1+\alpha)\alpha[\delta Q\,L^{\sharp-1}Q^*+QL^{\sharp-1}\delta Q^*-\alpha QL^{\sharp-1}(\delta Q^*Q+Q^*\delta Q)L^{\sharp-1}Q^*]$, $\delta Q=Q_0(i\tilde\omega\,\cdot)$, of size $\kappa_M{\rm rms}\,\tilde\omega$, invisible to every flat comparator and every coarse frame. Same mechanism as §3 ($\sigma_N^2\propto N/\lambda$): UV Wilson-line noise at fixed $\lambda$.

Status:
- [R] (1.1)–(1.5), boxed inequality, frame-free bound, $\kappa^\sharp$ formula; (3.4) given (H1).
- [N] $\kappa^\sharp,\gamma^\sharp$ (subsets), $\tau_h$, slopes, static model, perimeter sums, $q_N$, $T_\infty$ bound, all §4 values.
- [H] (H1); one-loop Gaussian law for $\mu$ (top law, Landau, $p\ne0$); $U(1)$ Cartan sector for $SU(2)$ adjoint; $M=2,4$, $c\le6$ extrapolated to $M=32$, $c=3^i$; direction-ordered tree for $Q_c$ (composite $3^i$ tree not implemented).
- Not proved: $T\le p/4$ for any $N$. One-loop evidence: $T\le p/4$ fails along both trajectories ($\lambda\to2\kappa_w$ fixed, $c\to\infty$), by either term; with $\theta_P$ replaced by the averaged angle the transport term remains. No statement on G1 itself: frame-free movement of $\sigma_{\min}$ $\le0.19/\sqrt\lambda$.

## Replay

From this directory, `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1`, one process at a time (`s1_flat_lib.py` = function part of `s1_flat.py`):

```sh
python3 s1_flat.py > s1_flat.out                 # 42 s
python3 s1b_perimeter.py > s1b_perimeter.out     # 1 s
python3 s2_static.py 3 > s2_static_c3.out        # 7 s
python3 s2_static.py 9 > s2_static_c9.out        # 103 s
python3 s3_check.py > s3_check.out               # 5 s
for c in 2 3 4; do python3 s3_run.py 2 $c 5 $c > s3_M2_c$c.out; done                      # 13/41/98 s
for s in 61 62 63; do python3 s3_run.py 2 6 1 $s 24 mean > s3_M2_c6_s$s.out; done         # 42 s each
python3 s3_run.py 4 2 4 42 24 root,mean > s3_M4_c2.out                                     # 61 s
for s in 431 432 433; do python3 s3_run.py 4 3 1 $s 24 mean > s3_M4_c3_s$s.out; done      # 36 s each
for s in 441 442; do python3 s3_run.py 4 4 1 $s 16 mean > s3_M4_c4_s$s.out; done          # 83 s each
for c in 2 3 4; do python3 s3_run.py 2 $c 1 $c 24 root,none > s3_dec_M2_c$c.out; done
python3 s3_run.py 2 6 1 61 24 root,none > s3_dec_M2_c6.out                                 # 85 s
python3 s3b_omega.py > s3b_omega.out             # peak RSS 1.05 GB
python3 s4_det.py > s4_det.out                   # 28 s
python3 s5_T.py > s5_T.out                       # 39 s
```

Peak RSS $\le1.05$ GB (`s3b_omega.py`), $\le0.31$ GB otherwise. Outputs byte-identical apart from the bracketed timing fields. No interacting gauge integration.
