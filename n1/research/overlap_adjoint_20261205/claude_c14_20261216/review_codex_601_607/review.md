Cross-family AI review. Reviewer: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Reviewed: PRs #601,#602,#605,#606,#607 at their merge commits (list SHAs). No milestone change requested.

| PR | merge commit | file (dir `n1/research/overlap_adjoint_20261205/`) |
|---|---|---|
| #601 | `728e5544e03978ff3bf79237e1bb8055f13e04c4` | `overlap_mean_gap_dec16.md`, `check_overlap_mean_gap_dec16.py` |
| #602 | `0f28d7f32b6b09ca73ebfbbac58a418bc5c0b546` | `overlap_toron_event_dec16.md`, `check_overlap_toron_event_dec16.py` |
| #605 | `dc54614e432a3e5e52fd6bff7c129c508f4dfd9a` | `overlap_toron_localized_event_dec16.md`, `check_overlap_toron_localized_event_dec16.py` |
| #606 | `fde4ec2e5b33a5b237f713e0f84d99638f541980` | `overlap_toron_smooth_test_dec16.md`, `check_overlap_toron_smooth_test_dec16.py` |
| #607 | `397427bbd188951c91b805dde453ac65c30004ca` | `overlap_toron_perturbative_margin_dec16.md`, `check_overlap_toron_perturbative_margin_dec16.py` |

Each note has exactly one commit on `main` (its merge commit); `main` = `397427b`. Short refs below: `MG`=#601 note @728e554, `TE`=#602 @0f28d7f, `LE`=#605 @dc54614, `ST`=#606 @fde4ec2, `PM`=#607 @397427b.

Authorship: line 5 of all five notes "OpenAI Codex, 16 December 2026"; PR technical/scope reviews signed "OpenAI Codex"; commits by `lbotao399-stack`. No Claude-authored core file. No conflict.

Inputs used and checked at `397427b`: `overlap_terminal_prediction_dec16.md:41-71,177-188` ($A=(1+\alpha)(1-\alpha QL^{-1}Q^*)$, $\operatorname{Re}A=A^*A$, $Z_0/Z_c=E_c\prod_{i\le l}u_i^2$, $l=n_c/4=3\cdot32^4$); `overlap_variance_layers_dec16.md:151-164` ($(E_c\sigma_{\min}^2)^l\le Z_0/Z_c$); `uv20_exact_blocking.md:33-46` ($Q$ = transported $3^4$ average, $QQ^\dagger=1$); `gauge_weight.md:21-47`.

Tags: [R] re-derived here; [N] independent floating-point evaluation (own code, below); [H] one-loop/heuristic.

## Replay

PR scripts, each in a fresh empty directory, `python3 -I -B <path>`, single thread:

| script | sha256 (first 12) | result | time | RSS |
|---|---|---|---|---|
| `check_overlap_mean_gap_dec16.py` | `d2e7236319be` | PASS | 0.36 s | 18 MB |
| `check_overlap_toron_event_dec16.py` | `5c2e55eae024` | PASS | 0.07 s | 18 MB |
| `check_overlap_toron_localized_event_dec16.py` | `0f4a0e4ef81f` | PASS | 0.21 s | 16 MB |
| `check_overlap_toron_smooth_test_dec16.py` | `205655d552ff` | PASS | 1.52 s | 17 MB |
| `check_overlap_toron_perturbative_margin_dec16.py` | `0419353da05c` | PASS | 0.01 s | 16 MB |

Own scripts (`review605_607/mine/`, written for this review; no code from `claude_c14_20261216/` reused): `consts_fourier.py` (0.5 s), `flat_spectrum.py 3` (27 s, peak RSS 0.36 GB), `temporal_mismatch.py` (12 s + 9 s); outputs `*.out` alongside.

Flat model used in [N] (from the cited inputs): constant links $e^{i\theta_\mu\sigma_3/N}$, adjoint charge $q\in\{0,\pm1\}$, $N=32c$, coarse $K_0=(2k+1)\pi/N$, $K_j=2\pi k/N$, $k<32$, $\kappa_m=K+2\pi m/c+2q\theta/N$, $m\in\{0,..,c-1\}^4$,

$$
D^{-1}(\kappa)=1-\frac{i\gamma\cdot s}{R+w},\quad
|B(\kappa)|^2=\prod_\mu\frac{\sin^2(c\kappa_\mu/2)}{c^2\sin^2(\kappa_\mu/2)},\quad
\sum_m|B(\kappa_m)|^2=1,\quad
u=\sum_m|B|^2\frac{s}{R+w},\quad
\sigma(A)|_{(q,K)}=(1+x^2|u|^2)^{-1/2}\ (\times4),
$$

$x=\alpha/(1+\alpha)=2/(c+1)$. Check: $\sigma_{\min}(A_{\rm free})=0.032734$ at $c=3$.

---

## PR #601 — mean-gap gate

**Claim 1** (`MG:23-44`). $M=E_bA$, $v=E_b\|A-M\|_{\rm HS}^2=\operatorname{Tr}(\operatorname{Re}M-M^*M)$, $m=\sigma_{\min}(M)$, $0\le v<m^2$, $r=(v/m^2)^{1/3}$ ⇒ $\Pr\{\sigma_{\min}(A)\ge m(1-r)\}\ge1-r$, $E\sigma_{\min}^2\ge m^2(1-r)^3$.

[R]
$$
E\operatorname{Tr}(A-M)^*(A-M)=\operatorname{Tr}E A^*A-\operatorname{Tr}M^*M=\operatorname{Tr}\operatorname{Re}M-\operatorname{Tr}M^*M .
$$
$$
\sigma_{\min}(A)\ge m-\|A-M\|_{\rm op},\quad
\Pr\{\|A-M\|_{\rm op}>mr\}\le\frac{v}{m^2r^2}=r,\quad
E\sigma_{\min}^2\ge m^2(1-r)^2(1-r).
$$
Correct.

**Claim 2** (`MG:54-59`, (2)). [R] $\phi(s)=(1-s)^2(1-a/s^2)$, $a=v/m^2$: $\phi'(s)=0\iff s^3=a$, $\phi\to0$ at $s=\sqrt a,1$ ⇒ $\max=(1-a^{1/3})^3$. [N] grid maximum agrees to $10^{-9}$ for $a\in\{10^{-3},0.05,0.3,0.9\}$. Correct.

**Claim 3** (`MG:62-68`, (3)). [R] Jensen ($x\mapsto x^l$ convex) in `overlap_variance_layers_dec16.md:158-164`: $Z_0/Z_b\ge(E\sigma_{\min}^2)^l\ge[m^2(1-r)^3]^l$. Correct.

**Claim 4** (`MG:76-112`, (4)). $\sigma_{\min}(D_{\rm free})=\sin\frac{\pi}{2N}\ge\frac1N$.

[R] $d^2=(1+w/R)/2$ from $D=(R+w+i\gamma\cdot s)/(2R)$. $q=1-\cos p_0$; $w<0,\ q\le1$: $u=-w\le1-q$, $\sum\sin^2p_\mu\ge q(2-q)$ ⇒ $u/R\le1-q$ ⇒ $d^2\ge q/2$; $q\ge1$ or $w\ge0$ ⇒ $d^2\ge\frac12\ge\frac q2$. Equality at $p=(\pi/N,0,0,0)$: [N] $d=1.636173162649\cdot10^{-2}=\sin(\pi/192)$. Correct.

**Claim 5** (`MG:115-129`, (5)). $A_{\rm free}=(1+\alpha)(1+\alpha QD^{-1}Q^*)^{-1}$, $\sigma_{\min}(A_{\rm free})\ge\frac{1+\alpha}{1+\alpha N}\ge\frac1{97}$.

[R] Woodbury with $L=D+\alpha Q^*Q$; $\|Q\|\le1$;
$$
\frac{1+\alpha}{1+\alpha N}=\frac{b+1}{65b-1}\ \downarrow\ \frac1{65}>\frac1{97}\quad(b\ge3).
$$
Correct (constant not sharp; [N] true value $0.032734$ at $b=3$).

**Claim 6** (`MG:135-150`, (6),(7)). [R] $m\ge\frac1{97}-\frac1{194}=\frac1{194}$; $v\le\frac{(1/194)^2}{8}=\frac1{301088}$ ⇒ $r\le\frac12$, $m(1-r)\ge\frac1{388}$; $m^2(1-r)^3\ge\frac{1}{2\cdot388^2}=\frac1{301088}$. Correct.

**Claim 7** (`MG:155-206`, (8)–(11)). [R] $\frac{d}{d\log\mu}\frac1{g^2}=\frac{3N_c}{8\pi^2}+\frac{3N_c^2g^2}{64\pi^4}$ (NSVZ expanded), $N_c=2$: $\frac{3}{4\pi^2}+\frac{3g^2}{16\pi^4}$. Two-loop solution $\frac1{g^2}=c_0L+\frac{c_1}{c_0}\log L+O(1)$, $\frac{c_1}{c_0}=\frac1{4\pi^2}$ ⇒ $\beta=\frac3{\pi^2}\log b+\frac1{\pi^2}\log\log b+O(1)$. Threshold $\beta/\log N=3/\pi^2$: correct.

Corrections.
- (11) is a valid implication but $v\le C_2g_b^2\to0$ is not an attainable premise unless the temporal holonomy concentrates (torons; retracted by #602, `TE:8-14`). [R] for any $M$: $\|A_1-M\|_{\rm HS}^2+\|A_2-M\|_{\rm HS}^2\ge\frac12\|A_1-A_2\|_{\rm HS}^2\ge\frac12\,{\rm Mirsky}(A_1,A_2)$. [N] $c=3$: ${\rm Mirsky}(A_{\rm flat}(\theta_0,0,0,0),A_{\rm free})=0.501,\ 0.641,\ 0.786$ at $\theta_0=\pi/16,\pi/8,\pi/4$. Flat model with atoms at $\theta_0=0,\pi/16$ of mass $\ge q$ each ⇒ $v\ge q\cdot\frac12\cdot0.501>0.25\,q$ (common frame).
- (8) convention $1/g_0^2=\beta/4$ omits the collar. [R] $f(V)\neq0\Rightarrow2-\operatorname{Tr}V<240^{-2}\Rightarrow|\theta_V|<2\arcsin\frac1{480}$; $w=f*f$ ⇒ every plaquette angle $<4\arcsin\frac1{480}\approx\frac1{120}$ for all $\beta\ge0$. Hence the quadratic stiffness is $\beta+2\kappa_w$ with $\kappa_w=O(240^2)$ and the $O(1)$ in (10) / $R_b$ in (8) is of that size (value $2\kappa_w\approx2.36\cdot10^5$ from `claude_c14_20261216/reference_law/reference_law.md`; only the order $240^2$ re-derived here).

Verdict #601: **accepted with corrections** (the two items above; theorems (1)–(7) correct).

---

## PR #602 — toron-safe event

**Claim 1** (`TE:31-57`, (2)). $\Pr\{\sigma_{\min}(A)\ge\tau\}\ge\pi_0-\rho-\delta/\tau^2$, $\pi_0=\nu\{\sigma_{\min}(A_{\rm flat})\ge2\tau\}$.

[R] $\mu_H(S)\ge\pi_0-\rho$; on $S$: $\sigma_{\min}(A)\ge2\tau-\|A-A_{\rm flat}\|_{\rm op}$; Markov with $\|\cdot\|_{\rm op}\le\|\cdot\|_{\rm HS}$. Measurable nearest-point selection exists (compact moduli, Kuratowski–Ryll-Nardzewski). Correct.

**Claim 2** (`TE:59-65`, (3)). [R] $Z_0/Z_b\ge\Pr\cdot\tau^{2l}\ge[\tau^2\Pr]^l$ ($\Pr\le1$). Correct.

**Claim 3** (`TE:84-114`, (4),(5)). [R] On $[0,\pi]$: $\Delta(\theta)=\min(\pi,|\pi-2\theta|)=|\pi-2\theta|$; $\mathcal E=[0,\frac\pi4]\cup[\frac{3\pi}4,\pi]$. Commuting $SU(2)$ tuples lie in one torus ⇒ charged momenta $p_0=((2k+1)\pi\pm2\theta)/N$, $|p_0|\ge\pi/(2N)$ on $\mathcal E$, spatial shifts irrelevant to $d^2\ge q/2$. $\frac{1+\alpha}{1+2\alpha N}=\frac{b+1}{129b-1}\downarrow\frac1{129}\ge\frac1{193}$. Correct.

**Claim 4** (`TE:121-147`, (6)–(8)). [R] $\frac4\pi\int_0^{\pi/4}\sin^2=\frac12-\frac1\pi$; $\int e^{-W}d{\rm Haar}=1\Rightarrow\inf W\le0\Rightarrow e^{-\sup W}\ge e^{-\Omega}$; $386^2=148996$. [N] Haar mass $0.1816904$ vs $0.1816901$. Correct.

**Claim 5** (`TE:156-163`). "complete one-loop flat-holonomy law … finite-dimensional integral; density nonzero on open safe set ⇒ $\pi_0>0$".

[R] Constant charged modes at Cartan background $\phi$ (Feynman background gauge): gauge $\prod(|\phi|^2)^{-\frac12\cdot4\cdot2}$, ghosts $(|\phi|^2)^{+2}$; antiperiodic gluino has no charged $p_0=0$ mode near $\phi=0$:
$$
d\nu_{1\text{-loop}}\propto|\phi-\phi_c|^{-4}d^4\phi,\qquad\int_{|\phi-\phi_c|<r}|\phi-\phi_c|^{-4}d^4\phi=2\pi^2\int_0^r\frac{d\rho}{\rho}=\infty
$$
at each of the 16 centre points, all inside $\mathcal E$. Not a probability. [R] For the top law the fermion weight is $p_b=(1-x)^{n/2}\operatorname{Pf}(CL_b)$, not $\operatorname{Pf}(CD)$: at the resonant flat point the $p=0$ charged zero mode $\psi$ of $D$ has $|B(0)|=1$, $Q\psi\ne0$, so $L_b$ is invertible and $p_b>0$ while $p_0=0$.

Correction: $\nu$ must contain the constant-mode quartic, and the top-law reference weight uses $\operatorname{Pf}(CL_b)$. The text itself conditions $\pi_0>0$ on a check (`TE:159-162`), so this corrects a remark, not a theorem.

Verdict #602: **accepted with correction** (§3 reference-law remark).

---

## PR #605 — localized event

**Claim 1** (`LE:42-59`, (2)). $\sigma_{\min}(A_{\rm flat})\ge g_h=\frac h{h+96\pi}$ on $\mathcal E_h$.

[R] $|p_0|\ge h/N$ ⇒ $\sigma_{\min}(D)\ge\sin\frac h{2N}\ge\frac h{\pi N}$ ($h\le\pi$); $\sigma_{\min}(A)\ge\frac{1}{1+\alpha\pi N/h}\ge\frac h{h+96\pi}$ since $\alpha N=\frac{64b}{b-1}\le96$. [N] $g_{\pi/2}=1/193$, $g_{\pi/3}=1/289$ exactly. Correct.

**Claim 2** (`LE:63-103`, (4),(5)). [R] $\mu_H(\mathcal E_h)\ge\nu(\mathcal E_h)-\epsilon_h$; $\Pr(\mathcal E_h\cap\{\|A-A_{\rm flat}\|_{\rm op}>g_h/2\})\le4\delta_h/g_h^2$. Correct.

**Claim 3** (`LE:107-123`, (6)). [R] If $A_{\rm flat}(H)$ is $\sigma(H)$-measurable:
$$
E[\|A-A_{\rm flat}\|_{\rm HS}^2|H]=\|M(H)-A_{\rm flat}(H)\|_{\rm HS}^2+\operatorname{Tr}(E[A^*A|H]-M^*M),\quad E[A^*A|H]=\operatorname{Re}M(H).
$$
Correct under that measurability (holds for the nearest-flat $H$ in a fixed gauge; it fails if the retained frame of $A_{\rm flat}$ is taken from $U$ rather than $H$). Identification of $\operatorname{Tr}V$ with "connected four-gluino + index covariance" cited, not re-checked.

**Claim 4** (`LE:139-155`, (7)). [R] $\frac4\pi\big[\frac x2-\frac{\sin2x}4\big]_{x=(\pi-h)/2}=1-\frac{h+\sin h}\pi$. [N] four values of $h$ to $5\cdot10^{-7}$. Correct.

**Claim 5** (`LE:158-172`, (8)). Correct; any $\epsilon_h+4\delta_h/g_h^2<p_h$ suffices, the rate $\beta^{-3/50}$ is not needed for (5).

Verdict #605: **accepted** (measurability of $A_{\rm flat}(H)$ to be stated).

---

## PR #606 — Lipschitz toron test

**Claim 1** (`ST:19-32,42-92`, (1),(2),(4),(5)). Comparator $H(U)$: spatial links $=1$, temporal constant link with $N$th power $=\operatorname{diag}(e^{i\theta_P},e^{-i\theta_P})$.

[R] $\operatorname{supp}f\subset\{\Delta\ge h\}$; $\Pr\ge E_\mu[f1_{\rm succ}]\ge E_\mu f-\frac4{g_h^2}E_\mu f\|A-A_{\rm flat}\|_{\rm HS}^2\ge E_\nu f-\eta-\frac{4\delta}{g_h^2}$. Correct.

**Claim 2** (`ST:98-108`, (6)). Correct ($A_{\rm flat}(H)$ is a function of $\theta_P$ here).

**Claim 3** (`ST:119-163`, (7)–(10)). [R]
$$
a_0=\tfrac2\pi\big[\tfrac{H-h}2+\pi-H\big]=2-\tfrac{H+h}\pi,\quad
a_n=-\tfrac{2}{\pi n(H-h)}\int_h^H\sin n\phi\,d\phi=\tfrac{2(\cos nH-\cos nh)}{\pi(H-h)n^2},
$$
$\sum_{n>K}n^{-2}<1/K$; $\cos n(\pi-2\theta)=(-1)^n\cos2n\theta$, $\operatorname{Tr}_{\rm adj}P^n=1+2\cos2n\theta$; constant term cancels in $E_\mu-E_\nu$. [N] $\max_{n<400}|a_n^{\rm num}-a_n|=4.9\cdot10^{-12}$; $\sup|f-S_K|=0.151,0.0277,0.0074$ at $K=5,20,80$ (bound $0.486,0.122,0.030$); character identity on random $SU(2)$. Correct.

**Claim 4** (`ST:169-198`, (11),(12)). "matching the translated gain requires $K\ge\frac{8}{\pi(H-h)}\beta^{3/50}$"; "precise cyclic-growth version of the persistent-noncontact obstruction".

Correct for this $f$ only. (4) uses only $0\le f\le1$, $\operatorname{supp}f\subset\mathcal E_h$, $E_\nu f>0$. Gevrey-2 replacement $f_s=\psi\big(\frac{\Delta-h}{H-h}\big)$, $\psi(t)=\frac{e^{-1/t}}{e^{-1/t}+e^{-1/(1-t)}}$: same support, same plateau $\mathcal E_H$, same $a_0$; $|a_n|\le Ce^{-c\sqrt n}$ ⇒ $\sum_{n>K}|a_n|\le\varepsilon$ at $K=O(\log^2\varepsilon^{-1})$. [N] ($h=\pi/3$, $H=\pi/2$):

| $\varepsilon$ | $10^{-2}$ | $10^{-4}$ | $10^{-6}$ | $10^{-8}$ | $10^{-10}$ |
|---|---|---|---|---|---|
| $K$, $f_s$ | 30 | 86 | 186 | 323 | 503 |
| $K$, (11) | $4.9\cdot10^2$ | $4.9\cdot10^4$ | $4.9\cdot10^6$ | $4.9\cdot10^8$ | $4.9\cdot10^{10}$ |

Correction: with $f_s$, $K_\beta=O((\log\beta)^2)$; the $\beta^{3/50}$ winding range is an artifact of the Lipschitz kink, not of the moment route.

**Claim 5** (`ST:29-32`). "This makes the still-unproved bound on $\delta_{h,H}$ stronger than the nearest-flat version."

Stronger, and false at tree level. Flat point $U_\vartheta$, $\theta=(0,\vartheta,0,0)$: $\theta_P=0$, $f=1$, $A_{\rm flat}(H(U))=A_{\rm free}$; for any retained frame (unitary conjugation) Mirsky gives
$$
\|A(U_\vartheta)-A_{\rm flat}(H(U_\vartheta))\|_{\rm HS}^2\ \ge\ 4\sum_i\big(\sigma_i^\uparrow(\vartheta)-\sigma_i^\uparrow(0)\big)^2 .
$$
[N] $c=3$, full sorted lists ($3\cdot32^4$ distinct values, multiplicity 4):

| $\theta$ | Mirsky | ratio to $\frac1{16\cdot97^2}=6.64\cdot10^{-6}$ |
|---|---|---|
| $(0,10^{-3},0,0)$ | $1.250\cdot10^{-4}$ | 18.8 |
| $(0,10^{-2},0,0)$ | $5.794\cdot10^{-3}$ | 872 |
| $(0,0.1,0,0)$ | $2.062\cdot10^{-1}$ | $3.1\cdot10^4$ |
| $(\pi/8,0.1,0,0)$ | $4.715\cdot10^{-2}$ | $7.1\cdot10^3$ |

($\sigma_{\min}$ unchanged, $0.032734$: the mismatch is in the bulk spectrum.) In the same flat model the #605 errors vanish for the nearest-flat comparator. Agrees with `clause3_normalization.md` §4 at $\vartheta=10^{-3}$ ($1.25\cdot10^{-4}$); at $\vartheta=0.1$ the full-list value $0.206$ exceeds the partial-list $2.30\cdot10^{-4}$ given there.

Repair [R]: $H^\sharp$ = Cartan frame and spatial angles of the nearest commuting flat connection, temporal angle $\theta_P$. $\Delta(\theta_P)\ge h$ ⇒ $\sigma_{\min}(A_{\rm flat}(H^\sharp))\ge g_h$ (spatial angles arbitrary, Claim 1 of #605); $\eta$ depends on $\theta_P$ only; (4),(6) hold with $M(H^\sharp)=E_\mu[A|H^\sharp]$.

Further sensitivity [N]: $A_{\rm flat}(\theta_0,0,0,0)$ vs $A_{\rm flat}(\theta_0',0,0,0)$, $\theta_0=0$, $c=3$: Mirsky $1.33\cdot10^{-4},\ 6.97\cdot10^{-3},\ 3.09\cdot10^{-2}$ at $|\theta_0'-\theta_0|=10^{-3},10^{-2},3\cdot10^{-2}$. [H] Any offset of the base-point $\theta_P$ from the holonomy seen by $A$ (one-loop perimeter width $\sigma_N^2=NG_3(0)/\lambda$; $G_3(0)=0.2527$ Watson; $\sigma_{96}\approx0.010$ at $\lambda=2.36\cdot10^5$) therefore costs $\gg6.64\cdot10^{-6}$ in $\delta_{h,H}$, for either comparator.

**Claim 6** (`ST:200-206`, (13)). $f=1$ on $\mathcal E_H$, $\Pr_{\rm Haar}(\mathcal E_{\pi/2})=\frac12-\frac1\pi$, $g_{\pi/3}=\frac1{289}$. Correct.

Verdict #606: **accepted with corrections** — (i) (11)/(12) threshold specific to Lipschitz $f$; (ii) spatial-links-$=1$ comparator makes the $\delta_{h,H}$ target false at flat points with any nonzero spatial holonomy; use $H^\sharp$.

---

## PR #607 — fixed margin vs rate matching

**Claim 1** (`PM:61-92`, (4)–(6)). [R]
$$
K_0\ge\tfrac{64}{\pi(H-h)p}\Rightarrow\tfrac{8}{\pi(H-h)K_0}\le\tfrac p8;\quad
\eta_f\le\tfrac p8+\tfrac p8;\quad
\tfrac{4\delta_f}{g_h^2}\le\tfrac p4;\quad
\Pr\ge\tfrac p2;\quad
\tfrac{Z_b}{Z_0}\le\Big[\tfrac{g_h^2}4\cdot\tfrac p2\Big]^{-l}=\Big(\tfrac8{pg_h^2}\Big)^{3\cdot32^4}.
$$
Correct as a conditional statement.

**Claim 2** (`PM:88-98`). "one- and two-loop calculations with bounded remainders only need to place the finite quantities in (5) below a strict margin."

Not supported for (5b) with the inherited #606 comparator: at tree level (flat configurations) the table of #606 Claim 5 gives $\delta_f\ge18.8\cdot\frac{pg_h^2}{16}$ already at spatial angle $10^{-3}$ ($c=3$), since $\frac{pg_h^2}{16}<\frac1{16\cdot97^2}$ for all $0<h<H<\pi$, $p\le1$. Any reference law with nondegenerate spatial-holonomy marginal on $\operatorname{supp}f$ violates (5b) in the flat model. Scale [R]: by (6) of #606, (5b) ⇒ $\frac1{n_c}E_\mu f\operatorname{Tr}V\le\frac{1}{16\cdot97^2\cdot12\cdot32^4}=5.28\cdot10^{-13}$ per retained row.

**Claim 3** (`PM:25-28`, (1)). $p=\inf_NE_\nu f$ for "the complete flat-holonomy reference law". Undefined at one loop (#602 Claim 5); needs the constant-mode quartic.

**Claim 4** (`PM:102-136`, (7)–(9)). [R] $\frac12\sum|a_n|\Delta_n\le\frac{2C}{\pi(H-h)}\beta^{-r}\sum_{n\le K_\beta}n^{q-2}$:
$$
q<1:\ O(\beta^{-r});\quad q=1:\ O(\beta^{-r}\log\beta);\quad q>1:\ O(\beta^{-r+\frac3{50}(q-1)})\le O(\beta^{-3/50})\iff q\le\tfrac{50r}3 .
$$
Correct for Lipschitz $f$. Correction: with $f_s$ (#606 Claim 4), $\sum_n|a_n|n^q<\infty$ for every $q$ ⇒ $O(\beta^{-r})$, $r\ge3/50$, any polynomial $q$, $K_\beta=O((\log\beta)^2)$. (Also $\Delta_n\le6$ trivially.)

**Claim 5** (`PM:138-142`). $g_b^2=O(\beta^{-1})$ on $\beta=4\log N$: $\frac1{g_b^2}=\log N-\frac3{4\pi^2}\log\frac N{32}+R_b$; correct if $R_b$ bounded (it contains the collar constant, #601 Claim 7).

Verdict #607: **accepted with corrections** — (i) (5b) unattainable at tree level with the #606 comparator; replace by $H^\sharp$ (or by the op-norm event $E_\mu[f1\{\|A-A_{\rm flat}(H^\sharp)\|_{\rm op}>g_h/2\}]\le p/4$, which is what Markov needs); (ii) $q\le50r/3$ and $K_\beta\sim\beta^{3/50}$ are Lipschitz-cutoff artifacts; (iii) $\nu$ needs the constant-mode quartic for $p$ to be defined.
