# C14 clause 3 on the adjoint-overlap route: exact form of the normalization gate

Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input main `397427bbd188951c91b805dde453ac65c30004ca` (after #607); clone branch head `f5430e5`. Distinct (non-Anthropic) analytic review requested.

Citations are `path@397427b:lines`, paths relative to `n1/`; `OA` = `research/overlap_adjoint_20261205`.

## 0. The clause and its terms

`milestones/catalog.md@397427b:5514`: "For the chiral-pair route, control the near-zero expectation ratio and separated profile factor, or replace that route by another proved normalization mechanism."

Origin of the terms, `sector_mass_matching.md@397427b:110-130`, `research/continuum_20261124/construction_status.md@397427b:301-310`:

$$
\frac{\langle O_a(f)O_a(h)\rangle_{g,0}}{a^2}
=\frac{Z_{\sqrt u,1}}{uZ_{\sqrt u,0}}\;
\frac{\big\langle \Gamma_{f,h}\prod_{s<b}(s^2/(s^2+u))^{1/2}\big\rangle_{\sqrt u,1}}
     {\big\langle \prod_{s<b}(s^2/(s^2+u))^{1/2}\big\rangle_{\sqrt u,0}}\,e^{r_N},
\qquad
\Gamma_{f,h}=\tfrac14\big(\operatorname{Tr}G_f\operatorname{Tr}G_h-2\operatorname{Tr}G_fG_h\big)\in[0,1].
$$

near-zero expectation ratio = quotient of the two massive expectations of the near-zero spectral product; separated profile factor = $\Gamma_{f,h}$.

Overlap analogue (`OA/overlap_normalization_dec16.md@397427b:22-26`, `OA/overlap_terminal_prediction_dec16.md@397427b:35-48`):

$$
p_c=(1-x_c)^{n_c/2}\operatorname{Pf}(CL_c),\quad L_c=D+\alpha_cQ_c^*Q_c,\quad
p_0=\operatorname{Pf}(CD),\quad Z_\bullet=\int p_\bullet\,d\mu_\beta,\quad
\text{goal}:\ \sup_N Z_c/Z_0<\infty ,
$$

$c=N/32$, $x_c=2/(c+1)$, $\alpha_c=x_c/(1-x_c)=2/(c-1)$, $n_c=12\cdot32^4$, $l=n_c/4=3\cdot32^4$. The projected terminal mass is $\alpha_cQ_c^*Q_c$ (rank $n_c$); it is kept throughout.

## 1. Reduced statement on newest main

$$
\textbf{G0}:\ \sup_N Z_c/Z_0<\infty
\iff
\textbf{G1}:\ \exists\,\tau,\epsilon>0\ \forall N:\ \Pr_c\{\sigma_{\min}(A_c)\ge\tau\}\ge\epsilon ,
$$

`OA/overlap_normalization_dec16.md@397427b:123-129`, `OA/overlap_variance_layers_dec16.md@397427b:151-167`:

$$
(E_c\sigma_{\min}^2)^l\le Z_0/Z_c\le E_c\sigma_{\min}^2 .
$$

Merged sufficient conditions (none proved):

| PR | file@397427b:lines | sufficient condition for G1 |
|---|---|---|
| #601 | `OA/overlap_mean_gap_dec16.md:135-150` | $\|M-A_{\rm free}\|_{\rm op}\le1/194,\ v\le1/301088$ |
| #602 | `OA/overlap_toron_event_dec16.md:140-150` | $\rho+148996\,\delta<e^{-\Omega}(1/2-1/\pi)$, nearest-flat $H$ |
| #605 | `OA/overlap_toron_localized_event_dec16.md:76-103,158-172` | $\nu(\mathcal E_h)-\epsilon_h-4\delta_h/g_h^2>0$, $\delta_h$ only on $\mathcal E_h$ |
| #606 | `OA/overlap_toron_smooth_test_dec16.md:19-32,72-91,156-196` | same with Lipschitz $f_{h,H}(\theta_P)$; comparator **spatial links $=1$** |
| #607 | `OA/overlap_toron_perturbative_margin_dec16.md:25-28,63-92` | $p>0$; $\tfrac12\sum_{n\le K_0}\lvert a_n\rvert\Delta_n\le p/8$; $\delta_f\le pg_h^2/16$ |

The #598 gate (G1) is unchanged by #601–#607; these PRs change only the sufficient conditions. Newest open gate = #607 (1),(5):

$$
p=\inf_NE_\nu f>0,\qquad
\tfrac12\sum_{n=1}^{K_0}|a_n|\Delta_n\le\tfrac p8,\qquad
\delta_f=E_\mu f\,\|A-A_{\rm flat}(H)\|_{\rm HS}^2\le\tfrac{pg_h^2}{16},\qquad
g_h=\tfrac{h}{h+96\pi}<\tfrac1{97}.
$$

## 2. Normal form of the terminal quadratic

Inputs: $QQ^*=1$, $Q\,\mathrm{chir}=\mathrm{chir}\,Q$ (`OA/uv20_exact_blocking.md@397427b:33-46`); $2D-1$ unitary, $D^*=\gamma D\gamma$, $A=(1+\alpha)(1-\alpha QL^{-1}Q^*)$, $\ker A=Q\ker D$ with $Q$ injective there (`OA/overlap_quartic_chiral_flow_dec16.md@397427b:35-74`).

$$
V:=2D-1,\quad D^{-1}=2(1+V)^{-1},\quad (1+V)^{-1}+(1+V^*)^{-1}=1
\ \Rightarrow\ \operatorname{Re}D^{-1}=1 .
$$

$$
X:=QD^{-1}Q^*=1+iY,\qquad Y:=Q\,\tfrac{D^{-1}-D^{-*}}{2i}\,Q^*=Y^*,\qquad \{\gamma,Y\}=0 .
$$

$\det D\neq0$ (Woodbury, $x=\alpha/(1+\alpha)$):

$$
\boxed{A=(1+\alpha)(1+\alpha X)^{-1}=(1+ixY)^{-1},\qquad
\sigma_{\min}(A)^{-2}=1+x^2\|Y\|_{\rm op}^2,\qquad
\frac{p_c}{p_0}=\det(1+x^2Y^2)^{1/4}.}
$$

Last identity: $(p_c/p_0)^2=(1-x)^{n}\det L/\det D=(1-x)^n\det(1+\alpha X)=\det(1+ixY)=\prod_{\pm y}(1+x^2y^2)^{1/2}$, using $(1-x)(1+\alpha)=1$ and $\pm y$ pairing from $\{\gamma,Y\}=0$.
$\det D=0$: $\ker A=Q\ker D\neq0$, $\sigma_{\min}(A)=0$.

Corollaries (all $N,\beta$, no estimate):

$$
\textbf{G1}\iff\textbf{G2}:\ \exists K,\epsilon\ \forall N:\
\Pr_c\{\det D\ne0,\ x_c\|Q_c\operatorname{Im}(D^{-1})Q_c^*\|_{\rm op}\le K\}\ge\epsilon,
\qquad \tau^2=(1+K^2)^{-1}.
$$

$$
\frac{Z_c}{Z_0}=E_0\big[\det(1+x_c^2Y_c^2)^{1/4}\big]+\frac{1}{Z_0}\int_{\{\det D=0\}}p_c\,d\mu_\beta .
$$

First term: overlap form of the near-zero expectation ratio (spectral product of $Y_c$ under the massless law). Second term: topological/accidental saturation (nonzero exactly when $\ker D\neq0$, $\ker D\cap\ker Q=0$).

$$
\Pr_c\{\det D=0\}>0\ \Rightarrow\ E_c\log\sigma_{\min}(A_c)=-\infty ,
$$

so no Jensen/log-moment (pressure) argument can give G1; G1 must be a probability statement.

Mass integral ($L_m=D+mQ^*Q$, $E_m\propto\operatorname{Pf}(CL_m)d\mu_\beta$, $x_m=m/(1+m)$, $y_i$ eigenvalues of $Y$, $y_i=\infty$ on $Q\ker D$):

$$
\log\frac{Z_c}{Z_0}
=\int_0^{\alpha_c}\Big[\tfrac12E_m\operatorname{Tr}QL_m^{-1}Q^*-\tfrac{n_c}{2(1+m)}\Big]dm
=\int_0^{\alpha_c}\frac{dm}{2m(1+m)}\,E_m\sum_{i=1}^{n_c}\frac{x_m^2y_i^2}{1+x_m^2y_i^2}.
$$

($Y$ depends only on $D$; only the law depends on $m$.) Same content as `research/chiral_flow_20261216/README.md@397427b:88-93`.

Finite check `run4_identities.py` (random chiral $D$, $Q$): $\|\operatorname{Re}D^{-1}-1\|=7.0\cdot10^{-14}$, $\|A-(1+ixY)^{-1}\|=3.1\cdot10^{-15}$, $\sigma_{\min}^{-2}-(1+x^2\|Y\|^2)=-8.9\cdot10^{-15}$, $5.352400574223372=5.35240057422338$, $4.450133888\approx4.450133882$ (trapezoid).

## 3. Flat connections in closed form

Constant links $e^{i\theta_\mu\sigma_3/N}$; adjoint charge $q\in\{0,\pm1\}$; coarse momenta $K$ ($K_0=(2k+1)\pi/N$, $K_j=2\pi k/N$, $k<32$); $\kappa_m=K+2\pi m/c+2q\theta/N$; $|B(\kappa)|^2=\prod_\mu\sin^2(c\kappa_\mu/2)/(c^2\sin^2(\kappa_\mu/2))$; free symbol $D^{-1}=1-i\gamma\cdot s/(R+w)$.

$$
\sum_m|B(\kappa_m)|^2=1,\qquad
u(K)=\sum_m|B(\kappa_m)|^2\frac{s(\kappa_m)}{R+w},\qquad
A|_{(q,K)}=\frac{1+ix\gamma\cdot u}{1+x^2|u|^2},\qquad
\sigma=(1+x^2|u|^2)^{-1/2}\ (\times4).
$$

Complement bound: $w\le0\Rightarrow|\kappa_\mu|\le\pi/2$, $|s|\ge2|\kappa|/\pi$, $s/(R+w)\le1+\pi/|\kappa|$; $w>0\Rightarrow\le1$. Hence

$$
|u(K)|\le1+\pi/\rho(K),\qquad \rho(K)=\operatorname{dist}\big(K+2q\theta/N,\ (2\pi/c)\mathbb Z^4\big).
$$

Values (`run1_free.out`, `run3_lowmodes.out`):

| $c$ | $N$ | $\sigma_{\min}(A_{\rm free})$ | $\sigma_{\min}$, $\theta_0=\pi/8$ | #601/#602 bound |
|---|---|---|---|---|
| 3 | 96 | 0.032734 | 0.024547 | $1/97=0.010309$ |
| 9 | 288 | 0.027283 | 0.020458 | |
| 27 | 864 | 0.025465 | 0.019095 | |

$\theta_0=\pi/4$, $c=3$: $0.016364\ge1/193$. Free $\log(p_c/p_0)=\sum_{q,K}\log(1+x^2|u|^2)=527701.04$ ($c=3$).

## 4. The #606/#607 comparator fails at the flat point

#606 comparator: $H(U)$ with temporal class of the physical Polyakov loop and **spatial links $=1$** (`OA/overlap_toron_smooth_test_dec16.md@397427b:19-32`); inherited by #607.

Flat model: $\mu=$ point mass at $U_\vartheta$, $\theta=(0,\vartheta,0,0)$, $\nu=$ its holonomy law.

$$
\theta_P=0,\quad f_{h,H}(0)=1\ (\Delta(0)=\pi),\quad p=1,\quad \Delta_n=0,\quad \eta_f=0,
$$

$$
\text{\#605 errors: }\epsilon_h=\delta_h=0\ \Rightarrow\ \Pr_\mu\{\sigma_{\min}(A)\ge g_h/2\}=1\quad(\text{G1 holds}),
$$

$$
\delta_f=\|A_{\rm flat}(0,\vartheta,0,0)-A_{\rm flat}(0,0,0,0)\|_{\rm HS}^2
\ \ge\ 4\sum_{i\le k}\big(\sigma_i^\uparrow(U)-\sigma_i^\uparrow(H)\big)^2
$$

(Mirsky, frame independent; the $k$ smallest are exact: alias sums on $\rho<r_S=5\pi/N$, all other modes $\ge t_S=(1+x^2(1+\pi/r_S)^2)^{-1/2}$ by §3).

| $c$ | $\theta_0$ | $\vartheta=0.1$ | $0.5$ | $\pi/2$ |
|---|---|---|---|---|
| 3 | 0 | $2.30\cdot10^{-4}$ | $5.69\cdot10^{-3}$ | $3.43\cdot10^{-2}$ |
| 3 | $\pi/8$ | $2.44\cdot10^{-4}$ | $2.95\cdot10^{-3}$ | $1.39\cdot10^{-2}$ |
| 9 | 0 | $2.53\cdot10^{-4}$ | $4.00\cdot10^{-3}$ | $2.39\cdot10^{-2}$ |
| 9 | $\pi/8$ | $2.11\cdot10^{-4}$ | $2.06\cdot10^{-3}$ | $9.96\cdot10^{-3}$ |
| 27 | 0 | $2.21\cdot10^{-4}$ | $3.50\cdot10^{-3}$ | $2.09\cdot10^{-2}$ |
| 27 | $\pi/8$ | $2.21\cdot10^{-4}$ | $1.80\cdot10^{-3}$ | $8.69\cdot10^{-3}$ |

(Lower bounds from the $k$ smallest values only. Full sorted list, $c=3,\theta_0=0$: $\vartheta=10^{-3}$: $1.25\cdot10^{-4}$; $\vartheta=0.1$: $0.206$ — `review_codex_601_607/review.md`.)

$$
\frac{pg_h^2}{16}<\frac{1}{16\cdot97^2}=6.64\cdot10^{-6}<2.1\cdot10^{-4}\le\delta_f
\qquad(\forall\,0<h<H<\pi,\ \forall K_0).
$$

Full-list Mirsky at $c=3$ (`run2_spatial.out`): $1.25\cdot10^{-4}$ already at $\vartheta=10^{-3}$, $\theta_0=0$; literal same-frame value $1.16\cdot10^{3}\vartheta^2$.

Conclusion: #607 (5b) is false at a flat point where G1 holds and every #605 error vanishes; for a nondegenerate spatial-holonomy law (fixed coupling, matched trajectory, `OA/overlap_toron_perturbative_margin_dec16.md@397427b:88-92,138-142`) in the flat model (5b) and Markov give $E_\nu[f\,1\{\delta_{\rm flat}\ge2.1\cdot10^{-4}\}]\le 6.64\cdot10^{-6}/2.1\cdot10^{-4}=0.032$, $\delta_{\rm flat}(\theta):=\|A_{\rm flat}(\theta)-A_{\rm flat}(\theta_0,0,0,0)\|_{\rm HS}^2$; the table places $(0,0.1,0,0)$, $(\pi/8,0.1,0,0)$ and all larger sampled $\vartheta$ in that set for $c=3,9,27$.

Repair (proved): $\tilde H=$ nearest commuting flat connection; $H^\sharp:=$ flat connection in the Cartan frame of $\tilde H$ with temporal angle $\theta_P$ and the spatial angles of $\tilde H$. On $\operatorname{supp}f$, $\sigma_{\min}(A_{\rm flat}(H^\sharp))\ge g_h$ (spatial angles arbitrary, `OA/overlap_toron_localized_event_dec16.md@397427b:42-59`). Weyl:

$$
\Pr_\mu\{\sigma_{\min}(A)\ge g_h/2\}\ \ge\ E_\nu f-\eta_f-E_\mu\big[f\,1\{\|A-A_{\rm flat}(H^\sharp)\|_{\rm op}>g_h/2\}\big],
$$

$\eta_f$ unchanged (depends on $\theta_P$ only, (10) of #606), and the last term $\le 4g_h^{-2}E_\mu f\|A-A_{\rm flat}(H^\sharp)\|_{\rm HS}^2$, which is $0$ in the flat model.

## 5. Size of the Hilbert–Schmidt requirement

(6) of #606 (`OA/overlap_toron_smooth_test_dec16.md@397427b:102-108`), any comparator:

$$
\delta_f\ge E_\mu\big[f\operatorname{Tr}V(H)\big],\qquad
\delta_f\le\frac{pg_h^2}{16}\ \Rightarrow\
\frac{1}{n_c}E_\mu\big[f\operatorname{Tr}V(H)\big]\le\frac{1}{16\cdot97^2\cdot12\cdot32^4}=5.28\cdot10^{-13}.
$$

The Markov step needs only $\|A-A_{\rm flat}\|_{\rm op}\le g_h/2$; the HS form charges all $n_c=12\,582\,912$ rows.

## 6. One-loop flat-holonomy reference is not a probability

Lattice background-Feynman Gaussian on commuting flat $\theta$: charged zero-momentum eigenvalue $\lambda(\theta)=\sum_\mu4\sin^2(\theta_\mu/N)$; gauge $\lambda^{-4}$, ghosts $\lambda^{+2}$; antiperiodic adjoint gluino: no charged zero momentum ($|p_0|\ge\pi/N-2|\theta_0|/N$). Near each of the 16 central points $\theta_\mu\in\{0,\pi\}$:

$$
d\nu_{1\text{-loop}}\propto\lambda(\theta-\theta_c)^{-2}d^4\theta\sim\tfrac{N^4}{16}|\theta-\theta_c|^{-4}d^4\theta,\qquad
\int_{|\theta-\theta_c|<r}|\theta-\theta_c|^{-4}d^4\theta=2\pi^2\int_0^r\frac{dr'}{r'}=\infty .
$$

Hence $p=\inf_NE_\nu f$ for "the complete one-loop flat-holonomy law" (`OA/overlap_toron_event_dec16.md@397427b:156-163`, `OA/overlap_toron_smooth_test_dec16.md@397427b:209-211`) is undefined; the constant-mode quartic must enter $\nu$. All central points lie in $\mathcal E_H$ for every $H<\pi$ ($\Delta(0)=\Delta(\pi)=\pi$).

## 7. Replacement mechanisms against the downstream role

Role: C18.1–3 (`milestones/catalog.md@397427b:6143-6145`), C15.3 (`:5702`), D02 through C18, D05.4 (`:6559`). Required output: conversion factor $Z_c/Z_0$ between top-law and original-vacuum units, same measure, no exponential-in-volume loss ($n_c$ fixed, so $\log Z_c/Z_0$ is not extensive in $N^4$).

| candidate | exact identity available | gives $Z_c/Z_0$? |
|---|---|---|
| supercurrent Ward identity | linear relations inside one law, degree $0$ in $Z$ | no; $Z_c/Z_0$ compares two laws differing by $\alpha_cQ^*Q$ |
| mass Ward identity / block condensate | §2 mass integral | equivalent to G0, not a replacement |
| two-vacuum condensate | needs $V\to\infty$ before $m\to0$; at fixed $N$ only §2 | no exact lattice statement |
| index composite $\operatorname{Tr}\gamma A=-\nu$ | exact (`OA/overlap_quartic_chiral_flow_dec16.md@397427b:70-74`) | no; excluded by D05.4 as a witness, no bound on $Z_c/Z_0$ |

No proved replacement.

## 8. Missing lemma

Exact form (equivalent to clause 3 on this route):

$$
\textbf{G2}:\ \exists K<\infty,\ \epsilon>0\ \forall N:\ 
\Pr_c\big\{\det D\neq0,\ \tfrac{2}{c+1}\big\|Q_c\operatorname{Im}(D^{-1})Q_c^*\big\|_{\rm op}\le K\big\}\ge\epsilon,
$$

$\Pr_c$ the unrestricted top law (density $p_c/Z_c$), $\beta=\beta(N)$ on the declared trajectory; then $Z_c/Z_0\le[(1+K^2)/\epsilon]^{3\cdot32^4}$.

Weakest comparator-route sufficient form: fixed $0<h<H<\pi$, $p>0$, $K_0\ge64/(\pi(H-h)p)$,

$$
E_\nu f\ge p,\qquad \tfrac12\sum_{n\le K_0}|a_n|\Delta_n\le\tfrac p8,\qquad
E_\mu\big[f\,1\{\|A-A_{\rm flat}(H^\sharp)\|_{\rm op}>g_h/2\}\big]\le\tfrac p4
\ \Rightarrow\ \Pr_\mu\{\sigma_{\min}(A)\ge g_h/2\}\ge p-\tfrac p4-\tfrac p4=\tfrac p2,\quad \frac{Z_c}{Z_0}\le\Big(\frac{8}{pg_h^2}\Big)^{3\cdot32^4},
$$

with $\nu$ including the constant-mode quartic (§6). None of the three inputs is proved. No counterexample to G1 found.

## Replay

From this directory, `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1`:

```sh
python3 run1_free.py      > run1_free.out        # ~2 s
python3 run2_spatial.py   > run2_spatial.out     # ~20 s
python3 run3_lowmodes.py  > run3_lowmodes.out    # ~70 s
python3 run4_identities.py > run4_identities.out # <1 s
```

Floating-point finite checks; margins exceed rounding by many orders. No interacting gauge integration.
