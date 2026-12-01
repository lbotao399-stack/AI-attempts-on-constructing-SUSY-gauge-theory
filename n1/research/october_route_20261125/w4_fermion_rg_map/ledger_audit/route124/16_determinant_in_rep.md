# 16 — The one-step Majorana fluctuation determinant against the October effective-density class

Issue #85 (october-recovery). Role: author. Read-only on the October tree; no October build tool or script was run.
Script: `16_determinant_in_rep_check.py` → `16_determinant_in_rep_check.json` (`python3 -I -B`, numpy only, fixed seeds, 55 s).

## 0. Pointers, tags, notation, inputs

**0.1 Pointers.** October: paths relative to `submissions/openai-20261028/submission/`. Project: ref `M` = `origin/codex/n1-milestone-map-20261124`; `gap` = `n1/research/stage30_20261124/wilson/fine/gap_and_locality.md`, `det` = `…/wilson/fine/determinant_local_norm.md`, `blk` = `…/wilson/exact_blocking.md`, `olp` = `…/wilson/ward/compact_one_loop.md`; line numbers of `git show M:<path> | cat -n`. "digest NN §x" = file `NN_*.md` of this directory.

**0.2 Tags.** FORMAL = October Lean statement, opened at the cited lines. NOTE = project packet (natural-language proof, not formally checked), cited with file and lines. DERIVED = proved in this text from the cited FORMAL/NOTE statements. OPEN = not proved; the missing statement is given. NUMERICAL = floating-point evidence from the script; not a proof. CATALOG = project milestone/obstruction text as quoted in digest 13.

**0.3 October level-$m$ data.** FORMAL (`YM/RG/History.lean:79-86,141-156`; `YM/RG/Masks.lean:125-166`). $s_G:=$ `G.slopeConstant` $=11C_G/(24\pi^2)$ (`YM/Gauge/Colors.lean:184`), $s_m=$ `scale m`, $j=J(m)$:

$$\hat\beta_m=\bar\beta+s_Gs_m,\quad \hat g_m=\hat\beta_m^{-1/2},\quad M_m=e^{(\log\log\hat\beta_m)^2},\quad t_m=\hat g_mM_m,\quad B_m=\lceil(\log\hat\beta_m)^2\rceil,$$
$$\delta_m=\hat g_m^{11/5},\quad w_m=e^{-M_m^{1/5}},\quad \Lambda_m=2M_m^{\theta_j},\qquad \mathsf p_m=(q_j,r_j,\kappa_j,B_m,t_m),\ q_j\ge2,\ r_j\ge6,\ \kappa_j>0,\ t_m\le1 .$$

$\mathrm{ch}(u)=\lVert u-1\rVert_{HS}/\sqrt D$, $\mathrm{price}(u)=1-\mathrm{Re\,tr}\,u/D$, $\mathrm{ch}^2=2\,\mathrm{price}$, $\mathrm{ch}\le2$, $\mathrm{ch}(vuv^{-1})=\mathrm{ch}(u)$ (`YM/Gauge/MatrixGroup.lean:112,115,117,134,169`); $\mathcal F(u)=\Pi_{\mathfrak g}\tfrac12(u-u^{-1})$, $\lvert\mathcal F(u)\rvert\le\mathrm{ch}(u)$ (`YM/Gauge/Colors.lean:173`, `YM/Gauge/Curvature.lean:62`). $\mathrm{flags}_t(U)$, $\mathrm{Healthy}_t(X,U)$, `increment`, `leftDerivs`, `dirBound`, `mass`, `Regular`, `supBounds` as in `Masks.lean:34,41,117,120-123,141,144,154-166`:

$$\mathrm{leftDerivs}\,F\,[A_1,\dots,A_k]\,U=\partial_{z_1}\cdots\partial_{z_k}\Big|_{z=0}F\big(e^{z_kA_k}\cdots e^{z_1A_1}U\big),\qquad (e^{A}U)_e:=e^{A_e}U_e .$$

**0.4 $SU(2)$ normalization.** FORMAL (`Colors.lean:71`): $-\mathrm{Re\,tr}(X_cX_d)=D\langle c,d\rangle$. DERIVED ($D=2$, $A=-\tfrac i2\theta\cdot\sigma$, $\theta\in\mathbb R^3$): colour norm $\lvert A\rvert=\lvert\theta\rvert/2=\lVert A\rVert_{\rm op}$ (fundamental); $\lVert\mathrm{ad}A\rVert_{\rm op}=\lvert\theta\rvert=2\lvert A\rvert$ on $\mathbb C^3$ ($\mathrm{ad}A$ real antisymmetric); $\mathrm{ch}(e^A)=2\sin(\lvert A\rvert/2)$ for $\lvert A\rvert\le\pi$; every $u\in SU(2)$ is $e^A$ with $\lvert A\rvert=2\arcsin(\mathrm{ch}(u)/2)\le\tfrac\pi2\mathrm{ch}(u)$; $\mathrm{ch}(uv)\le\mathrm{ch}(u)+\mathrm{ch}(v)$, $\mathrm{ch}(u^{-1})=\mathrm{ch}(u)$ (unitary invariance of $\lVert\cdot\rVert_{HS}$); $C_G=8$, $s_G=11/(3\pi^2)$ (digest 05 §1). From R2 on, $G=SU(2)$.

**0.5 Project inputs, as used.** $M:=2592$, $R_0:=1/(1024M)$. Fine torus with all periods divisible by $3$, cells $3X+\{0,1,2\}^4$, real adjoint links, antiperiodic temporal sign in $T_\mu$.

- (N1) NOTE (`gap:24-31,52-62,101-128`; `blk:12-22`). $D_W=m+4-\sum_\mu[\tfrac{1-\gamma_\mu}2T_\mu+\tfrac{1+\gamma_\mu}2T_\mu^\dagger]$, $(Q\psi)(X)=\tfrac19\sum_{x\in\text{cell}}\mathrm{Ad}(U_{3X\leftarrow x})\psi_x$ (fixed increasing-coordinate forest), $L=D_W+Q^\dagger Q$. For every real compact $U$ and $\lvert m\rvert\le1/M$: $QQ^\dagger=1$, $\ \mathrm{Re}\langle\psi,L\psi\rangle\ge\tfrac1M\lVert\psi\rVert^2$, $\ \lVert L^{-1}\rVert\le M$.
- (N2) NOTE (`det:12-27,55-60`). $L^TC=CL$, $L^\dagger=\gamma_5L\gamma_5$, $\mathcal W_f=\mathrm{Pf}(CL)/\mathrm{Pf}(C)=\exp[\tfrac12\mathrm{Tr}\,\mathrm{Log}\,L]>0$, $F:=\log\mathcal W_f$, $-6V\log M\le F\le6V\log10$.
- (N3) NOTE (`gap:180-213`). $U_e(z)=e^{z_e}U_e$, complex Pauli norm of $z_e$ $\le R_0$: $\lVert L(z)-L(0)\rVert\le8(e^{2R_0}-1)+(e^{32R_0}-1)\le96R_0$, $\lVert L(z)^{-1}\rVert\le32M/29$.
- (N4) NOTE (`det:65-217,288-305`). Rooted coefficient bound $\sum_\alpha(4\rho)^{\lvert\alpha\rvert}e^{a\tau(e,\mathrm{supp}\alpha)}\lvert[z^\alpha]\partial_{e,b}F\rvert\le A$ and remainder bound $3A\,h(h/4\rho)^4$ above degree four, in the commuting chart $z$ about an arbitrary real base configuration. Quoted; not used below (R2.9).
- (N5) NOTE (`gap:136-170`; `blk` (6), (8)). $\int d_C\psi\,K(\chi,\psi;U)\,e^{-\psi^TCD_W\psi/2}=3^{-6V_c}\mathcal W_f(U)\exp[-\tfrac12\chi^TCD'(U)\chi]$, $D'=3-3QL^{-1}Q^\dagger$; $\ \mathrm{Pf}(CD_W)/\mathrm{Pf}C=3^{-6V_c}\mathcal W_f\cdot\mathrm{Pf}(CD')/\mathrm{Pf}C$.
- (N6) NOTE (`olp:13-41,199-220,406-412`). Weight $e^{-S_W/g^2}$, $S_W=2\sum_p(2-\mathrm{tr}_{\mathbf 2}U_p)$; one-loop coefficients of $S_{YM}\log(1/a^2\mu^2)/(4\pi)^2$: gauge plus ghost $-22/3$, one adjoint Majorana $+4/3$; per step $[g_{3a}^{-2}-g_a^{-2}]_{\rm 1\,loop}=-\tfrac6{(4\pi)^2}\log9+c_W-c_{\rm coarse}$, constants not evaluated.

---

## R1. Requirements for a functional to be carried by a `Rep`

**R1.0 FORMAL** (`History.lean:165-183,213-218`; `YM/RG/PathActions.lean:236-242`; `YM/RG/Activities.lean:125-132`; `YM/Shoot/Criteria.lean:74-79`).

$$R.\mathrm{eval}(U)=\exp\Big(v\lvert\Lambda_n\rvert-\mathrm{inChannels}_{\rm path,clip,\mathsf p}(\beta,U)-\sum_i\mathbf 1_{\mathrm{Healthy}_t(X_i,U)}E_i(U)\Big)\cdot\sum_{b\ \rm admissible}\prod_{i\in b}K_i(U),$$
$$\mathrm{principal}(\beta,U)=\beta\Big[\sum_f\mathrm{baseTerm}(U,f)+\sum_x(\mathrm{cubic}+\mathrm{quartic})(U,x)\Big]+\sum_x\mathrm{loop}(U,x),\qquad \mathrm{inChannels}=\lvert\mathrm{Signed}\rvert^{-1}\sum_{s}\mathrm{principal}(\beta,\mathrm{pull}\,s\,0\,U).$$

`Lawful σ C Λ δ w` $=$ `path.Bounds clip σ C Λ` $\wedge$ `activities.Valid p δ w`. `Conv N p m`: $\mathsf p=\mathsf p_m$, clip $=\mathrm{clip}_j$, `Lawful` $(\sigma_j,C_j,\Lambda_m,\delta_m,w_m)$, $\beta\in[\hat\beta_m/2,2\hat\beta_m]$. `Lives R N m p u` adds `u.path = R.path N m` and `R.retain N m p u`.

**Definition.** $R$ a `Rep G n` at level $m$ with `Conv`-constants. A real $\Phi$ on `Config G n` is *carried over $R$* iff there is a `Rep` $R'$ with $R'.\mathsf p=R.\mathsf p$, $R'.\mathrm{clip}=R.\mathrm{clip}$, `R'.Lawful` $(\sigma_j,C_j,\Lambda_m,\delta_m,w_m)$ and $R'.\mathrm{eval}=e^{-\Phi}\,R.\mathrm{eval}$ on all of `Config G n`. (Determinant: $\Phi=-F$.)

### R1(a) Scalar $v$

- FORMAL (`YM/UVNext/COUPLING_RESET/Reset.lean:77-81`, `shape_one`, `trial_one`; `COUPLING_RESET/Probe.lean:144,147,161`, `flags_one`, `loop_one`, `additive_one`; `YM/Push/BETA_TRANSPORT/Separation.lean:43`, `kinetic_one`; `Activities.lean:135`, `gas_one`): if $E_i(\mathbf 1)=0$ for all $i$, then $\mathrm{eval}(\mathbf 1)=e^{v\lvert\Lambda_n\rvert}$.
- FORMAL: `Lawful` and `Conv` contain no inequality on $v$ (`History.lean:181-183,213-218`); `Curve.v`: $x\mapsto(Tx).v$ continuous on the parameter set (`Criteria.lean:53`); `Selected.starts`: $v=0$ at $m=N$ (`History.lean:237`).
- DERIVED. Requirement (a): $v'=v-\Phi(\mathbf 1)/\lvert\Lambda_n\rvert$; $v$ carries exactly the number $\Phi(\mathbf 1)$ and nothing else. For $\Phi=-F$: $\lvert v'-v\rvert\le6\log M$ by (N2).

### R1(b) Leading path action

- FORMAL (`PathActions.lean:150-185`). `PathData` $=(\mathrm{row},\mathrm{loop}:\mathbb N\to\mathrm{Atom}\,2,\mathrm{cubic},\mathrm{quartic})$; `Atom.budget σ` $=(\sum_b\lvert\mathrm{coeff}\,b\rvert)\,e^{\sigma\sum_i(\lvert\mathrm{walk}_i\rvert+4)}$; `Bounds c σ C Λ`:
$$\sigma>0;\quad\sum_i\lvert r_{\pi,i}\rvert e^{\sigma\,\mathrm{length}_{\pi,i}}\le C;\quad\sum_k\mathrm{loop}_k.\mathrm{budget}(\sigma)\le\Lambda;\quad\sum_k\mathrm{cubic}_k.\mathrm{budget}(\sigma)\le C;\quad\sum_k\mathrm{quartic}_k.\mathrm{budget}(\sigma)\le C;$$
every atom `Invariant` (simultaneous $\mathrm{Ad}$); `metric_zero`: $\mathrm{direct}\,\delta_{\pi\pi'}+\sum_{\pi''}s^0_{\pi''\pi}s^0_{\pi''\pi'}=\delta_{\pi\pi'}$; `loop_jets`: for all type pairs $(\pi,\pi')$, colours $(a,a')$ and axes $l$:
$$\sum_k\mathrm{loop\_coeff}_{(\pi\pi'),(aa')}(k)=0,\qquad\sum_k\mathrm{loop\_coeff}_{(\pi\pi'),(aa')}(k)\,(\mathrm{offset}_{k,1}-\mathrm{offset}_{k,0})_l=0 ,$$
with the summability clauses `symTerms`, `loopTerms`.
- FORMAL: `PathData` has no dependence on $\beta$ or on the site (`History.lean:165-171`; `principal` places the same atoms at every $x$, `PathActions.lean:226-238`); `Lives.path` fixes it along a `Curve` (`Criteria.lean:75`).
- DERIVED (2-jet of `principal` at $U=\mathbf 1$; `PathActions.lean:52-53,187-190,218-224,236-238`, `chord_price`, $\tfrac12(e^X-e^{-X})=X+O(X^3)$). For $U=e^A$, $A\to0$, $(dA)_p$ the oriented plaquette sum:
$$\mathrm{principal}(\beta,e^A)=\frac\beta2\sum_f\Big[\mathrm{direct}\,\lvert(dA)_f\rvert^2+\Big\lvert\sum_ir_{\pi(f),i}(dA)_{f+\mathrm{slot}_i}\Big\rvert^2\Big]+\sum_x\sum_k\sum_{b}\mathrm{coeff}_k(b)\,(dA)^{b_0}_{x+o_{k,0},\pi_{k,0}}(dA)^{b_1}_{x+o_{k,1},\pi_{k,1}}+O(\lvert A\rvert^3).$$
Orders $3,4$ in $A$ occur only multiplied by $\beta$ (`cubic`, `quartic`).
- DERIVED. Requirement (b). Let $H_\Phi[A,A']:=\partial_s\partial_{s'}\Phi(e^{sA+s'A'})\rvert_0$ and $H_{\rm kin}$ the same for $\mathrm{inChannels}(1,\cdot)-\mathrm{inChannels}(0,\cdot)$ (`kinetic`, `channels_split`, `YM/Push/BETA_TRANSPORT/Curve.lean:22-27`). There must exist $\alpha\in\mathbb R$, atoms $\Delta\mathrm{loop}_k$ (site-independent) and regular activities $E^\Phi_i$ with
$$H_\Phi=\alpha\,H_{\rm kin}+H_{\Delta\rm loop}+\sum_iH_{E_i^\Phi},$$
  - (b1) $\sum_k(\mathrm{loop}_k+\Delta\mathrm{loop}_k).\mathrm{budget}(\sigma_j)\le\Lambda_m=2M_m^{\theta_j}$, $0<\theta_j\le1/j$ (`Fits.thetaRange`, `History.lean:111`);
  - (b2) `loop_jets`, `loopTerms`, `Invariant` for $\mathrm{loop}+\Delta\mathrm{loop}$;
  - (b3) $\beta+\alpha\in[\hat\beta_m/2,2\hat\beta_m]$; along a history, `Transfer` (`History.lean:223-227`) with `Fits.driftSmall` (`:114`);
  - (b4) $H_{E^\Phi_i}[x,y]=0$ for affine $x,y$ whenever `Nonwrapping X_i o_i` (R1(c2)).
- DERIVED (how a $\beta^0$ quadratic kernel is charged to `loopCap`). Let $\tfrac12H_\Delta[A,A]=\tfrac12\sum_x\sum_{\pi,\pi'}\sum_{z\in\mathbb Z^4}\varkappa_{\pi\pi'}(z)\langle(dA)_{x,\pi},(dA)_{x+z,\pi'}\rangle$. One atom per $(\pi,\pi',z)$: legs $(\emptyset,\pi)$, $(\mathrm{route}(0,z),\pi')$, $\mathrm{coeff}(b)=\tfrac12\varkappa_{\pi\pi'}(z)\delta_{b_0b_1}$ (`Invariant` since $\mathrm{Ad}$ is orthogonal). Then
$$\text{(b1) reads}\quad\frac{\dim\mathfrak g}{2}\sum_{\pi,\pi'}\sum_z\lvert\varkappa_{\pi\pi'}(z)\rvert\,e^{\sigma_j(\lvert z\rvert_1+8)}\ \le\ \Lambda_m-\sum_k\mathrm{loop}_k.\mathrm{budget}(\sigma_j),\qquad\text{(b2) reads}\quad\sum_z\varkappa_{\pi\pi'}(z)=0,\ \sum_zz_l\,\varkappa_{\pi\pi'}(z)=0 .$$
Hence the zeroth moment of the full $\beta^0$ quadratic kernel has to equal $\alpha$ times the zeroth moment of the kernel of $H_{\rm kin}$, which is the identity on plaquette types and colours by `metric_zero`; the first moments have to cancel.
- DERIVED (isotropy under symmetry). If $\varkappa$ is invariant under `Signed` acting on $\Lambda^2\mathbb R^4$ and under $\mathrm{Ad}$, $\mathfrak g=\mathfrak{su}(2)$, then $\sum_z\varkappa(z)\in\mathrm{End}_{B_4}(\Lambda^2\mathbb R^4)\otimes\mathrm{End}_{SU(2)}(\mathfrak g)=\mathbb R\cdot\mathbf 1$: $\lvert B_4\rvert^{-1}\sum_s\chi_{\Lambda^2}(s)^2=1$ (enumeration of the 384 signed permutations, script §G) and $\mathfrak{su}(2)\cong\mathbb R^3$ is absolutely irreducible (Schur's lemma).
- FORMAL/DERIVED (order $\ge3$ at order $\beta^0$): no slot in `PathData`; the $\alpha$-proportional cubic remainder of the October reset is charged to $E$ as `regularNeed = base·H + top·(|α|·t³)` (digest 03 §8.5, `Investor.lean:21,49`).

### R1(c) Regular activities

FORMAL (`Masks.lean:154-166`; `Activities.lean:70-111`). For every label $i$ with address $(o_i\in X_i)$:

- (c1) `Regular X_i E_i`: `LocalOn X_i` (links with both endpoints in $X_i$, `YM/Lattice/Path.lean:192-197`); Borel; `GaugeInvariant` (each $E_i$ separately); for every $U$ with $\mathrm{Healthy}_{t_m}(X_i,U)$: $v\mapsto E_i(e^vU)$ is $C^{r_j}$ at $0$ and `leftDerivs` of length $<r_j$ are derivatives.
- (c2) $E_i(\mathbf 1)=0$; if $10\,\mathrm{sep}(x,o_i)<n$ for all $x\in X_i$: $D^2[A\mapsto E_i(e^A)](0)[x,y]=0$ for all affine $x,y$ ($u_{(x,\mu)}=a_\mu+\sum_\nu\mathrm{lift}(x-o_i)_\nu d_{\mu\nu}$).
- (c3) `Moves s b` for every $s\in$ `Signed`, $b\in\Lambda_n$: label permutation $\pi$ with $X_{\pi i}=\mathrm{affine}_{s,b}X_i$, $o_{\pi i}=\mathrm{affine}_{s,b}o_i$, $E_{\pi i}=E_i\circ\mathrm{pull}_{s,b}$.
- (c4) `EBound δ_m`: $\exists(b_i)$ with, for all $i$, all $U$ with $\mathrm{Healthy}_{t_m}(X_i,U)$, all $0\le k\le r_j$ and all $A_1,\dots,A_k$ with $\lvert A_{l,e}\rvert\le t_m(1+\mathrm{sep}(e,o_i))^{q_j}$ for every link $e$:
$$\big\lvert\mathrm{leftDerivs}\,E_i\,[A_1,\dots,A_k]\,U\big\rvert\le b_i,\qquad\sup_{x\in\Lambda_n}\ \sum_{i:\,o_i=x}e^{\kappa_j\,\mathrm{cov}_{B_m}(X_i)}\,b_i\ \le\ \delta_m=\hat g_m^{11/5}.$$

- FORMAL (margin used by the October step; digest 03 §8.3, §8.5): raw output `forecastE = credit·δ_m`, `credit ≤ 1/64`; reset output `δ_m/32`.
- DERIVED: interleaving two regular families with `EBound δ'`, `EBound δ''` gives `EBound (δ'+δ'')` (`SumBudget` is additive).
- (c5) DERIVED (large-field compatibility). The identity $R'.\mathrm{eval}=e^{-\Phi}R.\mathrm{eval}$ is required at flagged $U$ as well. With $\Phi=\Phi(\mathbf 1)+\alpha\,\mathrm{kinetic}+\Delta\mathrm{loop}+\sum_iE_i^\Phi$ unmasked, the terms with $X_i\cap\mathrm{flags}_{t_m}(U)\ne\emptyset$ and the unmasked atoms have to be absorbed into the forced family: $\mathrm{gas}'=\exp(-\sum_{i:X_i\cap\mathrm{flags}\ne\emptyset}E^\Phi_i-\dots)\cdot\mathrm{gas}$ with `ForcedFamily` and `KBound w_m` (`Activities.lean:77-84,102-104`). OPEN for $\Phi=-F$; the only input available here is the global bound of R2.2 ($\sup_U\lvert\tau_{x,k}(U)\rvert\le\tfrac6k(1-\epsilon)^k$ on all real $U$).

### R1(d) What is not carried

- (d1) **Lattice symmetry.** FORMAL (`YM/Next/WARD_BIN/Spin.lean:60,112`): `rep_spins`: `Selected`, $m\le N$ $\Rightarrow$ $\mathrm{eval}(\mathrm{pull}\,s\,b\,U)=\mathrm{eval}(U)$ for all $s\in$ `Signed`, $b\in\Lambda_n$; `gassing`: `Moves s b` $\Rightarrow$ $\mathrm{gas}(\mathrm{pull}\,s\,b\,U)=\mathrm{gas}(U)$. DERIVED (definitions `inChannels`, `additive`, `Moves`; `pull_pull`, `Path.lean:147-178`; `flags_send`, `YM/Work/H03.lean:75`; `principal` is a sum over all faces and sites of translation-covariant terms): `Lawful` $\Rightarrow$ $\mathrm{eval}\circ\mathrm{pull}_{s,b}=\mathrm{eval}$ for all $(s,b)$. Hence, if $R$, $R'$ are `Lawful` and $R'.\mathrm{eval}=e^{-\Phi}R.\mathrm{eval}$, then on $\{U:\mathrm{flags}_t(U)=\emptyset\}$ (where both evals are $>0$, `gas_one`, and which is $\mathrm{pull}$-invariant):
$$\text{(N-sym)}\qquad\Phi\circ\mathrm{pull}_{s,b}=\Phi\qquad\forall s\in\texttt{Signed},\ \forall b\in\Lambda_n .$$
  For $F$ of (N1)–(N2), real-analytic on the connected manifold $SU(2)^{\rm links}$ ($\det L>0$), (N-sym) on the flag-free set (nonempty interior) is equivalent to (N-sym) everywhere. NUMERICAL (script §F; torus $6\times3^3$, one seeded Haar-random configuration, forest with axis order $0,1,2,3$; `gap`, `blk` do not state the axis order): $\lvert F\circ g-F\rvert=7\cdot10^{-12}$ (gauge), $\lvert F\circ\tau_{3e_0}-F\rvert=5\cdot10^{-12}$, $\lvert F\circ\tau_{e_0}-F\rvert=3.7\cdot10^{-2}$, $\lvert F\circ\tau_{e_1}-F\rvert=7.1\cdot10^{-2}$, $\lvert F\circ(\text{axes }1\leftrightarrow2)-F\rvert=9.2\cdot10^{-2}$. CATALOG (digest 13 §8.13, G34, G23): the forest block is not covariant under the microscopic coordinate group; thermal boundary conditions single out the time axis. Consequences, given these values: $-F$ is not carried over any `Lawful` `Rep` on the lattice on which $L$ is defined (c3 fails); the family of R2.2 and its 2-jet atoms are invariant under translations by multiples of $3$ only, whereas `PathData.loop` is site-independent.
  DERIVED (weaker symmetry needed by the step itself): `turn_push` (`Spin.lean:52`) and `BlockControl.symmetric` (`History.lean:122-125`) give $\mathrm{push}_\beta(f)(\mathrm{pull}\,s\,b\,V)=\mathrm{push}_\beta(f\circ\mathrm{pull}\,s\,(\mathrm{embed}\,b))(V)$; a factor $e^{F}$ inside the push keeps the output invariant iff $F\circ\mathrm{pull}_{s,\mathrm{embed}\,b}=F$ for all $s$ and coarse $b$. The axis transposition above is of this form ($b=0$); so this also fails for the tested forest.
- (d2) **Gauge invariance.** FORMAL `lawful_gi` (`YM/Push/SECTOR_MEASURE/Presented.lean:109`).
- (d3) **Sign.** FORMAL `gas_one`: $\mathrm{flags}_t(U)=\emptyset\Rightarrow\mathrm{eval}(U)=\exp(\text{real})>0$. A multiplier $w$ with $w\,R.\mathrm{eval}=R'.\mathrm{eval}$ is $>0$ on flag-free $U$ (R5).
- (d4) **Jets.** DERIVED (Lemma 1, R2.3): order $1$ at $\mathbf 1$ vanishes for every gauge-invariant $C^1$ functional. Order $2$: a zeroth moment not proportional to the identity, or a nonvanishing first moment, has no place in `PathData` (b2) nor in labels with `Nonwrapping` (c2). Order $\ge3$ at order $\beta^0$: only (c).
- (d5) **Genealogy.** FORMAL: the instantiated step takes `Lives A.B.bake N (m+1) n (Q x)` with `retain = PeriodFuture` (`Criteria.lean:79`; `YM/Progress/DIRECTED_RECIPE/Recipe.lean:114-126`; digest 03 §7, §8.3). DERIVED: a `Lawful` `Rep` multiplied by $e^{F}$ is not an input of that theorem; only the abstract interface `Issues.advances` (`Criteria.lean:102-106`) with a new `Recipe` applies, and it needs a new producer.
- (d6) **Grassmann part.** `eval : Config G n → ℝ` (R4).
- (d7) **Nonlocal functionals.** $\log\lvert\mathrm{Pf}(CD_W)/\mathrm{Pf}C\rvert$ (unlifted): no bound of type (c4) is available; NOTE (`det:321-324`): the packet "does not bound the retained physical Pfaffian away from zero".

---

## R2. Order $\ge3$ part of $F$ on the October small-field set

### R2.0 Setting

$G=SU(2)$; fine torus $\Lambda$ with periods divisible by $3$; $\lvert m\rvert\le1/M$; inputs (N1), (N2). $s_0:=2R_0$, $c:=100M$, $\epsilon:=1/(200M^2)$, $\epsilon':=13/(3200M^2)$. October data $(q,r,\kappa,B,t)=\mathsf p_m$.
Geometry mismatch (FORMAL `YM/Lattice/Scale.lean:28-35`, `History.lean:99-110`): October block factors $L_m$ are odd, $\ge3$, nondecreasing; sides $n_{m,p}=P_pD_m$, $4\mid P_p$; divisibility by $3$ and a fermion average for $L_m\ne3$ are not provided by (N1). OPEN (H-gap-$L$): (N1) with a constant $M_L$ for the block factor $L$ of the gauge step and the corresponding averaging $Q_L$.

### R2.1 Lemma A (complex multiplicative perturbations)

DERIVED. Let $U$ be real, $W_e\in GL_3(\mathbb C)$ with $\lVert W_e^{\pm1}-1\rVert\le e^s-1$ for all links ($s\ge0$). Replace $\mathrm{Ad}(U_e)\to W_e\mathrm{Ad}(U_e)$ in $T_\mu$ and in $Q$, and $\mathrm{Ad}(U_e)^{T}\to\mathrm{Ad}(U_e)^{T}W_e^{-1}$ in $T_\mu^\dagger$ and in $Q^\dagger$; call the results $T'_\mu,T^\sharp_\mu,Q',Q^\sharp$, $L':=D_W'+Q^\sharp Q'$. Then
$$\lVert L'-L\rVert\le8(e^s-1)+(e^{16s}-1);\qquad s\le s_0\ \Rightarrow\ \lVert L'-L\rVert\le96R_0=\tfrac3{32M}.$$
Proof. $T'_\mu-T_\mu$ and $T^\sharp_\mu-T^\dagger_\mu$ are shifts composed with block-diagonal matrices of norm $\le e^s-1$; $\lVert\tfrac{1\mp\gamma_\mu}2\rVert=1$; hence $\lVert D'_W-D_W\rVert\le8(e^s-1)$. A root transport is a product of $n\le8$ factors: $\lVert\prod(W_iR_i)-\prod R_i\rVert\le\prod(1+\lVert W_i-1\rVert)-1\le e^{8s}-1$, same for inverses. $(Q'-Q)\psi(X)=\tfrac19\sum_{x}\Delta_x\psi_x$, $\lVert\Delta_x\rVert\le e^{8s}-1$, so $\lVert Q'-Q\rVert\le\tfrac19\sqrt{81}(e^{8s}-1)$ (Cauchy–Schwarz); likewise $\lVert Q^\sharp-Q^\dagger\rVert\le e^{8s}-1$, $\lVert Q'\rVert\le e^{8s}$, $\lVert Q^\dagger\rVert=1$. $Q^\sharp Q'-Q^\dagger Q=(Q^\sharp-Q^\dagger)Q'+Q^\dagger(Q'-Q)$ gives $e^{16s}-1$. For $s\le2R_0$: $8(e^s-1)+(e^{16s}-1)\le24s\,e^{16s}\le96R_0$. $\square$
Use: for real $A_1,\dots,A_k$ and $z\in\mathbb C^k$, $W_e=e^{z_k\mathrm{ad}A_{k,e}}\cdots e^{z_1\mathrm{ad}A_{1,e}}$ satisfies the hypothesis with $s=\sup_e\sum_i\lvert z_i\rvert\lVert\mathrm{ad}A_{i,e}\rVert$. NUMERICAL (script §F): $s=0.02$: $\lVert L'-L\rVert=0.0241\le0.539$.

### R2.2 Gauge-invariant local pieces (Neumann decomposition)

DERIVED. (i) $\lVert\tfrac{1-\gamma_\mu}2T_\mu+\tfrac{1+\gamma_\mu}2T^\dagger_\mu\rVert=1$ (orthogonal projections commuting with the unitary $T_\mu$), so $\lVert D_W\rVert\le8+\lvert m\rvert$, $\lVert L\rVert\le9+\lvert m\rvert<10$.
(ii) $T:=1-L/c$. $\lVert T\psi\rVert^2=\lVert\psi\rVert^2-\tfrac2c\mathrm{Re}\langle\psi,L\psi\rangle+\tfrac1{c^2}\lVert L\psi\rVert^2\le(1-\tfrac2{cM}+\tfrac{100}{c^2})\lVert\psi\rVert^2$, so $\lVert T\rVert\le(1-\tfrac1{100M^2})^{1/2}\le1-\epsilon$. Under Lemma A with $s\le s_0$: $\lVert T'\rVert\le1-\epsilon+\tfrac{96R_0}{c}=1-\epsilon'$.
(iii) $\det L=c^{12V}\det(1-T)=c^{12V}\exp(-\sum_{k\ge1}\tfrac1k\mathrm{Tr}\,T^k)$; $T^\dagger=\gamma_5T\gamma_5$ gives $\mathrm{tr}[T^k(x,x)]\in\mathbb R$; $\det L=\mathcal W_f^2>0$. Hence
$$F(U)=6V\log c+\sum_{x\in\Lambda}\sum_{k\ge1}\tau_{x,k}(U),\qquad\tau_{x,k}(U):=-\frac1{2k}\,\mathrm{tr}_{\mathbb C^{12}}\big[T(U)^k(x,x)\big],$$
absolutely convergent, $\lvert\tau_{x,k}(U)\rvert\le\tfrac6k(1-\epsilon)^k$ for real $U$, and $\lvert\tau_{x,k}\rvert\le b_k:=\tfrac6k(1-\epsilon')^k$ on the complex domain of Lemma A with $s\le s_0$ ($\tau_{x,k}$ is a polynomial in the entries of the link matrices and their inverses).
(iv) $\tau_{x,k}$ is gauge invariant ($L\mapsto\mathcal G L\mathcal G^{-1}$, $\mathcal G$ site-diagonal) and `LocalOn` $\Omega_k(x):=\bigcup\{\text{cells }c':\lvert c'-c(x)\rvert_\infty\le\lfloor k/2\rfloor\}$: $T(y,y')\ne0$ only for $y'=y$, $y'=y\pm\hat\mu$ or $c(y')=c(y)$; a closed $k$-step chain from $x$ stays in cells at distance $\le\lfloor k/2\rfloor$; hopping entries use the link between two visited sites, cell entries use forest links of a visited cell. $\Omega_k(x)$ is a box of side $w_k:=3(2\lfloor k/2\rfloor+1)\le6k$ sites.

### R2.3 Lemma 1 (first and second jets of a gauge-invariant functional)

DERIVED. $\Psi$ real, gauge invariant, $C^2$ near $\mathbf 1$. (i) $D\Psi(\mathbf 1)=0$: constant gauge $g$ gives $D\Psi(\mathbf 1)[\mathrm{Ad}_gA]=D\Psi(\mathbf 1)[A]$; $\int_{SU(2)}\mathrm{Ad}_g\,dg=0$ on $\mathfrak{su}(2)$ (its range consists of $\mathrm{Ad}$-invariant vectors, i.e. of the centre). (ii) $H_\Psi[A,A']:=\partial_s\partial_{s'}\Psi(e^{sA+s'A'})\rvert_0=\mathrm{leftDerivs}\,\Psi\,[A,A']\,\mathbf 1$ (the Baker–Campbell–Hausdorff correction multiplies $D\Psi(\mathbf 1)$). (iii) $H_\Psi[\mathrm{Ad}_gA,\mathrm{Ad}_gA']=H_\Psi[A,A']$; $H_\Psi[d\omega,A]=0$ for $(d\omega)_{(x,\mu)}=\omega_x-\omega_{x+\hat\mu}$ (differentiate $\Psi(g\cdot e^{sA})=\Psi(e^{sA})$, $g_x=e^{r\omega_x}$, in $r,s$ at $0$ and use (i)).

### R2.4 Lemma G (axial gauge on a box)

DERIVED. $Y=\prod_{i=1}^4[a_i,a_i+\ell_i]\cap\mathbb Z^4$ embedded in the torus ($\ell_i<n$), $\lvert Y\rvert_1:=\sum_i\ell_i$; $\gamma_x$ the path from $a$ to $x$ along axis $1$, then $2$, $3$, $4$; $g_x:=\mathrm{hol}_U(\gamma_x)$, $U^g_{(x,\mu)}:=g_xU_{(x,\mu)}g_{x+\hat\mu}^{-1}$. If $\mathrm{ch}(U_p)\le t$ for all plaquettes $p\subset Y$, then for every link $e\subset Y$: $U^g_e$ is a product of at most $\lvert Y\rvert_1$ conjugates of plaquette holonomies in $Y$, $\mathrm{ch}(U^g_e)\le\lvert Y\rvert_1t$, and $U^g_e=e^{B_e}$ with $\lvert B_e\rvert\le\tfrac\pi2\lvert Y\rvert_1t$.
Proof. $U^g_e=\mathrm{hol}(\gamma_x\cdot e\cdot\gamma_{x+\hat\mu}^{-1})$. $\mu=4$: trivial loop. $\mu=3$: the loop is a conjugate of the boundary $W_h$ of a $1\times h$ ladder in the $(3,4)$-plane, $h=x_4-a_4$; with $c^{(h)}$ the column of height $h$ and $P_h$ the plaquette holonomy at height $h-1$, $W_h=c^{(h-1)}P_h(c^{(h-1)})^{-1}W_{h-1}$, $W_0=1$. $\mu=2$, $\mu=1$: product of two, resp. three, conjugated ladders, total length $\le\ell_2+\ell_3+\ell_4$. Subadditivity and conjugation invariance of $\mathrm{ch}$, then 0.4. $\square$
Linear version: for a $\mathfrak g$-valued $1$-form $C$ on $Y$, $C-d\omega_C=\mathcal K(dC)$, where $(\mathcal Kf)_e$ is the signed sum of $f_p$ over the ladders of $e$; $\lvert(\mathcal Kf)_e\rvert\le\lvert Y\rvert_1\sup_p\lvert f_p\rvert$.

### R2.5 Quadratic completion and remainder

DERIVED. $\Psi$ gauge invariant, `LocalOn` a box $Y$, real-analytic. $\mathcal F^U_p:=\mathrm{Ad}(\mathrm{hol}_U(\gamma_{x_p}))\,\mathcal F(U_p)$ (October `Slot.eval` with walk $\gamma_{x_p}$), and
$$\mathcal Q_\Psi(U):=\tfrac12H_\Psi\big[\mathcal K\mathcal F^U,\mathcal K\mathcal F^U\big],\qquad\rho_\Psi:=\Psi-\Psi(\mathbf 1)-\mathcal Q_\Psi .$$
$\mathcal Q_\Psi$ is a finite sum of `Invariant` 2-slot atoms anchored at $a$, gauge invariant (R2.3 (iii)), `LocalOn Y`; $\mathcal F^{e^C}=dC+O(\lvert C\rvert^2)$ and $H_\Psi[C,C]=H_\Psi[\mathcal KdC,\mathcal KdC]$ give $\mathcal Q_\Psi(e^C)=\tfrac12H_\Psi[C,C]+O(\lvert C\rvert^3)$; hence
$$\rho_\Psi(e^C)=O(\lvert C\rvert^3)\quad(C\to0),\qquad\rho_\Psi(\mathbf 1)=0,\qquad D^2[A\mapsto\rho_\Psi(e^A)](0)=0 .$$

### R2.6 Proposition (derivative bounds in the October weights)

Hypotheses. $Y$ a box as in R2.4, $o\in Y$, $d:=\max_{x\in Y}\mathrm{sep}(x,o)$, $n_Y:=2\lvert Y\rvert_1+4$. $\Psi$ real, gauge invariant, `LocalOn Y`. $(\mathrm A_{s_0,b})$: for every $k\le r$, real $U$, real $A_1,\dots,A_k$, the function $z\mapsto\Psi(e^{z_kA_k}\cdots e^{z_1A_1}U)$ extends holomorphically to a neighbourhood of $\{z\in\mathbb C^k:\sup_{e\subset Y}\sum_i\lvert z_i\rvert\lVert\mathrm{ad}A_{i,e}\rVert\le s_0\}$ with modulus $\le b$ there. $0<s_0\le1$, $0<t\le1$, $q\ge1$, $r\ge6$.
Conclusion. For every $U$ with $\mathrm{Healthy}_t(Y,U)$, every $0\le k\le r$, all $A_1,\dots,A_k$ with $\lvert A_{i,e}\rvert\le t(1+\mathrm{sep}(e,o))^q$:
$$\big\lvert\mathrm{leftDerivs}\,\rho_\Psi\,[A_1,\dots,A_k]\,U\big\rvert\ \le\ b\,\Gamma(Y)\,t^3,\qquad\Gamma(Y):=\Big[\Big(\frac{2r}{s_0}\Big)^r+\frac{16\lvert Y\rvert_1^2(2n_Y)^r}{s_0^2}\Big]\max\Big\{(1+d)^q,\frac\pi2\lvert Y\rvert_1\Big\}^r .$$
Proof. Write $\alpha_i:=\sup_{e\subset Y}\lvert A_{i,e}\rvert$, so $\lVert\mathrm{ad}A_i\rVert_\infty=2\alpha_i$.
1. Cauchy's inequalities on a polydisc (Hörmander, *An Introduction to Complex Analysis in Several Variables*, Thm 2.2.7: $g$ holomorphic near $\prod\{\lvert z_i\rvert\le\varrho_i\}$, $\lvert g\rvert\le b$ there $\Rightarrow\lvert\partial_{z_1}\cdots\partial_{z_k}g(0)\rvert\le b/\prod\varrho_i$) with $\varrho_i=s_0/(2k\alpha_i)$: at every real $U$, $\lvert D^k\Psi(U)[A_1..A_k]\rvert\le b(2k/s_0)^k\prod\alpha_i$. In particular $\lvert H_\Psi[A,A']\rvert\le h\,\alpha\alpha'$, $h:=16b/s_0^2$.
2. $\mathcal F^U_p=\Pi_{\mathfrak g}\tfrac12(w-w^{-1})$, $w=\mathrm{hol}\cdot U_p\cdot\mathrm{hol}^{-1}$ a word of $\le n_Y$ letters in $SU(2)$. Each ordered left derivative hits one letter: $\lVert D^Iw^{\pm1}\rVert_{\rm op}\le n_Y^{\lvert I\rvert}\prod_{i\in I}\alpha_i$, so $\lvert D^I\mathcal F^U_p\rvert\le n_Y^{\lvert I\rvert}\prod_{i\in I}\alpha_i$ ($\lvert I\rvert\ge1$), $\lvert\mathcal F^U_p\rvert\le\mathrm{ch}(U_p)\le2$. Leibniz over $I\subseteq\{1..k\}$ and $\lvert\mathcal Kf\rvert_\infty\le\lvert Y\rvert_1\sup\lvert f\rvert$: at every real $U$, $k\ge1$: $\lvert D^k\mathcal Q_\Psi(U)[A_1..A_k]\rvert\le h\lvert Y\rvert_1^2(2n_Y)^k\prod\alpha_i$.
3. $k\ge3$: $\lvert D^k\rho_\Psi(U)\rvert\le b[(2k/s_0)^k+16\lvert Y\rvert_1^2(2n_Y)^k/s_0^2]\prod\alpha_i$ and $\prod\alpha_i\le t^3(1+d)^{qk}$.
4. $k\le2$: $\rho_\Psi$ is gauge invariant and `LocalOn Y`, and $\mathrm{leftDerivs}\,\rho_\Psi\,l\,(g\cdot V)=\mathrm{leftDerivs}\,\rho_\Psi\,l^g\,V$ with $(A^g)_e=\mathrm{Ad}(g_x^{-1})A_e$; by Lemma G take $U\rvert_Y=e^{B}$, $\lvert B\rvert_\infty\le\tfrac\pi2\lvert Y\rvert_1t$ (healthy $\Rightarrow$ $\mathrm{ch}(U_p)\le t$ for $p\subset Y$). $\psi(u):=\partial_{z_1}..\partial_{z_k}\rho_\Psi(e^{z_kA_k}\cdots e^{z_1A_1}e^{uB})\rvert_{z=0}$ vanishes to order $3-k$ at $u=0$ (R2.5, Baker–Campbell–Hausdorff); Taylor's formula with Lagrange remainder: $\lvert\psi(1)\rvert\le\tfrac1{(3-k)!}\sup_{[0,1]}\lvert\psi^{(3-k)}\rvert$, and $\psi^{(3-k)}(u)$ is a third-order ordered left derivative of $\rho_\Psi$ at the real configuration $e^{uB}$ in the directions $(B,..,B,A_1,..,A_k)$. Steps 1–2 at order three: $\lvert D^k\rho_\Psi(U)\rvert\le b[216/s_0^3+16\lvert Y\rvert_1^2(2n_Y)^3/s_0^2](\tfrac\pi2\lvert Y\rvert_1t)^{3-k}\prod\alpha_i$.
5. $r\ge6$, $s_0\le1$, $t\le1$: both cases are $\le b\,\Gamma(Y)\,t^3$. $\square$

### R2.7 The near family and the inequality with the allowance

DERIVED. Labels $(x,k)$, $x\in\Lambda$, $1\le k\le k_1:=\max\{k:w_k\le2B+1\}$; address $(x\in\Omega_k(x))$; $E_{x,k}:=\rho_{\tau_{x,k}}$ (R2.5 with $Y=\Omega_k(x)$, anchor of the atoms the minimal corner). Then:
- `Regular` (c1), `at_flat` and `vanish` (c2, with identically vanishing log-Hessian) hold; $(\mathrm A_{s_0,b_k})$ holds by Lemma A and R2.2 (iii).
- $\mathrm{cov}_B(\Omega_k(x))=1$ for $k\le k_1$ (the box lies in one $B$-ball; `Fits.sizeT`: $100(B+1)\le n$), and $10\,d<n$.
- $\lvert Y\rvert_1\le4w_k$, $n_Y\le8w_k$, $d\le w_k$, $w_k\le6k$: $\Gamma(\Omega_k(x))\le512\,(64\pi r)^r s_0^{-r}\,(6k)^p$, $p:=(q+1)r+2$.
- $\sum_{k\ge1}k^ne^{-\epsilon'k}\le2\,n!/\epsilon'^{\,n+1}$ (unimodal summand: sum $\le$ integral plus maximum). Hence, for every site $x$,
$$\sum_{k\le k_1}e^{\kappa\,\mathrm{cov}_B(\Omega_k(x))}\,b_k\,\Gamma(\Omega_k(x))\,t^3\ \le\ e^{\kappa}\,\bar S_{q,r}\,t^3,\qquad\bar S_{q,r}:=\frac{3072\,(64\pi r)^r\,6^{p}}{s_0^{\,r}}\cdot\frac{2\,(p-1)!}{\epsilon'^{\,p}} .$$
- Comparison with the allowance ($N_0\ge1$ a fixed share; $x:=\log\hat\beta_m$):
$$e^{\kappa_j}\bar S_{q_j,r_j}\,t_m^3\le\frac{\hat g_m^{11/5}}{N_0}\iff\frac25x-3(\log x)^2\ \ge\ \log\big(N_0\,e^{\kappa_j}\bar S_{q_j,r_j}\big),$$
since $t_m^3/\hat g_m^{11/5}=\hat\beta_m^{-2/5}e^{3(\log\log\hat\beta_m)^2}$. The left side is increasing for $x\ge70$ and unbounded: for fixed stage constants $(q,r,\kappa)$ the inequality holds for all $\hat\beta_m\ge\beta_\star(q,r,\kappa,N_0)$. FORMAL counterpart: `late_cubic C` : $\forall^\infty x,\ C\,t(x)^3\le\hat g(x)^{11/5}$ (`YM/UVNext/COUPLING_RESET/Precision.lean:71`).
- Values (script §E, $N_0=64$): $s_0=7.54\cdot10^{-7}$, $\epsilon'=6.05\cdot10^{-10}$;

| $(q,r,\kappa)$ | $p$ | $\log_{10}\bar S_{q,r}$ | $\log\beta_\star$ |
|---|---|---|---|
| $(2,6,1)$ | 20 | 276.0 | 2037 |
| $(2,6,100)$ | 20 | 276.0 | 2299 |
| $(2,8,1)$ | 26 | 363.5 | 2568 |
| $(3,6,1)$ | 26 | 344.1 | 2451 |

- Along a calendar the stage constants vary with $j=J(m)$; the inequality at every level is the condition $\hat\beta_m\ge\beta_\star(q_j,r_j,\kappa_j,N_0)$. FORMAL: `Paid.pays : betaEntry (J (m+1)) ≤ hatBeta m` (`YM/Price/Intent.lean:154`) is the October clause of this type; the existence statement `bally` quantifies over an arbitrary initial `Delays` $T_0$ and all larger ones (digest 03 §9.4). OPEN: that the October choice of `betaEntry` dominates $\beta_\star$.

### R2.8 What R2.7 does not give (OPEN)

- (O2.1) Far part. $F-6V\log c-\sum_x\sum_{k\le k_1}\tau_{x,k}=\sum_x\sum_{k>k_1}\tau_{x,k}$ has per-site size $\le\sum_{k>k_1}\tfrac6k(1-\epsilon)^k$ and is not decomposed here into labels satisfying (c1)–(c4). For $k>k_1$ the supports $\Omega_k(x)$ have $\mathrm{cov}_B(\Omega_k)\le\lceil w_k/(2B+1)\rceil^4$, and $\sum_ke^{\kappa\lceil w_k/(2B+1)\rceil^4}(1-\epsilon')^k$ is not bounded uniformly in the volume; the entrywise walk expansion of $T^k(x,x)$ is not absolutely convergent by the row-sum test (row sum of the entry norms of $T$: $1+(4-m+\tfrac{79}{81})/c>1$). Missing statement (H-far): a family of real gauge-invariant $\Phi^{\rm far}_i$ with addresses $(o_i\in X_i)$, $\sum_i\Phi^{\rm far}_i=\sum_x\sum_{k>k_1}(\tau_{x,k}-\tau_{x,k}(\mathbf 1))-(\text{2-slot atoms})$, satisfying (c1), (c2) and $\sup_x\sum_{i:o_i=x}e^{\kappa\,\mathrm{cov}_B(X_i)}b_i\le\hat g_m^{11/5}/N_0$.
- (O2.2) (c3) fails for the family $\{E_{x,k}\}$ (R1(d1)); it holds for the subgroup preserving the cells, the forest and the temporal sign.
- (O2.3) (c5).
- (O2.4) Loop budget of the collected $\mathcal Q_{\tau_{x,k}}$: atom lengths $\le2\lvert Y\rvert_1+8\le24(k+1)$, magnitudes $\le\tfrac12h_k(18\lvert\Omega_k\rvert)^2$, $h_k=16b_k/s_0^2$; the weighted sum is finite if $24\,\sigma_j<\epsilon'$; (b2) and site-independence are not established (R1(d1)).
- (O2.5) (H-gap-$L$) of R2.0, and the operator $L$ at levels below the bare one (R4.2).

### R2.9 Why (N4) is not used

DERIVED (format). (N4) bounds Taylor coefficients of $\partial_{e,b}F$ in a commuting chart about a fixed base configuration; the pieces $z_{e,b}\int_0^1\partial_{e,b}F(tz)\,dt$ of `det` (15) are functions of chart coordinates, depend on all links, and are not gauge-invariant functions on `Config`. (c1) requires each $E_i$ gauge invariant and `LocalOn` a finite $X_i$. No family satisfying (c1) is obtained from (N4) without a gauge-covariant localization such as R2.2.

---

## R3. Second-order part of $F$ and the coupling recursion

### R3.1 October one-loop objects

In R3 the letter $t$ is the external momentum parameter of the October prescription ($p=te_0$); the threshold is $t_m$.

FORMAL (`YM/PCalc/Loop.lean:46-51,62-71,110`; digest 05 §3.3, §4):
$$\mathrm{thermal}(u)=\mathrm{loop}_R(U_{\rm cl}(u))+\tfrac12\log\det\mathrm{hessian}(u)-\log\prod_iJ(\rho(u)_i),\qquad\mathrm{draft}_\alpha(u)=\alpha\,\mathrm{secondTerm}_q(T;e^u)+\mathrm{loop}_T(e^u),$$
$U_{\rm cl}(u)=\mathrm{lifting}(\mathrm{represent}\,u,\rho(u))$; `FiniteBound.wave_price`: $\lvert D^2\mathrm{thermal}(0)[W]-D^2\mathrm{draft}_\alpha(0)[W]\rvert\le\lvert\Lambda_c\rvert\Theta\Lambda e^{-\gamma c}$ on plane-wave pairs; `kinetic`: $\lvert\alpha_{N,m}+s_G\log L_m\rvert+1\le d_{J(m+1)}$; `Move.δ`: $\lvert\beta(m)-\beta(m+1)-\alpha_{N,m}\rvert\le1$. Lattice figure `amena` $=\tfrac12(\text{vector})-(\text{ghost})$; `alphaPay` $=(2\pi)^{-4}\int\mathrm{Re}\,\kappa$, $\kappa(k)=\tfrac12\partial_t^2\rvert_0F_{(1,b),(1,b)}(te_0;k)$; continuum integrand and shell integral (`YM/Next/STATIONARY/OneLoop/Bubbles.lean:125`, `MomentumIntegral.lean:200,270,282,292,326`), $0<\mu\le1$:
$$P_G(k)=4C_G\Big(\frac{k_1^2}{\lvert k\rvert^6}-\frac{4k_1^2k_0^2}{\lvert k\rvert^8}-\frac1{\lvert k\rvert^4}\Big),\qquad\int_{\mu<\lvert k\rvert\le1}\Big(\frac1{\lvert k\rvert^4},\frac{k_i^2}{\lvert k\rvert^6},\frac{k_i^2k_j^2}{\lvert k\rvert^8}\Big)d^4k=\Big(1,\frac14,\frac1{24}\Big)2\pi^2\log\mu^{-1}\ (i\ne j),$$
$$\frac1{(2\pi)^4}\int_{\mu<\lvert k\rvert\le1}P_G=-s_G\log\mu^{-1}.$$

### R3.2 Where $F$ enters (sign, factor $\tfrac12$)

- DERIVED (bookkeeping on the definitions; no statement about the October proof). $\mathrm{push}_\beta(\varrho\,e^{F})(V)=\int\mathrm{density}_\beta(U,V)\,\varrho(U)\,e^{F(U)}d\mu(U)$ (`YM/RG/Block.lean:77`). Reading `thermal` as the $\beta^0$ part of $-\log$ of the Gaussian evaluation of the push at the stationary configuration (digest 05 §3.3), a $\beta$-independent factor $e^{F}$ in the integrand changes it to
$$\mathrm{thermal}^F(u):=\mathrm{thermal}(u)-F(U_{\rm cl}(u))=\mathrm{loop}_R+\tfrac12\log\det\mathrm{hessian}-\log\prod J-\tfrac12\mathrm{Tr}\,\mathrm{Log}\,L(U_{\rm cl}(u)).$$
  Figure: $\tfrac12(\text{vector})-(\text{ghost})-\tfrac12(\text{fermion})$, "fermion" $=$ figure of $\log\det L$ for the four-component adjoint operator; the factor $\tfrac12$ is $\mathrm{Pf}(CL)/\mathrm{Pf}C=(\det L)^{1/2}$ (N2); the sign is opposite to that of the vector term because the fermionic factor multiplies the density.
- DERIVED. $U_{\rm cl}(0)=\mathbf 1$ (`lifted`, `Critical`: `YM/PCalc/Chart.lean:63,88-91`) and Lemma 1 (i): $D^2(F\circ U_{\rm cl})(0)[W,W']=H_F[\dot U_{\rm cl}W,\dot U_{\rm cl}W']$, $\dot U_{\rm cl}:=DU_{\rm cl}(0)$.
- OPEN (O3.1). That the October step with input $\varrho\,e^F$ holds with `FiniteBound` for $\mathrm{thermal}^F$ in place of `thermal` (the role of `thermal` in the proof of the step was not read: digest 03 §11).

### R3.3 Continuum integrand of the adjoint Majorana loop

DERIVED. Field $A_\mu(x)\in\mathfrak g$ (October colour norm), $\nabla_\mu=\partial_\mu+\mathrm{ad}A_\mu$ (continuum form of $T_\mu$), Hermitian $\gamma_\mu$, $\gamma\!\cdot\!k:=\sum_\mu\gamma_\mu k_\mu$, $S(k)=(i\,\gamma\!\cdot\!k)^{-1}=-i\,\gamma\!\cdot\!k/k^2$ (continuum symbol of $D_W$ at $m=0$, `olp:105-110`), $\mathcal A:=\gamma_\mu\,\mathrm{ad}A_\mu$, $t_b:=\mathrm{ad}(e_b)$, $\mathrm{tr}(t_at_b)=-C_G\delta_{ab}$ (`Bubbles.lean:14`).
$$-\tfrac12\mathrm{Tr}\log(\gamma\!\cdot\!\partial+\mathcal A)\Big\rvert_{A^2}=+\tfrac14\mathrm{Tr}[S\mathcal AS\mathcal A]=\frac12\int\!\frac{d^4p}{(2\pi)^4}A^a_\mu(-p)\,\Pi^{ab}_{\mu\nu}(p)\,A^b_\nu(p),$$
$$\Pi^{ab}_{\mu\nu}(p)=\frac12\int\!\frac{d^4k}{(2\pi)^4}\mathrm{tr}\big[S(k)\gamma_\mu t_aS(k+p)\gamma_\nu t_b\big]=\frac{C_G\delta_{ab}}2\int\!\frac{d^4k}{(2\pi)^4}\frac{4\,[k_\mu(k+p)_\nu+k_\nu(k+p)_\mu-\delta_{\mu\nu}\,k\cdot(k+p)]}{k^2(k+p)^2},$$
using $\mathrm{tr}[\gamma_\alpha\gamma_\mu\gamma_\beta\gamma_\nu]=4(\delta_{\alpha\mu}\delta_{\beta\nu}-\delta_{\alpha\beta}\delta_{\mu\nu}+\delta_{\alpha\nu}\delta_{\mu\beta})$ (script §A). The unit-metric Maxwell form $\tfrac12\sum_{\mu<\nu}\lvert\partial_\mu A_\nu-\partial_\nu A_\mu\rvert^2$ has $\Pi_{11}(te_0)=t^2$; the coefficient $\alpha$ of a quadratic form is $\tfrac12\partial_t^2\Pi_{11}(te_0)\rvert_0$ (October prescription: momentum along axis $0$, both legs along axis $1$, same colour). With $N(k,t)=\dfrac{2k_1^2-k^2-tk_0}{k^2(k^2+2tk_0+t^2)}$, $\Pi_{11}(te_0)=2C_G\int N$ and
$$P_F(k):=2C_G\,[t^2]N(k,t)=2C_G\Big(\frac{8k_1^2k_0^2}{\lvert k\rvert^8}-\frac{2k_1^2}{\lvert k\rvert^6}-\frac{2k_0^2}{\lvert k\rvert^6}+\frac1{\lvert k\rvert^4}\Big)$$
(expansion $\tfrac1{k^2+2tk_0+t^2}=\tfrac1{k^2}[1-\tfrac{2tk_0+t^2}{k^2}+\tfrac{4t^2k_0^2}{k^4}+O(t^3)]$; finite-difference check script §B, relative error $3.5\cdot10^{-9}$). A change of loop-momentum routing changes $P_F$ by $\partial_{k_0}$ of a function homogeneous of degree $-3$, whose shell integral vanishes.

### R3.4 Shell integral and ratio

DERIVED (with the FORMAL shell integrals of R3.1):
$$\frac1{(2\pi)^4}\int_{\mu<\lvert k\rvert\le1}P_F=\frac{2C_G}{16\pi^4}\Big(\frac8{24}-\frac24-\frac24+1\Big)2\pi^2\log\mu^{-1}=+\frac{2C_G}{24\pi^2}\log\mu^{-1}=+\frac2{11}s_G\log\mu^{-1},$$
$$\frac1{(2\pi)^4}\int_{\mu<\lvert k\rvert\le1}(P_G+P_F)=-\frac{9C_G}{24\pi^2}\log\mu^{-1}=-\frac9{11}\,s_G\log\mu^{-1}.$$
Script §C: $S^3$ averages $\tfrac14,\tfrac1{24},\tfrac18$; coefficients $-0.371511$, $+0.067547$; ratio $0.818182$. Consistency with (N6): $\beta=4/g^2$ (digest 13 §1.1), $d\beta/d\log a^{-1}=4\cdot\tfrac{12}{16\pi^2}=\tfrac3{\pi^2}=\tfrac9{11}\cdot\tfrac{11}{3\pi^2}$; $(\tfrac{22}3-\tfrac43)/\tfrac{22}3=\tfrac9{11}$.

### R3.5 Consequences for the October statements

DERIVED, conditional on (O3.1), (O3.2). Per step $\alpha^{\rm SYM}_{N,m}=-\tfrac9{11}s_G\log L_m+O(1)$. The FORMAL clauses containing `slopeConstant` are then to be read with $s'_G:=9C_G/(24\pi^2)$: `hatBeta` (`History.lean:79`) and every level constant of 0.3; `Transfer` (`:226`); `Relays.drift` (`Criteria.lean:90`); `Kin.Planned.kinetic` (`Loop.lean:110`); `floorBeta`, `ceilBeta`, `Drifting`, `gates` (`YM/Shoot/Reach.lean:57-58,70,81`); `alphaBound` (`Precision.lean:87`); `poleSpin` (`MomentumIntegral.lean:326`); `Running` (`History.lean:229`). With $s_G$ unchanged: `Fits.driftSmall` ($d_{J(m+1)}/\log L_m\le J(m+1)^{-2}$, $J\to\infty$) and `Running` are violated by the shift $\tfrac2{11}s_G\log L_m$; `Drifting` alone ($d/\log L\le s_G/4$) and the corridor $[\bar\beta+\tfrac{s_G}2s_m,\bar\beta+2s_Gs_m]$ are not, since $\tfrac2{11}<\tfrac14$ and $\tfrac12<\tfrac9{11}<2$.

### R3.6 Lattice check with a mass regulator

- DERIVED (lattice formula). Abelian background $U_{(x,1)}=\exp(\epsilon\cos(tx_0)\,\mathrm{ad}\,e_b)$, other links $\mathbf 1$; $\mathrm{ad}\,e_b$ has eigenvalues $0,\pm2i$ ($\sum q^2=8=C_G$). $D_0(k)=\mu+\sum_\nu(1-\cos k_\nu)+i\sum_\nu\gamma_\nu\sin k_\nu$, $G=D_0^{-1}$, $\partial_1D_0=\sin k_1+i\gamma_1\cos k_1$. Second order in $\epsilon$ of $-\tfrac12\mathrm{Tr}\log D_W$ per site: $-\tfrac{\epsilon^2C_G}8[\int\mathrm{tr}(G\,\partial_1^2D_0)-\int\mathrm{tr}(G\,\partial_1D_0\,G(\cdot+te_0)\,\partial_1D_0)]$; the first integral equals the second at $t=0$ (integration by parts, $\partial_1G=-G\,\partial_1D_0\,G$); matching with $\alpha\,\epsilon^2\hat t^{\,2}/4$, $\hat t^{\,2}=2-2\cos t$, and letting $t\to0$:
$$\alpha^{W}_F(\mu)=\frac{C_G}4\int_{[-\pi,\pi]^4}\frac{d^4k}{(2\pi)^4}\,\mathrm{tr}\big[G\,\partial_1D_0\,(\partial_0^2G)\,\partial_1D_0\big],\qquad\partial_0^2G=2G\,\partial_0D_0\,G\,\partial_0D_0\,G-G\,\partial_0^2D_0\,G .$$
- NUMERICAL (script §D). Integration-by-parts identity: relative defect $<10^{-8}$. Naive fermions (Wilson parameter $0$, sixteen species): $[\alpha(0.1)-\alpha(0.2)]/(16\cdot\tfrac{2C_G}{24\pi^2}\log2)=1.026$. Wilson fermions, $\mu=0.1\cdot2^{-i}$, $i=0..5$: two-point slopes over $\tfrac{2C_G}{24\pi^2}$: $1.263,1.213,1.148,1.095,1.057$; least-squares fit of $\alpha^W_F(\mu)=a\log\mu^{-1}+c+d\,\mu\log\mu^{-1}+e\,\mu$: $a/\tfrac{2C_G}{24\pi^2}=0.99987$ (six masses), $0.99876$ (five smallest). The fit model is an assumption.
- This check concerns the regulator $\mu$ in $D_W$, not the operator $L=D_W+Q^\dagger Q$.

### R3.7 OPEN

- (O3.2) Lattice identification for the actual step: with $\kappa_F^{(L)}$ the figure of $-\tfrac12\log\det(D^{(m+1)}+Q_L^\dagger Q_L)$ at the flat configuration composed with $\dot U_{\rm cl}$, the analogues of `Waves1`, `Waves2`, `HorizCalc` (digest 05 §4.2–4.4): $\exists D\ge0$ independent of the block factor $L$: $\lvert(2\pi)^{-4}\int\mathrm{Re}\,\kappa^{(L)}_F-\tfrac2{11}s_G\log L\rvert\le D$. Not proved; (N6) keeps $c_W-c_{\rm coarse}$ unevaluated at fixed factor $3$.
- (O3.3) The operator $D^{(m+1)}$ at levels $m+1<N$ (R4.2) and isotropy of the zeroth moment for the actual averaging (R1(b), R1(d1)).
- (O3.4) Re-derivation of `Kin.Planned`, `geared`, `pouring` (digest 05 §4.4) with $\mathrm{thermal}^F$.

---

## R4. Parts of the one-step output that are not functionals of the gauge field

### R4.1 Exact output of one fermion step

NOTE (N5; `gap:159-170`): conditional fine mean $\sqrt3\,GQ^\dagger\chi$, covariance $GC^{-1}$, $D'(U)=3-3Q(U)G(U)Q(U)^\dagger$, $G=L^{-1}$. NOTE (`olp:379-389`): $(D')^{-1}=\tfrac13+\tfrac13QD_W^{-1}Q^\dagger$ where $D_W^{-1}$ exists.

### R4.2 Structure under the gauge push

- DERIVED. If the level-$(m+1)$ joint density is $\varrho(U)\exp[-\tfrac12\psi^TCD_W(U)\psi]$, then with (N5) and the October kernel,
$$\varrho_m(V,\chi)=3^{-6V_c}\int d\mu(U)\,\mathrm{density}_\beta(U,V)\,\varrho(U)\,e^{F(U)}\exp\big[-\tfrac12\chi^TCD'(U)\chi\big]\ \in\ \textstyle\bigwedge^{\rm even}(\mathbb R^{12V_c}).$$
  FORMAL: `push` is defined for functions with values in a real normed space, `push_integral` for a complete one (`Block.lean:77-79`; `YM/RG/Push.lean:37`); the right side is `push` of an algebra-valued function. `Rep.eval` is real-valued (`History.lean:179`).
- DERIVED. If the scalar part $\varrho_m(V,0)\ne0$, then in the commutative algebra $\bigwedge^{\rm even}$ (finite nilpotent series for $\log$)
$$\varrho_m(V,\chi)=\varrho_m(V,0)\exp\Big[-\tfrac12\chi^TC\bar D(V)\chi+\tfrac18\mathrm{Cov}_V\big(\chi^TCD'\chi,\chi^TCD'\chi\big)+\dots\Big],\qquad\bar D(V)=\mathbb E_V[D'(U)],$$
$\mathbb E_V$ the normalized (possibly signed) measure $\propto\mathrm{density}_\beta(U,V)\varrho(U)e^{F(U)}d\mu(U)$. Generated at later steps: (i) a bilinear kernel $\bar D(V)$ that is not $D_W(V)$; (ii) even terms of every degree $\ge4$ (NOTE C07, digest 13 §7: generated four-gluino bound $48C_0S_\gamma^5g^2$); (iii) the next fluctuation operator $\bar D+Q^\dagger Q$ and its determinant, for which (N1) is not available (NOTE, digest 13 §5 item 5: "In general $D_{{\rm out},*}$ is not $D^{\rm cov}_{j+1}(\bar U)$").
- DERIVED (what persists for $0\le m\le1/M$ at fixed $U$). $D'^\dagger=\gamma_5D'\gamma_5$ (from $L^\dagger=\gamma_5L\gamma_5$, $Q\gamma_5=\gamma_5Q$). For $m>0$: $\mathrm{Re}D_W\ge m$ (`gap` (5)), $K:=QD_W^{-1}Q^\dagger$ has $\mathrm{Re}K\ge0$, $D'^{-1}=\tfrac13(1+K)$ (Woodbury identity for $L^{-1}$), so $\mathrm{Re}\langle\chi,D'\chi\rangle=\mathrm{Re}\langle D'\chi,D'^{-1}D'\chi\rangle\ge\tfrac13\lVert D'\chi\rVert^2$; by continuity in $m$ also at $m=0$. Hence $\mathrm{Re}D'\ge\tfrac13D'^\dagger D'\ge0$, and $\mathrm{Re}\,\bar D(V)\ge0$ whenever $\mathbb E_V$ is a positive measure. No lower bound uniform in $U$ follows; for $m<0$ nothing is claimed.

### R4.3 Smallest extension of `Rep` (all items OPEN)

A structure $R^+=(R;\ \mathsf D,\ \mathsf m,\ \mathsf z;\ E^{\psi},K^{\psi};\ h)$ on the level-$m$ lattice with
$$R^+.\mathrm{eval}(U,\chi)=\exp\Big(v\lvert\Lambda\rvert-\mathrm{inChannels}(\beta,U)-\tfrac12\chi^TC\,[\mathsf z\,\mathsf D(U)+\mathsf m]\,\chi-\sum_i\mathbf 1_{\mathrm{Healthy}}(E_i(U)+E^\psi_i(U,\chi))\Big)\cdot\sum_{b}\prod_{i\in b}(K_i+K^\psi_i)(U,\chi):$$
1. $\mathsf D(U)(x,y)=\sum_k d_k\otimes\mathrm{Ad}(\mathrm{travel}(U,x,w_k))$, $d_k\in M_4(\mathbb C)$, walks $w_k$; bound $\sum_k\lVert d_k\rVert e^{\sigma\lvert w_k\rvert}\le C$; $C\mathsf D$ skew, $\mathsf D^\dagger=\gamma_5\mathsf D\gamma_5$; normalization of the flat symbol $\widehat{\mathsf D}(p)$: $\widehat{\mathsf D}(0)=0$, $\partial_{p_\mu}\widehat{\mathsf D}(0)=i\gamma_\mu$ (analogue of `metric_zero`, `loop_jets`).
2. One relevant scalar $\mathsf m$ (dimension one: factor $L_m$ per step in lattice units) and one marginal normalization $\mathsf z$; NOTE (`olp:423-433`): "The Wilson mass is allowed and receives additive relevant renormalization. No axial Ward identity removes it"; further channels allowed by the thermal symmetry and the asymmetric block (NOTE C13, digest 13 §7: $6$ mass and $40$ kinetic channels).
3. $E^\psi_i,K^\psi_i$ with values in $\bigwedge^{\rm even}$ of the Grassmann variables on $X_i$, resp. $Y_i$, no scalar and no normalized quadratic part; norm: Grassmann coefficient norm of radius $h$ (NOTE C10, `joint_density_norm.md` (1)–(6), digest 13 §4) composed with (c4) in the gauge argument; budgets as functions of $\hat g_m$.
4. One-step statement: `Lawful`$^+$ at level $m+1$ $\Rightarrow$ `Lawful`$^+$ at level $m$ with the level-$m$ constants and the same $h$; two-parameter selection of $(\beta_N,m_N)$ such that $\beta(0)=\bar\beta$ and $\mathsf m$ stays in the domain of the gap.

October definitions without analogue (FORMAL): `Rep.eval : Config G n → ℝ` (`History.lean:179`); `Activities.E K : ℕ → Config G n → ℝ`, `KBound`, `supBounds` (`Activities.lean:65-66,102`; `Masks.lean:164`); a Berezin block kernel next to `StepData.density` (`Block.lean:71`); `scalar`, `contrast`, `residual` — one real unknown $d$ and $v$ from two positive real numbers (`Reset.lean:50-65`); `Curve` over a subset of $\mathbb R$, `Issues.initial` parametrized by $\beta$ alone, `narrow` (one-dimensional intermediate value theorem) (`Criteria.lean:51-57,99-101`; `Reach.lean:18`); `Starter.raw : eval = bare β` (`Criteria.lean:95`); normalizations of a fermion kernel (none; `metric_zero`, `loop_jets` only).
Project candidates (NOTE; none proves item 4): C10 norm and contraction $\lVert\mathbb EF(T\chi+\zeta)\rVert_{h'}\le\lVert F\rVert_{\lVert T\rVert h'+\sqrt M}$ (digest 13 §4); C11 small-field integration with output bound $c_Gg^{5/8}+c_Hg^{7/8}+2C_F\epsilon_F$ at fermion radius $2$ and support exponent $a$ from input radius $h$ and exponent $1024a$, "not claimed to lie in the same small input ball at the next step" (digest 13 §5); C12 complement for inputs with $(\epsilon_V,B_V)$, mass domain $\lvert m\rvert\le1/(8M_f)$ (digest 13 §6); C13 extraction of $68$ channels with bounded remainder, "not an improvement of its engineering dimension or a next-step contraction" (digest 13 §7).

---

## R5. Sign

Positivity uses in the October step (pointers reopened at the cited lines), and their status for (P) the density multiplied at each step by the positive lifted factor $\mathcal W_f=e^{F}$, $-6\log M\le F/V\le6\log10$ (N2), and (S) the density multiplied by the signed $\mathrm{Pf}(CD_W)/\mathrm{Pf}C$ at $-1/M\le m<0$ (NOTE `det:31-32`: no positivity assertion; digest 13 §8.13, G27).

| # | use | FORMAL pointer | (P) | (S) |
|---|---|---|---|---|
| U1 | kernel: $\mathrm{density}\ge0$, $\int\mathrm{density}_\beta(U,\cdot)=1$ | `Block.lean:158-166` | unchanged | unchanged |
| U2 | $\int\mathrm{push}_\beta f=\int f$ | `Push.lean:37` | holds (linear, $f$ integrable) | holds |
| U3 | $\mathrm{eval}>0$ (`gravity`), $\ge0$ (`History.nonnegative`): induction from `bare_pos`, `density_positive` | `Spin.lean:20`; `YM/Vac/Shelter.lean:141` | holds: integrand $\mathrm{density}\cdot\mathrm{eval}\cdot e^{F}>0$ (DERIVED, same induction) | hypothesis fails: integrand changes sign |
| U4 | `scalar`, `contrast`, `flatRate`: $\log$ of the pushed density at $\mathbf 1$ and at one flag-free probe $V$; `Income.pos`, `eval_install`, `passes`, `actual_eval`, `splits_zero` | `Reset.lean:50-51,94,99`; `COUPLING_RESET/Advance.lean:81`; `Recipe.lean:62,156`; `VERIFIED_RESET_STEP/Payment.lean:87` | holds by U3 (DERIVED) | OPEN: needs $\int\mathrm{density}_\beta(U,V)\varrho(U)\mathrm{Pf}(U)d\mu(U)>0$ at $V\in\{\mathbf 1,V_{\rm probe}\}$ on the whole parameter window |
| U5 | representation $\mathrm{eval}=\exp(\text{real})\cdot\mathrm{gas}$; $\mathrm{eval}>0$ on flag-free configurations | `History.lean:176-179`; `Activities.lean:135` | compatible | fails wherever the pushed density is $\le0$ at a flag-free $V$ |
| U6 | large-field bounds with multipliers $g\ge0$, $\beta\ge0$ (`peel`, `Charged`); `PortionCost.cost` in terms of $\lvert\mathrm{exposed}\rvert$; `vapors` ($\mathrm{steam}\ge0$) | `YM/Next/FLUCTUATIONS/Sector.lean:229-233`; `SECTOR_MEASURE/Grant.lean:34-37`; `SECTOR_MEASURE/Presented.lean:140-159`; `CONNECTED_ACTIVITY_JETS_E6/Steam.lean:49` | statement shape preserved; proof with $e^F$ OPEN (R1(c5)) | absolute-value bounds apply to $\lvert\mathrm{Pf}\rvert$; no local bound on $\log\lvert\mathrm{Pf}\rvert$ (R1(d7)); OPEN |
| U7 | Gaussian step: `nativePos : C.PosDef`, $0<\beta$, `PriceGap`, `FiniteBound.branch` | `GAUSSIAN_SECTOR_CHANGE/Change.lean:95-98`; `Chart.lean:100`; `Loop.lean:64` | unchanged if $F$ is kept in the integrand (order $\beta^0$) | unchanged for the Gaussian measure; the integrand is not sign-definite |
| U8 | vacuum scalar of the new level: $0<$ `overhead`, $\log$ `token` | `CONNECTED_ACTIVITY_JETS_E6/Density.lean:61`; `…/Song/Embassy.lean:74-84` | OPEN (proof not read); needs $>0$ as in U3 | OPEN |
| U9 | shooting: continuity of real $\beta$ in one parameter, `narrow`, `gates` | `Reach.lean:18,81` | unchanged once U4 holds; a second relevant parameter is outside it (R4.3) | conditional on U4 |

- DERIVED (scaling remark for U6 under (P)). A per-site bounded factor contributes at most $e^{6\log M\cdot\lvert\text{region}\rvert}$ on a region; frozen regions have volume $O(B_m^4)$ per seed, the per-seed suppression is $e^{-\kappa M_{m+1}^2/2}$ (digest 04 §5.5), and $B_m^4=(\log\hat\beta_m)^8=o(M_m^2)$. This is the mechanism of the factor $C\,\mathrm{bill}^5$ in `steam_prices` (digest 04 §5.7); it is not a proof of the modified estimate.
- DERIVED (where a sign can enter under blocking). (N5): $\mathrm{Pf}(CD_W)/\mathrm{Pf}C=3^{-6V_c}\mathcal W_f\cdot\mathrm{Pf}(CD')/\mathrm{Pf}C$ with $\mathcal W_f>0$: the sign of the bare Pfaffian is the sign of the coarse Pfaffian. In the blocked scheme the factor produced at one step is $\mathcal W_f$ (P); the sign-indefinite object is the retained Grassmann density, and positivity of its scalar part at later steps requires $\mathrm{Re}(\bar D+Q^\dagger Q)>0$, which R4.2 gives only as $\mathrm{Re}\,\bar D\ge0$ for $m\ge0$ in the quadratic truncation.
- NOTE (digest 13 §8.3): normalized observables under (S) are bounded by $Z_{\rm abs}(m)/Z_m$; $(1-\delta)^{6V}Z(0)\le Z(-\delta)\le Z(0)$ is uniform only for $\delta V\le C$.

---

## Status of the numbered statements

| id | statement | status |
|---|---|---|
| S0 | $-F$ of (N1)–(N2) is carried over a `Lawful` `Rep` on the lattice where $L$ is defined | false for the tested forest realization (R1(d1): (N-sym) is necessary, DERIVED; its failure is NUMERICAL plus CATALOG G34) |
| R1(a) | scalar requirement | proved |
| R1(b) | path-action requirement, charge of a $\beta^0$ quadratic kernel to `loopCap` | proved (requirements); their validity for $F$ open (O2.4, O3.3) |
| R1(c) | regular-activity requirement | proved (requirements); (c5) open |
| R1(d) | necessary conditions | proved; the counterexample to (N-sym) is numerical |
| R2 | $\lvert\partial^{\le r}\rho\rvert\le b\,\Gamma\,t^3$; $e^\kappa\bar S_{q,r}t_m^3\le\hat g_m^{11/5}/N_0$ eventually | proved for the near family $k\le k_1$, block factor $3$, bare operator; far part, `Moves`, (c5), block factor $L_m$ open |
| R3 | fermionic figure, sign, factor $\tfrac12$; slope $\tfrac9{11}s_G$ | continuum shell coefficient proved; lattice identification for the step open (O3.1–O3.4) |
| R4 | extension of `Rep` | open (R4.2 identities and $\mathrm{Re}D'\ge0$ for $m\ge0$ proved) |
| R5 | positivity uses | pointers verified; U1–U5 classified with proofs for (P); U4, U6, U8 under (S) and U6, U8 under (P) open |

Not verified: proofs of the NOTE statements (N1)–(N6) (only `gap` (13) is re-derived, as Lemma A); bodies of the October proofs behind the FORMAL statements quoted; `Bubbles.lean:14`, `Chart.lean:63` and the `olp` proof of $(D')^{-1}$ were read as statements only.
