# Inline PDF Comments & Revision Log — `paper/flagship/main.pdf`

Chronological append-only verbatim record of all inline PDF annotations and author instructions on [`main.pdf`](main.pdf), preserved alongside [`main.comments.txt`](main.comments.txt) and synchronized to GitHub on every revision.

---

## Round 1 — `2026-12-31 06:21 PST` (`89e89e65a`)

- **Location:** Page 2, Section 1 (`Introduction`), Equations `(1.1)`–`(1.2)`
- **Selected excerpt:**
  ```text
  The coupling g is the only parameter. Classically the theory has four conserved supercharges, a
  Weyl spinor \hat Q_a and its adjoint, with
  {\hat Q_a, \hat Q^\dagger_{\dot b}} = -2\sigma^\mu_{a\dot b} \hat P_\mu, {\hat Q_a, \hat Q_b} = 0. (1.2)
  The metric is \eta = diag(-1, 1, 1, 1), so the right-hand side is 2(\hat H - \sigma \cdot \hat P)
  ```
- **Verbatim user comment:**
  > 复杂微妙的问题，加一个block进行一些基本的。例如Q之间的代数的建立。这是Euclidean的，而我前面github知识库里的记号本质服务Minkowski的，但那里后来又很多变成Euclidean了，其实有点混乱，需要统一为一个准确无误的。并且按照默认无特殊情况下平移类满足Q_L=iQ_E作为默认定义，Q是任意对称荷。即按照标准的诺特定理来定义所有统一。（有些不这样，例如Lorentz下才有明确意义的东西，特别是String里世界面上很多守恒荷，本质上用的全都是Q_L）
- **Resolution:** Added the gray-framed `convblock` after Eq. `(1.2)` in [`chapters/sec01.tex`](chapters/sec01.tex) deriving $\widehat Q_{L,A} = \mathrm{i}\,\widehat Q_{E,A}$ and the Minkowski–Euclidean supercharge algebra from the standard Noether variational identity (including the two-dimensional string worldsheet contour-charge $Q_L$ remark), harmonized Eq. `(1.8)`, [`chapters/appA.tex`](chapters/appA.tex), and [`NOTATION.md`](NOTATION.md), and synchronized the unified convention to [`lbotao399-stack/my-knowledge`](https://github.com/lbotao399-stack/my-knowledge) (`2d8965d`).

---

## Round 2 — `2026-12-31 07:02 PST` (`118e4d8e1`)

**Location:** Section 1 (`Introduction`), Pages 3–6 (`9` inline comments)

### Comment 2.1 — `Supersymmetry and the renormalization group`
- **Selected excerpt:**
  ```text
  The variation of the lattice action under supersymmetry is a local operator b with an explicit factor a.
  ```
- **Verbatim user comment:**
  > 有点泄露主要是命名智慧问题，这里b可以写类似[{S,S}]或许会更漂亮说一声是QME defect。
- **Resolution:** Renamed generic breaking `$b$` to the Majorana spinor QME defect `$\mathfrak B_\alpha$` across Sections 1, 10, Appendix A, and `NOTATION.md`, explicitly identifying it as the local quantum-master-equation defect (the spinor coefficient of $\frac{1}{2}\{S,S\}$ along the supersymmetry variation, with zero Haar–Berezin Jacobian).

### Comment 2.2 — `Theorem 1.1(c)` & `Eq. (1.4)`
- **Selected excerpt:**
  ```text
  of J\mu and their adjoints are defined on the common domain, act on the local fields by graded commutators, satisfy (1.2), and annihilate \Omega. The energy density of the vacuum is zero.
  ```
- **Verbatim user comment:**
  > another problem , it should fix the notation (you can add a comment on the github to let it see the knowledge repo of my github to make sure the notation is the same). the Q_a you used here is sometimes a weyl and sometimes seems a majorana
- **Resolution:** Made the Weinberg–Srednicki 4-spinor Majorana column vs. 2-spinor Weyl block decomposition ($\lambda_\alpha^A = -\mathrm{i}(\lambda_a^A, \bar\lambda^{\dot a A})_\alpha$, $J_{\mu\alpha} = \mathrm{i}(J_{\mu a}, \bar J_\mu{}^{\dot a})_\alpha$, $\widehat Q_\alpha = \mathrm{i}(\widehat Q_a, \widehat{\bar Q}^{\dot a})_\alpha$) explicit across Sections 1, 11, Appendix A, and `NOTATION.md`, and posted the `my-knowledge` notation directive on `PR #2574`.

### Comment 2.3 — `Theorem 1.1(d)`
- **Selected excerpt:**
  ```text
  H is a direct integral of sectors in which the vacuum is unique and in which (b) and (c) hold.
  ```
- **Verbatim user comment:**
  > how many? have we proved the number of the vacuum?
- **Resolution:** Clarified right after Theorem 1.1 that `(d)` establishes the ergodic decomposition into extremal pure phases without yet proving the sector count; proving spontaneous $\mathbb{Z}_4 \to \mathbb{Z}_2$ chiral symmetry breaking with $\omega_v(\varphi)\neq 0$ (giving the expected $2$ vacua) requires strong-coupling infrared control beyond $a_0$ and remains open (Section 15).

### Comment 2.4 — `One step, and all steps`
- **Selected excerpt:**
  ```text
  Its Gaussian part
  ```
- **Verbatim user comment:**
  > what is its gaussian part?
- **Resolution:** Explained explicitly that holding the coarse block-averaged fields fixed, expanding the fine gauge links to second order around the classical block minimizer inside each $L_{s+1}^4$ cell together with the free overlap gluino coupled to the block-averaging noise gives a gapped quadratic fluctuation operator (mass gap $\sim 1/a_{s+1}$) with exponentially decaying propagators.

### Comment 2.5 — `One step, and all steps`, Eq. `(1.5)`
- **Selected excerpt:**
  ```text
  the density
  ```
- **Verbatim user comment:**
  > what do you mean by the density
- **Resolution:** Defined *"the effective Boltzmann weight (the marginal measure density $\rho_s$ of the coarse fields with respect to Haar measure at scale $a_s$)"* explicitly before Eq. `(1.5)`.

### Comment 2.6 — `One step, and all steps`, Eq. `(1.6)`
- **Selected excerpt:**
  ```text
  small
  ```
- **Verbatim user comment:**
  > exactly what is small
- **Resolution:** Replaced `+ small` in Eq. `(1.6)` with `+ r_s` and stated the quantitative bounds on $r_s$ (telescoping one-loop lattice difference summing to $O(1 + (\log\beta_N)^{1/100})$ plus $O(g_s^2)=O(\beta_s^{-1})$ higher-loop and nonperturbative terms summing to $O(\beta_N(1+\log\beta_N)^{-30}) = o(\log(a_0/a_N))$).

### Comment 2.7 — `One step, and all steps`, paragraph 2
- **Selected excerpt:**
  ```text
  let the smoothness of the block averages increase slowly along the scales.
  ```
- **Verbatim user comment:**
  > a little bit weird , hard to understand
- **Resolution:** Explained concretely how convolving $J_s$ uniform cube averages yields $C^{J_s-2}$-smooth block kernels (needed to renormalize composite operators up to scaling dimension $w \lesssim J_s$) and how letting $J_s$ grow slowly toward the UV cutoff constructs renormalized local fields of all scaling dimensions simultaneously.

### Comment 2.8 — `The energy of the vacuum`
- **Selected excerpt:**
  ```text
  It appears in the flux of the current around the current itself, and (1.2) holds if e = 0
  ```
- **Verbatim user comment:**
  > a little bit more clear. what do you mean by the flus
- **Resolution:** Explained geometrically how Euclidean charges act by 3-sphere surface integrals ("fluxes") of the supercurrent and how exchanging two nested 3-spheres of $J_{\mu a}$ and $\bar J_{\nu\dot b}$ shrinks by Stokes's theorem to a small 3-sphere of $\bar J_{\nu\dot b}$ around $J_{\mu a}$, yielding $-2\mathrm{i}(\sigma_E^\nu)_{a\dot b}(\Theta_{\mu\nu} - e\delta_{\mu\nu})$.

### Comment 2.9 — `Outline` (closing paragraph on `[nov]`)
- **Selected excerpt:**
  ```text
  he proofs in this paper do not rely on them.
  ```
- **Verbatim user comment:**
  > 准确地说是不是我们的精神和路径（尤其是overlap fermion路径本身）受他们启发很大，但整体来说是独立的
- **Resolution:** Revised the closing paragraph of Section 1 to acknowledge directly that our multi-scale RG architecture and massless overlap-fermion filled-state route were strongly inspired by `[nov]` (and part of our Lean formalization adapts their published Lean library), while stating clearly that all proofs here are self-contained and highlighting the mechanisms developed from scratch for supersymmetry.

---

## Round 3 — `2026-12-31 07:16 PST` (`d9260c034`)

**Location:** Section 2.1 (`Links, plaquettes and the weight of the gauge field`), Page 8 (`4` inline comments + manuscript-wide lattice figure request)

### Comment 3.1 — Paragraph heading `Why links are group elements` + manuscript figures
- **Selected excerpt:**
  ```text
  Why links are group elements
  ```
- **Verbatim user comment:**
  > 这句话有点太蠢了。就说links are group elements（Wilson line)即可。
  > 然后文章里适当配图。当初claude写作几乎没这个能力，你涉及lattice的帮助适当配一下，大约一共20-30张图是合理的。
  > 有些作用顺序的，例如2.2式子就很适合配图
- **Resolution:** Replaced `Why links are group elements` with `Links as Wilson lines`, redrew Figure 2.1 to show the explicit 4-step path/matrix multiplication order `(1)(2)(3)(4)` and intermediate-corner gauge cancellation, and added 7 new in-situ lattice & operator-ordering vector TikZ figures across Sections 2, 3, 5, 6, and 10 (bringing total manuscript figures from `20` to `27`).

### Comment 3.2 — Definition of link variable $U_{x,\mu}$
- **Selected excerpt:**
  ```text
  a gauge field assigns a matrix Ux,\mu \in SU(2) to the link from x to x + \hat\mu, and U^{-1}_{x,\mu} to the reversed link
  ```
- **Verbatim user comment:**
  > here, please  make sure the definition is clear, it is somewhat e^{-i \int _x^x+\mu A} or what
- **Resolution:** Wrote out Eq. `(2.1)` explicitly as $U_{x,\mu} = \overrightarrow{\mathcal P}\exp\bigl(-\mathrm{i}\int_0^a A_\mu^A(x+s\hat\mu)t_A\,\mathrm{d}s\bigr)$ with left-to-right path ordering from $s=0$ (at $x$) to $s=a$ (at $x+a\hat\mu$), solving $\frac{\mathrm{d}}{\mathrm{d}s}W(s) = -\mathrm{i}\,W(s)A_\mu^A(x+s\hat\mu)t_A$ so that $U^g_{x,\mu} = g(x)U_{x,\mu}g(x+\hat\mu)^{-1}$ and $U_p = \exp(-\mathrm{i}a^2 F_{\mu\nu}^A(x)t_A + O(a^3))$.

### Comment 3.3 — End of paragraph 1 of Section 2.1
- **Selected excerpt:**
  ```text
  A discretized potential A\mu would have it only up to terms of order a.
  ```
- **Verbatim user comment:**
  > 说法有点怪
- **Resolution:** Removed the awkward straw-man comparison with a naively discretized potential $A_\mu$.

### Comment 3.4 — Paragraph 2 of Section 2.1
- **Selected excerpt:**
  ```text
  The second advantage is compactnes
  ```
- **Verbatim user comment:**
  > 感觉这个不用强调，A变成Wilson line来代替是众所周知的，不用对比一个极其蠢的方案
- **Resolution:** Removed the redundant `The second advantage is compactness` comparison paragraph and stated the normalized Haar measure $\mathrm{d}U_{x,\mu}$ on $\operatorname{SU}(2)\cong S^3$ directly inside the Wilson-line definition paragraph.

---

## Round 4 — `2026-12-31 07:34 PST` (`f681c0ad8`)

**Location:** Section 2.1 (`Links, plaquettes and the weight of the gauge field`), Pages 8–9 (`5` inline comments + permanent cross-repository writing-skill and index-variance rules)

### Comment 4.1 — Eq. `(2.4)`, operator norm $\|1 - U_p\|^2$
- **Selected excerpt:**
  ```text
  \|1 - U_p\|^2
  ```
- **Verbatim user comment:**
  > 稍微补充定义一下|1-U_p||^2
- **Resolution:** Defined the $\mathbb{C}^d$ operator (spectral) norm $\|X\| := \sup_{|v|=1}|Xv| = \sqrt{\lambda_{\max}(X^\dagger X)}$ explicitly before Eq. `(2.4)` and displayed $\|1 - U_p\|^2 = |1 - \mathrm{e}^{\mathrm{i}\theta}|^2 = 2 - 2\cos\theta = 2 - \operatorname{Tr}U_p$ for $U_p\in\operatorname{SU}(2)$ with eigenvalues $\mathrm{e}^{\pm\mathrm{i}\theta}$.

### Comment 4.2 — Paragraph `The cutoff.`
- **Selected excerpt:**
  ```text
  The gluino operator of Section 2.2 is defined only if no plaquette is far from 1.
  ```
- **Verbatim user comment:**
  > 我觉得得讲一下，凭什么这么设定，即，凭什么可以cut off后得到物理，或者至少argue一下我们后面如何看到gauge field真的不会有过大的涨落
- **Resolution:** Added an explicit three-point justification in `The cutoff.` explaining (1) exponential suppression $O(\mathrm{e}^{-2\varepsilon_0^2/g_N^2})$ of $O(1)$ plaquette excursions by asymptotic freedom ($\beta_N \sim \frac{3}{\pi^2}\log(a_0/a_N)\to\infty$, typical fluctuations $O(g_N)\to 0$) and multiscale polymer large-field bounds (Proposition 5.6, Lemma 5.9), (2) survival of all smooth continuum fields and instantons of physical scale $\rho \gg a_N$ inside $\|1 - U_p\| < \varepsilon_0$ with exact topological sector decomposition $\nu\in 4\mathbb{Z}$ (Theorem 2.9), and (3) RG irrelevance of $\log c(U_p)$ near $U_p = 1$ (finite bare shift $\beta_N = \beta_{\mathrm{bare}} + 2\kappa$ plus dimension-$\ge 6$ remainders contracting as $O(L^{-1})$ per step, Theorem 5.8).

### Comment 4.3 — Continuum limit of Wilson plaquette weight $\prod_p \mathrm{e}^{(\beta/2)\operatorname{Tr}U_p}$
- **Selected excerpt:**
  ```text
  ht \prod_p e^{\frac{\beta}{2}\Tr U_p}, with one factor for each unoriented plaquette, is up to a constant \exp[-\frac{\beta}{16}\int F^A_{\mu\nu} F^A_{\mu\nu}]
  ```
- **Verbatim user comment:**
  > 这里看起来系数好怪，为什么是1、16而不是1、8.毕竟TrU不是正比于1、4么。而且事实上代入你上面那个Up，看起来根本没有系数1、4，就是系数1.彻底该明确
- **Resolution:** Displayed the exact four-factor derivation in Eqs. `(2.5)`–`(2.6)`: (i) quadratic Taylor factor $\frac{1}{2!}$ in $U_p = \exp(-\mathrm{i}a^2 F_{\mu\nu}^A t_A + O(a^3))$ and (ii) generator trace $\operatorname{Tr}(t_A t_B) = \frac{1}{2}\delta_{AB}$ for $t_A = \frac{1}{2}\sigma_A$ (equivalently $\theta = \frac{1}{2}a^2|F_{\mu\nu}| + O(a^3)$) combine to give $2 - \operatorname{Tr}U_p = \frac{1}{4}a^4\delta_{AB}F_{\mu\nu}^A F_{\mu\nu}^B + O(a^6)$; (iii) multiplying by $\beta/2$ gives $-\beta/8$ per unoriented plaquette $\mu < \nu$; and (iv) rewriting $\sum_{0\le\mu<\nu\le 3} = \frac{1}{2}\sum_{\mu,\nu=0}^3$ over all $16$ ordered pairs gives $-\frac{\beta}{16}\int\mathrm{d}^4x\sum_{\mu,\nu}\delta_{AB}F_{\mu\nu}^A F_{\mu\nu}^B = -\frac{1}{4g^2}\int\mathrm{d}^4x\,F_{\mu\nu}^A F_{\mu\nu}^A$ at $\beta = 4/g^2$.

### Comment 4.4 — Proof of Lemma 2.2 (`lattice:weight`) + cross-repository writing-skill & knowledge-base lock
- **Selected excerpt:**
  ```text
  Proof. By (2.3) f is a smooth function of the conjugacy class...
  ```
- **Verbatim user comment:**
  > 这里记住一点，proof  block不要堆一群文字和行内公式，尽量少一点文字而多利用块公式，即标准的那种数学书里解答题目的感觉。这点可以永远记住，并改。并记住writing skill github里。
  > 在knowledge 库github里醒目位置建立一个link转到writing skill github，表示当写东西时要参考这个writing skill里的格式等等。然后这种文章文字字体和block的默认格式我目前锁定了就是现在这种
- **Resolution:** Refactored Lemma 2.2 and the proof blocks across Section 2 into display-formula-led mathematics-textbook proofs, locked the display-led proof-block rule and `Latin Modern 11pt / A4 25mm / gray-frame` format permanently into [`lbotao399-stack/research-writing-skills`](https://github.com/lbotao399-stack/research-writing-skills) (`00e2303`, `29` unit tests `OK`), and added a prominent top-level callout linking `research-writing-skills` in [`lbotao399-stack/my-knowledge`](https://github.com/lbotao399-stack/my-knowledge) (`cf1f2a9`).

### Comment 4.5 — Positive-semidefinite Hermitian form in Lemma 2.2
- **Selected excerpt:**
  ```text
  \sum_{i,j} \bar z_i z_j W_\beta(U_i^{-1} U_j) \ge 0.
  ```
- **Verbatim user comment:**
  > 注意上下指标，建议z^i，bar z bar j这种。
  > 时刻铭记指标上下问题可以写入writing skill
- **Resolution:** Rewrote Lemma 2.2 and its proof with proper upper/lower index variance $\bar z^{\bar\jmath}\,z^i\,(W_\beta)_{\bar\jmath i} \ge 0$ ($\bar z^{\bar\jmath} = \overline{z^j}$, $(W_\beta)_{\bar\jmath i} := W_\beta(U_j^{-1}U_i)$, $M^a{}_b = z^i(U_i)^a{}_b$), harmonized upper/lower indices across Section 2 ($(\operatorname{Ad}U)^A{}_B$, $\lambda_\alpha^A$, $\eta^I\lambda_I$, $v_e^A\partial_{e,A}$, $w_I\partial/\partial\lambda_I$), and recorded universal upper/lower index variance mindfulness permanently in `lbotao399-stack/research-writing-skills`.

---

## Round 5 — `2026-12-31 07:52 PST` (`00530f168`) & `17:20 PST`

**Location:** Section 2.1 (`Links, plaquettes and the weight of the gauge field`), Pages 9–12 (`5` inline comments + default GitHub sync of manuscript and Markdown comment log)

### Comment 5.1 — Proof of Lemma 2.2 (Gram-matrix trace indices)
- **Selected excerpt:**
  ```text
  Tr(U_i^{-1} U_j) = \sum_{k,l} \overline{(U_i)_{kl}} (U_j)_{kl}
  ```
- **Verbatim user comment:**
  > 这里也是注意上下标
- **Resolution:** Wrote out the explicit entry-level Gram contraction in Lemma 2.2 with genuine upper/lower operator variance on $\mathbb{C}^2$: $G_{\bar\jmath i} = (U_j^\dagger)^b{}_a(U_i)^a{}_b = \delta_{\bar a a}\delta^{b\bar b}\,\overline{(U_j)}^{\,\bar a}{}_{\bar b}(U_i)^a{}_b$ and $\bar z^{\bar\jmath}\,z^i\,G_{\bar\jmath i} = (M^\dagger)^b{}_a M^a{}_b = \delta_{\bar a a}\delta^{b\bar b}\,\overline M^{\,\bar a}{}_{\bar b}M^a{}_b = \operatorname{Tr}(M^\dagger M)\ge 0$.

### Comment 5.2 — Pure-gauge transfer matrix paragraph, integral operator $K$
- **Selected excerpt:**
  ```text
  let K be the integral operat
  ```
- **Verbatim user comment:**
  > what do you mena by integral operator
- **Resolution:** Defined the single-slice Hilbert space $\mathcal H_{\mathrm{slice}} := L^2(\operatorname{SU}(2)^{E_{\mathrm{sp}}},\mathrm{d}U)$ and wrote out the integral operator $K$ explicitly as $(K\Psi)(U') := \int_{\operatorname{SU}(2)^{E_{\mathrm{sp}}}}\bigl(\prod_{e\in E_{\mathrm{sp}}}W_\beta(U'_e U_e^{-1})\bigr)\Psi(U)\,\mathrm{d}U$ (Eq. `(2.9)`), explaining its physical meaning as the Euclidean electric kinetic transition amplitude between adjacent time slices in temporal gauge.

### Comment 5.3 — Opening sentence after Lemma 2.2
- **Selected excerpt:**
  ```text
  the last property
  ```
- **Verbatim user comment:**
  > the last property ( seme positive definite)
- **Resolution:** Replaced vague `the last property` with `the positive-semidefiniteness property in Lemma 2.2` and opened the paragraph by stating the physical goal of slicing the 4D Euclidean torus along $x_0$ to obtain $\operatorname{Tr}(T^n)$.

### Comment 5.4 — Gauge-invariant projection $P$
- **Selected excerpt:**
  ```text
  d let P be the projection to gauge-invariant functions
  ```
- **Verbatim user comment:**
  > be exact,现在太粗糙
- **Resolution:** Wrote out the spatial gauge action $(U^h)_{\mathbf x,k} := h(\mathbf x)U_{\mathbf x,k}h(\mathbf x+\hat k)^{-1}$ and defined the Haar-averaging orthogonal projection explicitly in Eq. `(2.10)`: $(P\Psi)(U) := \int_{\operatorname{SU}(2)^{\Lambda_{\mathrm{sp}}}}\Psi(U^h)\,\mathrm{d}h$ with $P^\dagger = P = P^2$ and $\mathcal H_{\mathrm{phys}} := P\mathcal H_{\mathrm{slice}}$.

### Comment 5.5 — Derivation of $\operatorname{Tr}(T^n)$, physical meaning of $K$ and $T$, and lattice Hamiltonian $\widehat H$
- **Selected excerpt:**
  ```text
  For the second formula write each P as an integral over gauge transformations h of the slice. The kernel W_\beta(h(x) U'_e h(y)^{-1} U_e^{-1}) is the weight of a temporal plaquette with the temporal links h(x), h(y) (Figure 2.2). Outside its kernel one can write T = e^{-a\hat H} with a Hamiltonian that is bounded below
  ```
- **Verbatim user comment:**
  > 这段还是太突兀，T^n公式怎么得到的不知道，K 物理意义是什么不知道，整段在干什么不知道，最后为什么突然得到哈密顿量（为什么T本质是转移矩阵）不知道
- **Resolution:** Rewrote the transfer-matrix subsection into a complete, self-contained derivation: (1) physical split of 4D plaquettes into spatial magnetic potential $M^2$ and temporal electric kinetic kernel $K$; (2) explicit proof $T = PMKMP = (K^{1/2}MP)^\dagger(K^{1/2}MP)\ge 0$; (3) explicit formula for the one-step integral kernel $T(U^{(t+1)},U^{(t)})$ showing how integrating over slice gauge transformations $h^{(t)}(\mathbf x) =: U_{(t,\mathbf x),0}$ supplies the temporal links and temporal plaquettes $h^{(t)}(\mathbf x)U^{(t+1)}_e h^{(t)}(\mathbf y)^{-1}(U^{(t)}_e)^{-1}$ (matching updated Figure 2.2) so cyclic multiplication yields $\operatorname{Tr}(T^n) = \int\prod_p W_\beta(U_p)\prod_{x,\mu}\mathrm{d}U_{x,\mu}$; and (4) identification with $\operatorname{Tr}_{\mathcal H_{\mathrm{phys}}}((\mathrm{e}^{-a\widehat H})^n)$ at $\ell = na$ and spectral logarithm $\widehat H := -a^{-1}\log T \ge -a^{-1}\log\|T\|$ on $(\ker T)^\perp$, plus the bridge to Section 9 when the nonlocal overlap gluino is included.

### Standing GitHub Synchronization Rules (`2026-12-31 07:52 & 17:20 PST`)
- **Verbatim user instructions:**
  > 我稍微补充一下，就是我这里每一步让改文章都默认在github同步
  >
  > 我给的这些批注的那个markdown也默认同步保存github
- **Resolution:** Fast-forwarded `origin/work/flagship-article-20261230` (`PR #2574`) directly so every manuscript revision pushes immediately to the main flagship branch on GitHub, added [`main.comments.md`](main.comments.md) (synchronized alongside `main.comments.txt`) directly in `paper/flagship/` on GitHub, and permanently updated local global rules (`~/.gemini/GEMINI.md`) and [`lbotao399-stack/research-writing-skills`](https://github.com/lbotao399-stack/research-writing-skills) so `<pdf-basename>.comments.md` is always saved and pushed to GitHub by default.

---

## Round 6 — `2026-12-31 17:37 PST`

**Location:** Section 2.1 (`Transfer matrix and lattice Hamiltonian of the pure gauge field`), Page 11, item `(2)`

### Comment 6.1 — Why no gauge fixing is involved in the transfer-matrix decomposition
- **Selected excerpt:**
  ```text
  In temporal gauge (U(t,x),0 = 1), a
  ```
- **Verbatim user comment:**
  > I can t understand why we have a gauge  fixing here
- **Resolution:** Removed the misleading `"In temporal gauge ($U_{(t,\mathbf x),0}=1$)"` phrase and explained directly from the **un-gauge-fixed** four-dimensional path integral how integrating freely over the temporal links $h(\mathbf x) := U_{(t,\mathbf x),0} \in \operatorname{SU}(2)$ factorizes automatically into $K\circ P$: just as $A_0$ in continuum Yang–Mills theory has no time derivative and acts as the Lagrange multiplier enforcing Gauss's law, conjugation invariance $W_\beta\bigl(h(\mathbf x)U'_e h(\mathbf y)^{-1}U_e^{-1}\bigr) = W_\beta\bigl(U'_e((U^{h^{-1}})_e)^{-1}\bigr)$ absorbs $h(\mathbf x)$ into the spatial gauge shift $\widetilde U := U^{h^{-1}}$ ($\mathrm{d}U = \mathrm{d}\widetilde U$), so integrating over the temporal links $h(\mathbf x) = U_{(t,\mathbf x),0}$ **is** the Gauss-law gauge-invariance projection $P$, while the remaining timelike-plaquette weight $\prod_{e\in E_{\mathrm{sp}}}W_\beta(U'_e\widetilde U_e^{-1})$ defines the kinetic integral operator $K$.

---

## Round 7 — `2026-12-31 20:16 PST`

**Location:** Section 2.2 (`The gluino on the lattice`, paragraph `Fermion doubling.`), Page 13

### Comment 7.1 — Momentum-space action $\mathrm{i}\sum_\mu\gamma^\mu\sin p_\mu$ on antiperiodic plane waves $\psi_p(x)=\mathrm{e}^{\mathrm{i}p\cdot x}$
- **Selected excerpt:**
  ```text
  with s\mu = 1/2 (T\mu - T^\dagger_\mu).
  For U = 1 it is i \sum_\mu \gamma^\mu \sin p_\mu in momentum space
  ```
- **Verbatim user comment:**
  > prove it in chat and add a line to explain it. (psi=e^{ipx}?)
- **Resolution:** Proved the identity explicitly in chat (including the $L^2((\mathbb{Z}/n)^4)$ adjoint $T_\mu^\dagger$ and cancellation between $\mathrm{e}^{-\mathrm{i}n p_\mu}=-1$ and the antiperiodic seam factor $\epsilon_\mu(n-1)=-1$ for $p_\mu\in\frac{2\pi}{n}(\mathbb{Z}+\frac{1}{2})$) and added an explicit explanation in `Fermion doubling.` ([`chapters/sec02.tex`](chapters/sec02.tex)) showing $(T_\mu^\dagger\psi)(x)=\epsilon_\mu(x-\hat\mu)(\operatorname{Ad}U_{x-\hat\mu,\mu})^{-1}\psi(x-\hat\mu)$, $T_\mu\psi_p=\mathrm{e}^{\mathrm{i}p_\mu}\psi_p$, $T_\mu^\dagger\psi_p=\mathrm{e}^{-\mathrm{i}p_\mu}\psi_p$, and $s_\mu\psi_p=\frac{1}{2}(\mathrm{e}^{\mathrm{i}p_\mu}-\mathrm{e}^{-\mathrm{i}p_\mu})\psi_p=\mathrm{i}\sin p_\mu\,\psi_p$ on $\psi_p(x)=\mathrm{e}^{\mathrm{i}p\cdot x}$.

---

## Round 8 — `2026-12-31 20:26 PST`

**Location:** Section 2.2 (`The gluino on the lattice`, paragraphs `Fermion doubling.` and `The overlap operator.`), Page 13 (`2` inline comments + permanent companion micro-PDF architecture across repositories)

### Comment 8.1 — Motivation for turning from Wilson–Majorana mass tuning to overlap fermions
- **Selected excerpt:**
  ```text
  n such a formulation a mass counterterm has to be tuned [3]
  ```
- **Verbatim user comment:**
  > , we have tried on this routine to build, but the mass tuning problem is hard to solve. Then we turn to the overlap fermion method, which is also the routine the openai Nov SU5 routine
- **Resolution:** Added an explicit sentence at the end of `Fermion doubling.` ([`chapters/sec02.tex`](chapters/sec02.tex)) noting that we initially pursued the Wilson–Majorana mass-tuning route, where controlling the additive mass counterterm nonperturbatively across all RG scales alongside potential Pfaffian sign changes proved formidable, and therefore turned to Neuberger's overlap-fermion formulation (`\cite{neuberger}`), the same exact-chiral route adopted in the chiral $\operatorname{SU}(5)$ construction of `\cite{nov}`.

### Comment 8.2 — Ginsparg–Wilson cell-averaging explanation + Companion Micro-PDFs (`附文章` / `companions/*.pdf`) architecture
- **Selected excerpt:**
  ```text
  Ginsparg and Wilson [8] asked what remains of chiral symmetry if a chiral fermion is averaged over cells
  ```
- **Verbatim user comment:**
  > 这一段chat里面给我讲讲。你这个averaged over cells思想有趣但我没懂
  > 我觉得这样：
  > 有些我让你chat里面讲的，我们维护一个主文章的解读---附文章。附文章文字字体等相同，但是可以是多个小pdf。我刚刚说的p的推导就可以放在里面，也别爆炸，就正常复杂度。且和主文章有明显链接位置关系即可。
  > 这件事（要设置附文章，即多个微小独立附录）记录在github的知识库、weitingskill等等，这很好用。并且我们几乎就是这么干的
- **Resolution:**
  1. Explained Ginsparg–Wilson block-cell Gaussian averaging ($D_{\mathrm{ov}}^{-1} = \Pi D_{\mathrm{cont}}^{-1}\Pi^\dagger + \frac{a}{2}\mathbf{1}$, $[\gamma_5,\Pi]=0 \implies \{\gamma_5,D_{\mathrm{ov}}^{-1}\} = a\gamma_5 \iff \gamma_5 D + D\gamma_5 = 2 D\gamma_5 D$) step-by-step in chat and added a concise summary in `The overlap operator.` ([`chapters/sec02.tex`](chapters/sec02.tex)).
  2. Created [`companions/`](companions/README.md) in the exact locked `11pt` `Latin Modern` / `A4` `25 mm` / gray-frame layout with explicit bidirectional location links between [`main.pdf`](main.pdf) (`\repo{...}{Companion Note C01/C02}`) and the micro-PDFs:
     - [`companions/01-antiperiodic-fourier-modes.pdf`](companions/01-antiperiodic-fourier-modes.pdf) (`C01`: antiperiodic plane waves $\psi_p(x)=\mathrm{e}^{\mathrm{i}p\cdot x}$, seam cancellation, and the 15 doublers);
     - [`companions/02-ginsparg-wilson-cell-averaging.pdf`](companions/02-ginsparg-wilson-cell-averaging.pdf) (`C02`: Gaussian cell-averaging RG derivation of $\gamma_5 D + D\gamma_5 = 2 D\gamma_5 D$, Neuberger's overlap operator, and Lüscher's exact lattice chiral symmetry).
  3. Recorded the **Companion Micro-Supplements (`附文章` / bidirectionally linked standalone micro-PDFs `companions/*.pdf`)** workflow permanently in [`lbotao399-stack/research-writing-skills`](https://github.com/lbotao399-stack/research-writing-skills), [`lbotao399-stack/my-knowledge`](https://github.com/lbotao399-stack/my-knowledge), and local global rules (`~/.gemini/GEMINI.md` and `write-article/SKILL.md`).


---

## Round 9 — `2026-12-31 20:37 PST`

**Location:** Section 2.2 (`The gluino on the lattice`, paragraph `The overlap operator.`, Definition 2.4, and Lemma 2.5), Page 14 (`4` inline comments)

### Comment 9.1 — Physical meaning of the Hermitian operator $H = \gamma_5(D_{\mathrm{W}} - 1)$
- **Selected excerpt:**
  ```text
  Consider the sign
  of the Hermitian operator H.
  ```
- **Verbatim user comment:**
  > what is its physical menaing? is it the gamma_5 (D_W-1) in wilson?
- **Resolution:** Explicitly anchored $H$ back to $H = \gamma_5(D_{\mathrm{W}} - 1)$ of Eq. `(2.14)`, showed why left-multiplying $D_{\mathrm{W}} - 1$ by $\gamma_5$ makes $H^\dagger = H$ Hermitian ($u_\mu^\dagger = u_\mu$ commutes with $\gamma_5$ while $s_\mu^\dagger = -s_\mu$ and $\gamma^\mu\gamma_5 = -\gamma_5\gamma^\mu$), and explained its physical meaning in [`chapters/sec02.tex`](chapters/sec02.tex) and in [`companions/03-hermitian-wilson-hamiltonian-and-overlap-sign.pdf`](companions/03-hermitian-wilson-hamiltonian-and-overlap-sign.pdf) (`Companion Note C03`): $D_{\mathrm{W}} - 1$ is the Wilson–Dirac operator with supercritical negative bare mass $-1/a$, and $H = \gamma_5(D_{\mathrm{W}} - 1)$ is the auxiliary five-dimensional bulk Dirac Hamiltonian in the domain-wall / Dirac-sea overlap picture whose momentum-dependent mass $k(p) = -1 + \sum_\mu(1 - \cos p_\mu)$ flips sign between the physical corner $p = 0$ ($k = -1 < 0$) and the fifteen doubler corners ($k = 2r - 1 \ge 1$).

### Comment 9.2 — Exact functional-calculus definition of $\operatorname{sgn} H$
- **Selected excerpt:**
  ```text
  sgn H
  ```
- **Verbatim user comment:**
  > what is the definition of sgn H
- **Resolution:** Defined the operator sign explicitly inside **Definition 2.4** (`Operator sign, overlap operator, and linear homotopy`) before defining $D_{\mathrm{ov}}$: for an invertible Hermitian operator $H = H^\dagger$ with orthogonal spectral projections $P_+$ and $P_-$ onto its positive and negative eigenspaces, $\operatorname{sgn} H := H(H^2)^{-1/2} = P_+ - P_-$, satisfying $(\operatorname{sgn} H)^\dagger = \operatorname{sgn} H$ and $(\operatorname{sgn} H)^2 = \mathbf{1}$ (expanded together with the Cauchy integral representation $\frac{1}{\pi}\int_{-\infty}^\infty \frac{\mathrm{d}\sigma}{\sigma^2 + H^2}H$ in [`companions/03-hermitian-wilson-hamiltonian-and-overlap-sign.pdf`](companions/03-hermitian-wilson-hamiltonian-and-overlap-sign.pdf)).

### Comment 9.3 — Rename $D_m = m + (1 - m)D$ to the linear homotopy $D_t = t + (1 - t)D$
- **Selected excerpt:**
  ```text
  D_m = m + (1 - m)D (0 <= m <= 1).
  ```
- **Verbatim user comment:**
  > name it D_t, not m maybe is better, since it looks like homotopy
- **Resolution:** Renamed $D_m \to D_t = t + (1 - t)D$ ($0 \le t \le 1$) and $\mathcal{G}_m \to \mathcal{G}_t$ uniformly across [`chapters/sec02.tex`](chapters/sec02.tex) (Definition 2.4, Section 2.3, and the Pfaffian positivity proof in Section 2.5) and [`chapters/sec06.tex`](chapters/sec06.tex) (where renaming $m \to t$ also eliminates a local clash with the short-support ball count $m = \lceil L(J_s)^{1/3}\rceil$), explicitly identifying $D_t$ as the linear homotopy from $D_0 = D$ to $D_1 = \mathbf{1}$ and illustrating its complex-plane circle contraction $\lvert z - \frac{1+t}{2}\rvert = \frac{1-t}{2} \subset \{\operatorname{Re} z \ge t > 0\}$ in `Companion Note C03`.

### Comment 9.4 — State and prove the free momentum-space overlap formula `(2.17)` as a Lemma
- **Selected excerpt:**
  ```text
  D(p) = 1/2 (1 + (k(p) + i \sum_\mu \gamma^\mu \sin p_\mu) / \omega(p)),  \omega^2 = 1 + \sum_{\mu != \nu} (1 - \cos p_\mu)(1 - \cos p_\nu) >= 1.  (2.17)
  ```
- **Verbatim user comment:**
  > this shoule be a Lemma and proved
- **Resolution:** Promoted Equation `(2.17)` to **Lemma 2.5 (`Free overlap symbol`, `\label{lem:free-overlap}`)** in [`chapters/sec02.tex`](chapters/sec02.tex) followed immediately by a framed display-formula-led textbook `proof` block deriving $H(p)^2 = \bigl(k(p)^2 + \sum_{\mu=0}^3 \sin^2 p_\mu\bigr)\mathbf{1}_4 = \omega(p)^2\mathbf{1}_4$, canceling $-2v_\mu + v_\mu^2$ against $\sin^2 p_\mu = 2v_\mu - v_\mu^2$ ($v_\mu = 1 - \cos p_\mu \ge 0$) to obtain $\omega(p)^2 = 1 + \sum_{\mu\neq\nu} v_\mu v_\nu \ge 1$, and evaluating $\gamma_5\operatorname{sgn} H(p) = \gamma_5 H(p)\omega(p)^{-1}$.


---

## Round 10 — `2026-12-31 21:20 PST`

**Location:** Section 2.2 (`The gluino on the lattice`, Proof of Proposition 2.7 `Locality`), Page 16

### Comment 10.1 — Companion micro-PDF (`C04`) and chat explanation of exponential locality, Bernstein/binomial polynomial approximation, and Dunford–Taylor smoothness
- **Selected excerpt:**
  ```text
  on 2.6, spec(H^2) \subset [1/2, 169] and sgn H = H(H^2)^{-1/2}. By Bernstein's
  theorem for z^{-1/2} on [1/2, 169], there exist degree-k polynomials q_k and \rho \in (0, 1) such that,
  since (H q_k(H^2))(x, y) = 0 whenever |x - y| > 2k + 1, ...
  On the open set ||1 - U_p|| < 1/100 one still has H^2 > 1 - 30/50 = 2/5, so sgn H is ...
  ```
- **Verbatim user comment:**
  > 这段给附加材料，我不懂。chat里讲解。
- **Resolution:**
  1. Explained the entire proof step-by-step in chat (nearest-neighbour hopping $(H q_k(H^2))(x,y)=0$ for $\lvert x-y\rvert > 2k+1$, the off-diagonal norm reduction $\lVert(\operatorname{sgn} H)(x,y)\rVert \le \lVert H\rVert\sup_{z\in[1/2,169]}\lvert z^{-1/2}-q_k(z)\rvert$, both the elementary binomial expansion at $M=256$ yielding $\rho_0=\frac{511}{512}$ in `Paper.step02` and Bernstein's Chebyshev ellipse theorem, why the spectral gap $H^2\ge\frac{1}{2}>0$ is essential, and why fixed Dunford–Taylor contours $\Gamma_\pm\subset\{\pm\operatorname{Re} z>0\}$ around $[\sqrt{2/5},13]$ and $[-13,-\sqrt{2/5}]$ prove $C^\infty$ smoothness in the gauge links $U$).
  2. Fixed the `\norm[\big]` macro typo (`∥[∥]`) in Proposition 2.7's proof in [`chapters/sec02.tex`](chapters/sec02.tex), expanded the intermediate hopping/binomial/contour steps in situ, and created [`companions/04-exponential-locality-chebyshev-and-dunford-taylor.pdf`](companions/04-exponential-locality-chebyshev-and-dunford-taylor.pdf) (`Companion Note C04`) with bidirectional links and a Dunford–Taylor contour diagram.


---

## Round 11 — `2026-12-31 21:23 PST`

**Location:** Section 2.3 (`Exact chiral symmetry and its anomaly`, Equation `(2.21)`), Page 16

### Comment 11.1 — Unify $\gamma^\mu$ and $C$ in Equation `(2.21)` with `lbotao399-stack/my-knowledge` Weinberg–Srednicki conventions
- **Selected excerpt:**
  ```text
  \gamma^0 = (0 -i; i 0) and \gamma^i = (0 \sigma_i; \sigma_i 0) the charge conjugation matrix is the real matrix
  C = (\epsilon 0; 0 \epsilon), \epsilon = (0 1; -1 0); C^T = C^{-1} = -C, C\gamma^\mu = -(\gamma^\mu)^T C, C\gamma_5 = \gamma_5^T C. (2.21)
  ```
- **Verbatim user comment:**
  > 捉。这和我的记号约定不一致。你看我github知识库。统一以那个为准
- **Resolution:** Replaced the leftover non-Weinberg representation in Section 2.3 ([`chapters/sec02.tex`](chapters/sec02.tex), Eq. `(2.21)`) with the canonical Euclidean Weinberg–Srednicki representation established in [`lbotao399-stack/my-knowledge`](https://github.com/lbotao399-stack/my-knowledge) (`NOTATION.md`, `notes/20-weinberg-superspace.md`, `notes/20-spinors-twists.md`) and Appendix A (`\eqref{eq:app-gamma}`): in the four-spinor basis $\alpha = (a, \dot a)$ with $\varepsilon^{+-} = \varepsilon^{\dot+\dot-} = 1 = -\varepsilon_{+-} = -\varepsilon_{\dot+\dot-}$, $\sigma_E^\mu = (-\mathrm{i}\mathbf{1}_2, \boldsymbol{\sigma})$, and $\bar{\sigma}_E^{\mu\dot a b} = \varepsilon^{\dot a\dot c}\varepsilon^{bd}(\sigma_E^\mu)_{d\dot c} = (-\mathrm{i}\mathbf{1}_2, -\boldsymbol{\sigma})$, the Hermitian Euclidean Dirac matrices $\gamma^\mu = -\mathrm{i}\bigl(\begin{smallmatrix}0&\sigma_E^\mu\\\bar{\sigma}_E^\mu&0\end{smallmatrix}\bigr)$ evaluate to $\gamma^0 = -\bigl(\begin{smallmatrix}0&\mathbf{1}_2\\\mathbf{1}_2&0\end{smallmatrix}\bigr)$ and $\gamma^k = \bigl(\begin{smallmatrix}0&-\mathrm{i}\sigma_k\\\mathrm{i}\sigma_k&0\end{smallmatrix}\bigr)$ ($k=1,2,3$) with $\gamma_5 = \gamma^0\gamma^1\gamma^2\gamma^3 = \operatorname{diag}(\mathbf{1}_2, -\mathbf{1}_2)$, and the charge-conjugation matrix is $C = (C^{\alpha\beta}) = \operatorname{diag}(\varepsilon^{ab}, \varepsilon_{\dot a\dot b}) = \operatorname{diag}(\varepsilon, -\varepsilon)$ with $\varepsilon = \bigl(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\bigr)$. Verified all downstream identities across every chapter: $C^{\mathsf{T}} = C^{-1} = -C$, $(C\gamma^\mu)^{\mathsf{T}} = C\gamma^\mu \iff C\gamma^\mu = -(\gamma^\mu)^{\mathsf{T}}C$, $C\gamma_5 = \gamma_5^{\mathsf{T}}C$, $\mathcal{J} := -C\gamma_5 = \operatorname{diag}(-\varepsilon, -\varepsilon)$ real orthogonal with $\det\mathcal{J} = 1$, $\mathcal{J}C = C\mathcal{J}$, and $\mathcal{J}\overline{\gamma^\mu} = \gamma^\mu\mathcal{J}$ for all $\mu\in\{0,1,2,3\}$, plus simultaneous reality of $(\gamma^0, \gamma_5, C)$ used in Section 9.2 reflection positivity.


---

## Round 12 — `2026-12-31 21:41 PST`

**Location:** Section 2.3 (`Exact chiral symmetry and its anomaly`, Equation `(2.22)`), Page 17 + Global $\theta$-angle question

### Comment 12.1 — Drop unneeded $D_t$ in `(2.22)`, denote the generating functional by $\mathrm{e}^{W(U;\eta)}$, and clarify construction for all $\theta \in (-\pi, \pi]$
- **Selected excerpt:**
  ```text
  (2.22)
  ```
- **Verbatim user comment & question:**
  > why do we need D_t? 
  > do not name is G, but e^{W}
  >
  > 以及，我们究竟构造了theta=0的N=1SYM，还是所有theta的N=1 SYM？ 后者会好得多
- **Resolution:**
  1. Dropped the unneeded homotopy parameter $t$ from Eq. `(2.22)` (noting in Definition 2.4 that $D_t = t + (1 - t)D$ is used solely in Section 2.5 to fix the sign $\operatorname{Pf}(C D) \ge 0$ by homotopy from $D_1 = \mathbf{1}$ to $D_0 = D$) and replaced $\mathcal{G}_t(U;\eta)$ / $\mathcal{G}_0(U;\eta)$ in Eqs. `(2.22)`–`(2.23)` by $\mathrm{e}^{W(U;\eta)} = \int\mathrm{d}\lambda\,\exp(\frac{1}{2}\lambda^{\mathsf{T}} C D\lambda + \eta^{\mathsf{T}}\lambda)$ (with $W(U;\eta) = \log\operatorname{Pf}(C D) - \frac{1}{2}\eta^{\mathsf{T}}(C D)^{-1}\eta$ when $D$ is invertible, and $\mathrm{e}^{W(U;\eta)}$ standing directly for the Berezin polynomial where $D$ has zero modes), so Lüscher's axial identity reads $\mathrm{e}^{W(U;\,(\mathrm{e}^{\mathrm{i}\varphi\Gamma})^{\mathsf{T}}\eta)} = \mathrm{e}^{\mathrm{i}\varphi\nu}\,\mathrm{e}^{W(U;\eta)}$.
  2. Documented in Section 2.4 (`Consequence.`) and Section 15 (`Uniqueness`)—and proved step-by-step in chat—that unlike pure Yang–Mills theory (where $\theta \neq 0$ causes a complex-measure sign problem), our exact-chiral overlap construction **constructs the continuum limit for all $\theta \in (-\pi, \pi]$ simultaneously**: on the admissible lattice, $\nu_{\mathbf{2}}(U) = \frac{1}{4}\nu(U) \in \mathbb{Z}$ is an exact integer topological charge (Theorem 2.10), $\mathcal{Z}_{\ell,N}^{(\theta)} = \mathcal{Z}_{\ell,N}^{(0)} > 0$ is strictly $\theta$-independent because $\operatorname{Pf}(C D) = 0$ whenever $\nu \neq 0$, and inserting $\mathrm{e}^{\mathrm{i}\theta\nu_{\mathbf{2}}(U)} = \mathrm{e}^{\mathrm{i}\frac{\theta}{4}\nu(U)}$ is absorbed **identically at every finite lattice spacing** by Lüscher's chiral rotation $\varphi = \frac{\theta}{4}$ (Eq. `(2.23)` and Theorem 6.1(a)), preserving reflection positivity, Poincaré invariance, $e = 0$, and the supercharge algebra while rotating chiral phases by $\mathrm{e}^{\mathrm{i}\frac{\theta}{4} q}$ (with $\theta \mapsto \theta + 2\pi$ permuting the two $\mathbb{Z}_4/\mathbb{Z}_2$ chiral sectors).


---

## Round 13 — `2026-12-31 22:04 PST`

**Location:** Section 2.4 (`The index is a multiple of four`, right after Theorem 2.10 through Lemma 2.11), Pages 17–18 (`6` inline comments)

### Comment 13.1 — Remove defensive `"no circle between the theorem and Definition 2.1"` remark
- **Selected excerpt:**
  ```text
  The number \varepsilon_* is constructed in the proof from the operators H_\rho only, so there is no circle
  between the theorem and Definition 2.1.
  ```
- **Verbatim user comment:**
  > 有点泄露，这句话无所谓，还是别了
- **Resolution:** Deleted the defensive meta-commentary paragraph completely.

### Comment 13.2 — Open the proof strategy explicitly via topological $K$-theory
- **Selected excerpt:**
  ```text
  The idea is this
  ```
- **Verbatim user comment:**
  > 应该说now we start to prove it：We can use the idea related to K theory:
- **Resolution:** Opened directly after Theorem 2.10 with `"We now turn to the proof of Theorem 2.10, using an idea from topological K-theory"` and stated the $K$-theoretic rank-and-$c_2$ bundle comparison up front ($\operatorname{Ad}\oplus 5\cdot\mathbf{1}$ vs. $4\cdot\mathbf{2}$ both having rank $8$ and matching Dynkin index $4 = 4\cdot 1$).

### Comment 13.3 — Specify the vector space of the reference vector $q$
- **Selected excerpt:**
  ```text
  a reference vector q
  ```
- **Verbatim user comment:**
  > 在什么vectorspace
- **Resolution:** Specified immediately on first entry that $q = (q_0, q_1)$ lies in the two-doublet representation space $\mathbf{2}\oplus\mathbf{2} = \mathbb{C}^2\oplus\mathbb{C}^2 \cong \mathbb{C}^4$ (with unit norm $\lvert q\rvert = 1$ defining the unit seven-sphere $S^7 \subset \mathbb{C}^2\oplus\mathbb{C}^2$).

### Comment 13.4 — Add explicit contrast transition `"However, a pair of doublets..."`
- **Selected excerpt:**
  ```text
  A p
  ```
- **Verbatim user comment:**
  > However, A.
- **Resolution:** Rewrote the transition contrasting the obstructed single doublet ($S^3 \subset \mathbb{C}^2$, $\pi_3(S^3)=\mathbb{Z}$) with two doublets as `"However, a pair of doublets q = (q_0, q_1) \in \mathbb{C}^2\oplus\mathbb{C}^2 does: its unit sphere is S^7..."`.

### Comment 13.5 & Comment 13.6 — Clarify $P_c(gq) = g P_c(q)$ and write the clutching map in explicit $\operatorname{SU}(2)$ doublet spinor index notation
- **Selected excerpts:**
  ```text
  so q \mapsto gq changes P_c into g P_c
  ```
  ```text
  gq_1).
  ```
- **Verbatim user comments:**
  > what do you mena by g P_c
  >
  > 如果可能，我建议你保留指标，用spinor的记号写，起码我们还熟悉一点。
- **Resolution:** Rewrote `The clutching map in doublet spinor indices.` and **Lemma 2.11** using typed two-component $\operatorname{SU}(2)$ doublet spinor indices $i, j, k \in \{1, 2\}$ (with $\varepsilon^{12} = 1 = -\varepsilon_{12}$) paired cleanly against singlet multiplicity indices $r, s \in \{1, 2\}$: for $q_c = (q_c^i) \in \mathbb{C}^2$ transforming as $(g q_c)^i = g^i{}_j q_c^j$, $\operatorname{SU}(2)$ pseudoreality $\varepsilon^{ij}\overline{g^j{}_l} = g^i{}_k\varepsilon^{kl}$ makes the charge-conjugated column $\tilde{q}_c^i := -\varepsilon^{ij}\overline{q_c^j} = (-\overline{q_c^2}, \overline{q_c^1})^{\mathsf{T}}$ transform with the same left factor $(\widetilde{g q_c})^i = g^i{}_k \tilde{q}_c^k$, so the $2\times 2$ matrix $(P_c(q))^i{}_r := (q_c^i\ \tilde{q}_c^i)$ satisfies $(P_c(gq))^i{}_r = g^i{}_j(P_c(q))^j{}_r$, i.e. $P_c(gq) = g\,P_c(q)$ (left multiplication of the $2\times 2$ matrix $P_c(q)$ by $g \in \operatorname{SU}(2)$), and every index contraction in $(K_q(v,w))_1{}^i{}_s = v^i{}_j(P_1(q))^j{}_s + (P_0(q))^i{}_r w^r{}_s$ and $(K_q(v,w))_2{}^r{}_j = -(P_0(q)^\dagger)^r{}_i v^i{}_j + w^r{}_s(P_1(q)^\dagger)^s{}_j$ pairs upper and lower doublet/singlet indices manifestly.


---

## Round 14 — `2026-12-31 23:47 PST`

**Location:** Sections 2.4–2.6 (`The index is a multiple of four`, `The sign of the gluino integral`, `Expectation values and exact identities`), Pages 18–23 (`4` inline comments)

### Comment 14.1 — Define `Lipschitz constant`
- **Selected excerpt:**
  ```text
  Lipschitz constant K
  ```
- **Verbatim user comment:**
  > what is Lipschitz constant
- **Resolution:** Defined Lipschitz continuity and the Lipschitz constant $K \ge 0$ explicitly in `\paragraph{The slowly varying section.}` right before Lemma 2.12: a map $f : X \to Y$ between subsets of Euclidean spaces has Lipschitz constant $K$ if $\lvert f(x) - f(x')\rvert \le K\lvert x - x'\rvert$ for all $x, x' \in X$, bounding its difference quotients (and $\lVert\mathrm{d}f\rVert$ wherever $f$ is differentiable) uniformly by $K$.

### Comment 14.2 — Add a zero-skip block in front of Section 2.4 deriving the continuum chiral anomaly and connecting it to the discrete lattice index analysis
- **Selected excerpt:**
  ```text
  Consequence. For \varphi = \pi/2 the phase in (2.23) equals 1 for every gauge field in the support of the weight. The substitution \lambda \longmapsto e^{i\frac{\pi}{2}\Gamma}\lambda ...
  ```
- **Verbatim user comment:**
  > I want to add a block in front of this subchapter: somewhat review the deriviation the chiral anomaly exactly (do not skip steps, use the most wisely mehtod), and show that the result is simialar. 
  > and what we do here is the discrete version of analyzis
- **Resolution:** Added a framed `convblock` (`Continuum chiral anomaly and the discrete lattice index`) at the beginning of Section 2.4 giving a zero-skip derivation of the Majorana gluino chiral anomaly by Fujikawa's path-integral Berezin Jacobian + McKean–Singer spectral pairing + Lichnerowicz plane-wave heat-kernel evaluation ($\delta_\varphi S_{\mathrm{f}} = \int\mathrm{d}^4x\,(\partial_\mu\varphi)j_5^\mu$, $D_{\mathrm{cont},\rho}^2 = \nabla^\mu\nabla_\mu - \frac{\mathrm{i}}{2}\gamma^\mu\gamma^\nu\rho(F_{\mu\nu})$, $\operatorname{Tr}_{\mathrm{spin}}(\gamma_5\gamma^\mu\gamma^\nu\gamma^\rho\gamma^\sigma) = 4\varepsilon^{\mu\nu\rho\sigma}$, $\lim_{M\to\infty}\operatorname{Tr}(\varphi\gamma_5\mathrm{e}^{D_{\mathrm{cont},\rho}^2/M^2}) = -\frac{1}{32\pi^2}\int\mathrm{d}^4x\,\varphi\,\varepsilon^{\mu\nu\rho\sigma}\operatorname{Tr}_{V_\rho}(\rho(F_{\mu\nu})\rho(F_{\rho\sigma}))$, and $\nu_{\operatorname{Ad}}^{\mathrm{cont}} = 4\nu_{\mathbf{2}}^{\mathrm{cont}} \in 4\mathbb{Z}$ via `(2.12)`), and explained side-by-side how Proposition 2.9 ($\Gamma = \gamma_5(1 - D)$, $\nu = \operatorname{Tr}\Gamma = n_+ - n_-$) and Theorem 2.10 (discrete operator comparison via `(2.12)` without smooth curvature forms) constitute the exact discrete lattice version of this analysis.

### Comment 14.3 — Illustrate the disconnected topological components of admissible gauge fields and remove the second sentence
- **Selected excerpt:**
  ```text
  The set of admissible gauge fields may have several components, distinguished for example by \nu. The homotopy moves t at fixed U without passing between components
  ```
- **Verbatim user comment:**
  > 前一句很有启发，配个图；后一句很蠢
- **Resolution:** Deleted the second sentence (`The homotopy moves t at fixed U without passing between components.`), sharpened the geometric explanation of how excising the rough-plaquette barrier $\max_p\lVert 1 - U_p\rVert \ge \varepsilon_0$ (where $H(U)$ can close its spectral gap) partitions the connected link manifold $\operatorname{SU}(2)^{4n^4}$ into disconnected topological sectors $\mathcal{U}_{\nu_{\mathbf{2}}}$ labelled by $\nu = 4\nu_{\mathbf{2}} \in 4\mathbb{Z}$, and added the adjacent vector diagram **Figure 2.5** (`\label{fig:lattice-sectors}`) illustrating the sectors $\mathcal{U}_{-1}, \mathcal{U}_0, \mathcal{U}_{+1}$ separated by $\det H = 0$ rough-plaquette barriers.

### Comment 14.4 — Explain the origin of `the 384 signed permutations R of the axes`
- **Selected excerpt:**
  ```text
  the 384 signed permutations R of the axe
  ```
- **Verbatim user comment:**
  > 这是哪里来的，啥玩意
- **Resolution:** Explained explicitly in Proposition 2.16(i) (and in chat) that $384 = 2^4 \cdot 4! = 16 \cdot 24$ is the order of the four-dimensional hypercubic point group $W(B_4) = \{\pm 1\}^4 \rtimes S_4 \subset \operatorname{O}(4)$ of the lattice $\mathbb{Z}^4$, combining all $4! = 24$ coordinate-axis permutations $\pi \in S_4$ with all $2^4 = 16$ sign flips $x_\mu \mapsto \pm x_{\pi(\mu)}$, generated by coordinate reflections ($\mathsf{n} = \hat\mu$) and diagonal swap-reflections ($\mathsf{n} = (\hat\mu \pm \hat\nu)/\sqrt{2}$).


---

## Round 15 — `2027-01-01 02:38 PST`

**Location:** Section 2.6 (`Expectation values and exact identities`, Proposition 2.16(i)), Page 24 (`1` inline comment)

### Comment 15.1 — Add a block showing that the lattice gluino hyperplane reflection $\lambda(x) \mapsto \mathrm{i}(\gamma\cdot\mathsf{n})\gamma_5\,\lambda(R^{-1}x)$ is identical to the continuum Majorana reflection symmetry
- **Selected excerpt:**
  ```text
  The reflection R along a unit vector n = \hat\mu or (\hat\mu \pm \hat\nu)/\sqrt{2} acts on the gluino by \lambda(x) \mapsto i(\gamma \cdot n)\gamma_5 \lambda(R^{-1}x).
  ```
- **Verbatim user comment:**
  > 加一个小block，对比它和连续理论里这个是一样的，合理的。这个反射对称我之前没怎么听说过
- **Resolution:** Added a framed `convblock` (`Continuum Pin(4) hyperplane reflections and Majorana parity`) immediately after the proof of Proposition 2.16 deriving $\Sigma_{\mathsf{n}} = \mathrm{i}(\gamma\cdot\mathsf{n})\gamma_5$ directly from invariance of the continuum Majorana action $S_{\mathrm{f}}(\lambda) = \frac{1}{2g^2}\int\mathrm{d}^4x\,\lambda^{\mathsf{T}} C\,\gamma^\mu\nabla_\mu\lambda$ ($\Sigma^{-1}\gamma^\mu\Sigma = R^\mu{}_\nu\gamma^\nu$ fixes $\Sigma = \zeta(\gamma\cdot\mathsf{n})\gamma_5$, and Majorana charge-conjugation invariance $\Sigma^{\mathsf{T}} C\Sigma = -\zeta^2 C = +C$ forces $\zeta = \pm\mathrm{i}$, with $\Sigma_{\mathsf{n}}^2 = \mathbf{1}_4$ and $\det\Sigma_{\mathsf{n}} = +1$), showing that pairs $\Sigma_{\mathsf{n}_2}\Sigma_{\mathsf{n}_1} = (\gamma\cdot\mathsf{n}_2)(\gamma\cdot\mathsf{n}_1) \in \operatorname{Spin}(4)$ give continuum rotations while the triple spatial product $\Sigma_{\hat{1}}\Sigma_{\hat{2}}\Sigma_{\hat{3}} = \mathrm{i}\gamma^0$ ($(\mathrm{i}\gamma^0)^2 = -\mathbf{1}_4 = (-1)^F$) reproduces standard $(3+1)$-dimensional Minkowski Majorana 3D spatial parity $P : (x^0, \mathbf{x}) \mapsto (x^0, -\mathbf{x})$, and showing why the two sign flips of $\gamma_5$ and $\operatorname{sgn}(-H) = -\operatorname{sgn} H$ cancel in $D = \frac{1}{2}(1 + \gamma_5\operatorname{sgn} H)$.
