# Supercurrent Coincident Contact Renormalization, Electric-Magnetic Dim-7/2 Channel Alignment, and Lattice Anomalous SUSY Variations of Chiral and Semi-Chiral Composite Operators

- **Task:** Workstream 5 supplier (`E01`--`E16` / [Issue #16](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/16) in `NOVEMBER-CONSTRUCTION-PRIORITY.md` Row 5)
- **Target gates addressed (conditional supplier scope):** `E05`--`E16` (`T1s`, `T2b` of `#16`, plus semi-chiral composite lift `Q_-(Tr(f_{++} f_{++}))`)
- **Human operator:** Li Botao
- **AI system:** Google Antigravity (Gemini)
- **Branch:** `work/16-november-supercurrent-semichiral-contacts`
- **Base commit SHA:** `2bc49aaff6fcbe8e9540c05a3938772989327073`
- **Date:** 2026-12-01

---

## 1. Scope, Regulator Dictionary, Grading Discipline, and Conditional Interfaces

### 1.1 Exact Lattice Model and Spinor-Scalar Grading Discipline

We work on the exact four-dimensional compact $SU(2)$ Wilson-Majorana thermal lattice model fixed in `n1/research/stage30_20261124/wilson/ward/current_and_ward.md` (`CW`), `source_link_derivative.md` (`SLD`), `thermal_channels.md` (`E01`), `n1/research/team_20261124/b08/README.md` (`B08`), and `n1/research/team_20261124/e07/README.md` (`E07`):

- **Lattice and fields:** $\Lambda_N = (\mathbb{Z}/N\mathbb{Z})^4$ with $3 \mid N$, physical box side $\ell > 0$, spacing $a_N = \ell / N$, volume $V = N^4$. Fundamental links $U_{x,\mu} \in SU(2)$ are periodic in all four directions with anti-Hermitian color generators $T_a = -i\sigma_a/2$ ($\operatorname{tr}_{\mathbf{2}}(T_a T_b) = -\frac{1}{2}\delta_{ab}$, so for $X = X^a T_a$ and $Y = Y^b T_b$, $\sum_{a=1}^3 X^a Y^a = -2\operatorname{tr}_{\mathbf{2}}(X Y)$). The single adjoint Majorana gluino $\lambda_x^a \in \mathcal{G}^{(1)} \otimes \mathbb{C}^4$ ($a = 1,2,3$) is periodic in space ($\mu = 1,2,3$) and antiperiodic across the temporal seam ($\mu = 0$).
- **Actions and measure:** With $\beta_N = 4/g_N^2$ and dimensionless bare mass $|m_N| \le 1/2592$,
  $$
  S_{\mathrm{total},N}(U, \lambda; m_N) = \frac{S_W(U)}{g_N^2} + \frac{1}{2}\lambda^T C D_W(m_N; U)\lambda, \qquad S_W(U) = 2\sum_p \bigl(2 - \operatorname{tr}_{\mathbf{2}} U_p\bigr), \tag{1}
  $$
  where $D_W(m_N; U) = K + W + m_N$ splits into the central covariant Dirac operator $K = \frac{1}{2}\sum_{\mu=0}^3 \gamma_\mu(T_\mu - T_\mu^\dagger)$, the Wilson Laplacian $W = \sum_{\mu=0}^3\bigl[1 - \frac{1}{2}(T_\mu + T_\mu^\dagger)\bigr]$, and the bare mass $m_N$ (`CW` Eq. (9)). Unnormalized expectations $\widehat{\langle\Phi\rangle}_N := \int \mathrm{d}H(U)\,e^{-S_W(U)/g_N^2}\int \mathrm{d}_C\lambda\, e^{-\frac{1}{2}\lambda^T C D_W(m_N;U)\lambda}\Phi(U,\lambda)$ are exact polynomials in $m_N$ on every kernel stratum without dividing by $\operatorname{Pf}(C D_W)$, and normalized expectations $\langle\Phi\rangle_N := \widehat{\langle\Phi\rangle}_N / Z_N(m_N)$ are well-defined throughout $|m_N| \le 1/2592$ since $Z_N(m_N) > 0$ (`B08` P1 / `TM(8)`).

- **Strict Spinor vs Scalar Grading Separation:** Let $F_{\mu\nu}^{(N)}(x) = \frac{1}{8}\sum_{p \in \mathrm{clover}_{\mu\nu}(x)}(U_p - U_p^{-1}) = F_{\mu\nu}^a(x) T_a$ be the anti-Hermitian clover curvature (`CW` Eq. (4)) and $\gamma(F^a) := \frac{1}{2}\sum_{\rho,\sigma}\gamma^{\rho\sigma} F^a_{\rho\sigma} = \sum_{\rho < \sigma}\gamma_\rho\gamma_\sigma F^a_{\rho\sigma}$. Two distinct operators share mass-tuning roles and must never be conflated in grading or spinor rank:
  1. **Dimension-$3$ Grassmann-even scalar gluino mass density:**
     $$
     \mathcal{M}_N(x) := \frac{1}{2}\sum_{a=1}^3 \lambda_x^{aT} C \lambda_x^a = -\operatorname{tr}_{\mathbf{2}}\!\bigl(\lambda_x^T C \lambda_x\bigr) \in \mathcal{G}^{\mathrm{even}}, \qquad \frac{\partial S_{\mathrm{total},N}}{\partial m_N} = \sum_{x \in \Lambda_N} \mathcal{M}_N(x). \tag{2}
     $$
  2. **Dimension-$7/2$ Grassmann-odd 4-spinor curvature-gluino operator:**
     $$
     \chi_N(x) := \sum_{a=1}^3 \gamma\bigl(F_x^a\bigr)\lambda_x^a = -\sum_{\rho,\sigma=0}^3 \gamma^{\rho\sigma}\operatorname{tr}_{\mathbf{2}}\!\bigl(F_{\rho\sigma}^{(N)}(x)\lambda(x)\bigr) = \chi^E_N(x) + \chi^B_N(x) \in \mathcal{G}^{\mathrm{odd}} \otimes \mathbb{C}^4, \tag{3}
     $$
     where under the 96-element spatially cubic antiperiodic thermal coordinate group $G_{96} = (\mathbb{Z}_2^3 \rtimes S_3) \times \mathbb{Z}_2^{\mathrm{time}}$ (`E01` Eqs. (1)--(3)), $\chi_N(x)$ decomposes into the two linearly independent $G_{96}$-invariant dimension-$7/2$ spinors
     $$
     \chi^E_N(x) := \sum_{i=1}^3\sum_{a=1}^3 \gamma_0\gamma_i F^a_{0i}(x)\lambda_x^a = -2\sum_{i=1}^3 \gamma^{0i}\operatorname{tr}_{\mathbf{2}}\!\bigl(F_{0i}^{(N)}(x)\lambda(x)\bigr), \tag{4a}
     $$
     $$
     \chi^B_N(x) := \sum_{1 \le i < j \le 3}\sum_{a=1}^3 \gamma_i\gamma_j F^a_{ij}(x)\lambda_x^a = -2\sum_{1 \le i < j \le 3} \gamma^{ij}\operatorname{tr}_{\mathbf{2}}\!\bigl(F_{ij}^{(N)}(x)\lambda(x)\bigr). \tag{4b}
     $$

### 1.2 Explicit Covariant Improvement / Mixing Current $T^\mu_N(x)$

In `CW` Eq. (5), the bare lattice supercurrent is $S^\mu_N(x) := \sum_{a=1}^3 \gamma(F_x^a)\gamma^\mu \lambda_x^a = -\gamma^{\rho\sigma}\gamma^\mu \operatorname{tr}_{\mathbf{2}}(F_{\rho\sigma}^{(N)}(x)\lambda(x))$. To promote the temporal mixing operator $T_0 = \sum_{i,a}\gamma_i F^a_{0i}\lambda^a$ of `B08` Eq. (18) to a full four-vector spin-$3/2$ current covariant under all $384$ hypercubic transformations of $O(4, \mathbb{Z})$ (and hence under $G_{96}$), define
$$
T^\mu_N(x) := \sum_{\nu=0}^3\sum_{a=1}^3 \gamma_\nu F^a_{\mu\nu}(x)\lambda_x^a = -2\sum_{\nu=0}^3 \gamma_\nu \operatorname{tr}_{\mathbf{2}}\!\bigl(F_{\mu\nu}^{(N)}(x)\lambda(x)\bigr) \qquad (\mu = 0,1,2,3). \tag{5}
$$

### Lemma 1.1 (Exact Clifford Identity Linking $S^\mu_N$, $T^\mu_N$, and $\gamma^\mu \chi_N$)

At every site $x \in \Lambda_N$ and for every direction $\mu \in \{0,1,2,3\}$:
1. At $\mu = 0$, $T^0_N(x) = \sum_{i=1}^3\sum_a \gamma_i F^a_{0i}(x)\lambda_x^a$ coincides identically with $T_0(x)$ of `B08` Eq. (18).
2. In the Euclidean Clifford algebra $\{\gamma_\mu, \gamma_\nu\} = 2\delta_{\mu\nu} I_4$,
   $$
   \gamma^\mu \chi_N(x) - S^\mu_N(x) = 2\,T^\mu_N(x), \qquad S^\mu_N(x) + A_N T^\mu_N(x) = \Bigl(1 - \frac{A_N}{2}\Bigr) S^\mu_N(x) + \frac{A_N}{2}\gamma^\mu \chi_N(x). \tag{6}
   $$
3. Consequently, the renormalized lattice supercurrent candidate
   $$
   S^\mu_{\mathrm{ren},N}(x) := Z_{S,N}\Bigl(S^\mu_N(x) + A_N T^\mu_N(x)\Bigr) \tag{7}
   $$
   spans the complete Curci-Veneziano / Taniguchi $(S^\mu, \gamma^\mu\chi)$ dimension-$7/2$ current mixing plane, and its central divergence $\sum_{\mu=0}^3 \partial^c_\mu T^\mu_N(x)$ equals the sum of the first three total-derivative channels $(A_1+B_1) + (A_2+B_2) + (A_3+B_3)$ of `E01` (`thermal_channels.md` Eq. (8)) up to the lattice product defect $R^{(T)}_{\mathrm{product}}(x)$ of Eq. (11) of `CW`.

**Proof.** Using `CW` Eq. (12), $\gamma^{\rho\sigma}\gamma^\mu = \gamma^{\rho\sigma\mu} + \delta_{\sigma\mu}\gamma^\rho - \delta_{\rho\mu}\gamma^\sigma$, whereas $\gamma^\mu\gamma^{\rho\sigma} = \gamma^{\mu\rho\sigma} + \delta_{\mu\rho}\gamma^\sigma - \delta_{\mu\sigma}\gamma^\rho = \gamma^{\rho\sigma\mu} + \delta_{\mu\rho}\gamma^\sigma - \delta_{\mu\sigma}\gamma^\rho$. Subtracting gives $\frac{1}{2}(\gamma^\mu\gamma^{\rho\sigma} - \gamma^{\rho\sigma}\gamma^\mu)F^a_{\rho\sigma} = \delta_{\mu\rho}\gamma^\sigma F^a_{\rho\sigma} - \delta_{\mu\sigma}\gamma^\rho F^a_{\rho\sigma} = 2\sum_\nu \gamma_\nu F^a_{\mu\nu}$, establishing (6). At $\mu = 0$, $F^a_{00} = 0$ gives $T^0_N = \sum_{i=1}^3\sum_a \gamma_i F^a_{0i}\lambda^a$. Applying the exact midpoint Leibniz identity (`CW` Eq. (11)) to $\sum_\mu \partial^c_\mu(\sum_\nu \gamma_\nu F^a_{\mu\nu}\lambda^a)$ produces $(A_1+B_1) + (A_2+B_2) + (A_3+B_3) + R^{(T)}_{\mathrm{product}}$. $\square$

### 1.3 Conditional Upstream Interfaces

All continuum, critical-mass, and source-transport claims below that go beyond exact finite-lattice identities are stated conditionally on explicit interfaces (never treating open gates `B08`, `C14`, `C18`, `D04`, `E07`--`E16` as closed on `main`):
- **`H-B08` (Critical Soft-Mass Trajectory, `B08` / `#15`):** Existence of a bare-mass sequence $m_N \in [-1/2592, 1/2592]$ along $g_N^2 = K_0/\log N$ (or fixed terminal coupling `RC'`) such that $\delta_N(m_N) \ne 0$ and $N\mathfrak{m}^{\mathrm{sym}}_N(m_N) \to 0$.
- **`H-C18` (Transported Source & Signed Normalization Bounds, `C14`/`C18` / `#145`, `#153`):** Uniform continuum bounds $\|O\|_{\mathrm{src},N} \le C_O$ on renormalized physical composite insertions across the signed Pfaffian denominator $Z_N(m_N) > 0$.
- **`H-OPE-T` (Short-Distance Thermal Condensate Decay, for `T1s`):** At physical separations $r = a_N t_N \ll \beta_{\mathrm{th}} = a_N N_t$, the $O(4,\mathbb{Z})$-odd finite-temperature minus whole-space $\mathbb{Z}^4$ connected correlators obey the dimension-$4$ stress/action-anisotropy thermal OPE bounds:
  1. for the dimension-$7/2$ probe two-point correlator ($\dim(\chi_{\mathrm{phys}}\chi_{\mathrm{phys}}) = 7$), $|\langle \chi_{\mathrm{phys}}(x)\chi_{\mathrm{phys}}(0)\rangle_{\beta_{\mathrm{th}}} - \langle \chi_{\mathrm{phys}}(x)\chi_{\mathrm{phys}}(0)\rangle_\infty|_{O(4)\text{-odd}} \le C_{\mathrm{th},\chi}\,|x|^{-7}(|x|/\beta_{\mathrm{th}})^4 = C_{\mathrm{th},\chi}\,|x|^{-3}\beta_{\mathrm{th}}^{-4}$ (3D slice-summed at radius $r$: $\le C'_{\mathrm{th},\chi}\,\beta_{\mathrm{th}}^{-4}$, vs the whole-space slice-summed probe denominator $G^\chi_{\mathrm{phys}}(r) \ge c_\chi\,r^{-4}$);
  2. for the pairing of the dimension-$9/2$ subtracted Ward remainder $B_{\mathrm{rem},\mathrm{phys}}(x)$ with the dimension-$7/2$ probe $\chi_{\mathrm{phys}}(0)$ ($\dim = 9/2 + 7/2 = 8$), $|\langle B_{\mathrm{rem},\mathrm{phys}}(x)\chi_{\mathrm{phys}}(0)\rangle_{\beta_{\mathrm{th}}} - \langle B_{\mathrm{rem},\mathrm{phys}}(x)\chi_{\mathrm{phys}}(0)\rangle_\infty|_{O(4)\text{-odd}} \le C_{\mathrm{th},B}\,|x|^{-8}(|x|/\beta_{\mathrm{th}})^4 = C_{\mathrm{th},B}\,|x|^{-4}\beta_{\mathrm{th}}^{-4}$, whose 3D spatial slice sum over volume $\propto r^3$ is bounded by $C_{\mathrm{th}}\,r^{-8}(r/\beta_{\mathrm{th}})^4\cdot r^3 = C_{\mathrm{th}}\,r^{-1}\beta_{\mathrm{th}}^{-4}$.

---

## 2. Theorem 1: Exact Lattice Supercurrent Insertion Ward Identity, Coincident Contact Decomposition, and `T1s` Electric-Magnetic Alignment

### 2.1 Rescaled Physical Units and Exact Insertion Identity (`E05`--`E12`, `T2b`)

Convert from dimensionless cell variables $(U, \lambda_{\mathrm{cell}}, \xi_{\mathrm{cell}})$ of `CW` to physical lattice densities at spacing $a_N = \ell/N$ (`E07` Section 0):
$$
\begin{aligned}
\lambda_{\mathrm{phys}}(x) &:= a_N^{-3/2}\lambda_{\mathrm{cell}}(x), \qquad F^{\mathrm{phys}}_{\mu\nu}(x) := a_N^{-2} F^{(N)}_{\mu\nu}(x), \qquad \nabla^c_\mu f(x) := \frac{f(x + \hat{\mu}) - f(x - \hat{\mu})}{2 a_N}, \\
S^\mu_{\mathrm{phys},N}(x) &:= a_N^{-7/2} S^\mu_N(x), \qquad T^\mu_{\mathrm{phys},N}(x) := a_N^{-7/2} T^\mu_N(x), \qquad \chi_{\mathrm{phys},N}(x) := a_N^{-7/2}\chi_N(x),
\end{aligned} \tag{8}
$$
and write $S^\mu_{\mathrm{ren},N}(x) := Z_{S,N}\bigl(S^\mu_{\mathrm{phys},N}(x) + A_N T^\mu_{\mathrm{phys},N}(x)\bigr)$ (where the canonical $1/g_N$ factor of `CW` Section 1 is absorbed into $Z_{S,N} = \tilde{Z}_{S,N} / g_N$). For a smooth antiperiodic spinor test profile $\alpha(x)$ ($\alpha_{\mathrm{cell}}(x) = a_N^{-1/2}\alpha(x)$), define the physical-unit lattice SUSY variation (`CW` Eq. (15)) on any observable $\mathcal{O}(U, \lambda)$ by
$$
\bigl(\delta^{\mathrm{lat}}_\alpha \mathcal{O}\bigr) := g_N\,Q_{a_N^{-1/2}\alpha}\,\mathcal{O}, \tag{9}
$$
so on smooth fields $\delta^{\mathrm{lat}}_\alpha A_\mu(x) = g_N \lambda_{\mathrm{phys}}^T(x) C \gamma_\mu \alpha(x) + O(a_N)$ and $\delta^{\mathrm{lat}}_\alpha \lambda_{\mathrm{phys}}(x) = -\gamma(F^{\mathrm{phys}}(x))\alpha(x) + O(a_N^2)$ carry zero extraneous powers of $a_N$.

For a composite insertion $\mathcal{O}_{\mathrm{comp}}(y)$ supported in a stencil of radius $r_0$ cells around $y \in \Lambda_N$, antiperiodic summation by parts over the full torus $\Lambda_N$ relates the improvement current pairing to its central divergence with **zero boundary defect**:
$$
\sum_{x \in \Lambda_N}\sum_{\mu=0}^3 a_N^4\bigl(\nabla^c_\mu\alpha\bigr)^T(x)\,C\,T^\mu_{\mathrm{phys},N}(x) = -\sum_{x \in \Lambda_N}\sum_{\mu=0}^3 a_N^4\,\alpha^T(x)\,C\,\bigl(\nabla^c_\mu T^\mu_{\mathrm{phys},N}\bigr)(x).
$$
Using the discrete collar indicator $\mathbf{1}_{\mathcal{B}_{r_{\mathrm{col}}}(y)}(x)$ on $\mathcal{B}_{r_{\mathrm{col}}}(y) := \{x \in \Lambda_N : |x - y|_\infty \le r_{\mathrm{col},N}\}$ ($r_{\mathrm{col},N} > r_0 + 2$; cf. the functional-calculus high-energy split $D_W^{-1} = C_b + L_b$ of `local_high_energy_subtraction.md` Eqs. (3)--(4)), we split this divergence pairing into a **boundary-free coincident collar contact** inside $\mathcal{B}_{r_{\mathrm{col}}}(y)$ and a **separated bulk defect** outside $\mathcal{B}_{r_{\mathrm{col}}}(y)$:
$$
\mathcal{C}^{\mathrm{contact}}_{\alpha,\mathrm{UV}}\bigl(\mathcal{O}_{\mathrm{comp}}; y\bigr) := A_N \sum_{x \in \mathcal{B}_{r_{\mathrm{col}}}(y)} a_N^4\,\alpha^T(x)\,C\,\bigl(\nabla^c_\mu T^\mu_{\mathrm{phys},N}\bigr)(x)\,\mathcal{O}_{\mathrm{comp}}(y) + \mathcal{C}^{\mathrm{sub}}_{\alpha,N}\bigl(\mathcal{O}_{\mathrm{comp}}; y\bigr), \tag{10}
$$
where $\mathcal{C}^{\mathrm{sub}}_{\alpha,N}(\mathcal{O}_{\mathrm{comp}}; y)$ collects the exact $\delta^{\mathrm{lat}}_\alpha$ variation and short-distance subtraction of any additive UV counterterms inside $\mathcal{O}_{\mathrm{comp}}(y)$.

### Theorem 1A (Exact Undivided Lattice Supercurrent Ward Identity with Composite Insertions)

For every finite lattice $\Lambda_N$ ($3 \mid N$), every bare mass $m_N \in [-1/2592, 1/2592]$, every antiperiodic spinor profile $\alpha : \Lambda_N \to \mathbb{C}^4$, and every polynomial gauge-gluino composite observable $\mathcal{O}_{\mathrm{comp}}(y)$ (even or odd Grassmann parity), the undivided Berezin + Haar integral satisfies the exact identity
$$
\begin{aligned}
\sum_{x \in \Lambda_N}\sum_{\mu=0}^3 a_N^4\,\bigl(\nabla^c_\mu \alpha\bigr)^T(x)\,C\,\bigl\langle S^\mu_{\mathrm{ren},N}(x)\,\mathcal{O}_{\mathrm{comp}}(y)\bigr\rangle_N
&= -Z_{S,N}\Bigl\langle \bigl(\delta^{\mathrm{lat}}_\alpha \mathcal{O}_{\mathrm{comp}}\bigr)(y) + \mathcal{C}^{\mathrm{contact}}_{\alpha,\mathrm{UV}}\bigl(\mathcal{O}_{\mathrm{comp}}; y\bigr)\Bigr\rangle_N \\
&\quad + Z_{S,N}\,\mathfrak{m}^{\mathrm{sym}}_N\,\bigl\langle \chi_{\mathrm{phys},N}(\alpha)\,\mathcal{O}_{\mathrm{comp}}(y)\bigr\rangle_N \\
&\quad + Z_{S,N}\,\frac{\Delta\hat{\mu}_{EB,N}}{a_N}\,\bigl\langle \chi^-_{\mathrm{phys},N}(\alpha)\,\mathcal{O}_{\mathrm{comp}}(y)\bigr\rangle_N \\
&\quad + Z_{S,N}\,\Bigl\langle B^{\mathrm{sub}}_{\mathrm{def},N}(\alpha; y)\,\mathcal{O}_{\mathrm{comp}}(y) + \mathcal{C}^{\mathrm{sub}}_{\alpha,N}\bigl(\mathcal{O}_{\mathrm{comp}}; y\bigr)\Bigr\rangle_N,
\end{aligned} \tag{11}
$$
where:
1. $\chi_{\mathrm{phys},N}(\alpha) := \sum_{x \in \Lambda_N} a_N^4\,\alpha^T(x) C \chi_{\mathrm{phys},N}(x)$ and $\chi^-_{\mathrm{phys},N}(\alpha) := \frac{1}{2}\sum_{x \in \Lambda_N} a_N^4\,\alpha^T(x) C\bigl(\chi^E_{\mathrm{phys},N}(x) - \chi^B_{\mathrm{phys},N}(x)\bigr)$ pair the antiperiodic commuting spinor $\alpha$ with the **dimension-$7/2$ odd 4-spinors** $\chi_N, \chi^-_N$ (yielding a **Lorentz-scalar, Grassmann-odd** pairing $\alpha^T C \chi \in \mathcal{G}^{\mathrm{odd}}$, so when $\mathcal{O}_{\mathrm{comp}}$ is Grassmann-odd -- as in `B08` where $\mathcal{O}_{\mathrm{comp}} = \chi_\beta(0)$ -- every expectation in (11) is Grassmann-even and non-trivial; when $\mathcal{O}_{\mathrm{comp}}$ is Grassmann-even, $\alpha$ is promoted to a Grassmann-odd parameter $\epsilon = \eta_{\mathrm{odd}}\alpha$ placed on the left so $\epsilon^T C S^\mu \in \mathcal{G}^{\mathrm{even}}$);
2. $\mathfrak{m}^{\mathrm{sym}}_N := \bigl(m_N + \frac{1}{2}(\hat{\mu}_{E,N} + \hat{\mu}_{B,N})\bigr)/a_N$ and $\Delta\hat{\mu}_{EB,N} := \hat{\mu}_{E,N} - \hat{\mu}_{B,N}$, with $(\hat{\mu}_{E,N}, \hat{\mu}_{B,N})$ defined at finite $N$ by the nonsingular $3\times 3$ subsystem of the `E07` Section 4 system;
3. $B^{\mathrm{sub}}_{\mathrm{def},N}(\alpha; y)$ is the exact $\mathcal{O}_{\mathrm{comp}}$-independent subtracted dimension-$9/2$+ bulk and outside-collar defect pairing:
   $$
   \begin{aligned}
   B^{\mathrm{sub}}_{\mathrm{def},N}(\alpha; y) &:= \sum_{x \in \Lambda_N} a_N^4\,\alpha^T(x) C \Bigl(a_N^{-9/2} B_{0,N}(x) - \frac{\hat{\mu}_{E,N}}{a_N}\chi^E_{\mathrm{phys},N}(x) - \frac{\hat{\mu}_{B,N}}{a_N}\chi^B_{\mathrm{phys},N}(x)\Bigr) \\
   &\quad - A_N \sum_{x \notin \mathcal{B}_{r_{\mathrm{col}}}(y)} a_N^4\,\alpha^T(x) C\,\bigl(\nabla^c_\mu T^\mu_{\mathrm{phys},N}\bigr)(x),
   \end{aligned} \tag{12}
   $$
   where $B_{0,N}(x) = -R(x) + \sum_a \gamma(F^a)(W\lambda)^a(x) + B_{\mathrm{cubic}}(x)$ (`B08` Eq. (24) / `CW` Eq. (19)).
4. **Zero-crossing validity:** Multiplying both sides of (11) by $Z_N(m_N)$ clears the partition denominator and turns (11) into a polynomial identity in $m_N$ valid across **every** real $m_N \in \mathbb{R}$ and every Dirac kernel stratum (`SLD` Eq. (7)).

**Proof.** Substitute $\xi_{\mathrm{cell}}(x) = a_N^{-1/2}\alpha(x)$ into `CW` Eq. (21) (multiplied by $-Z_{S,N}$):
$$
\sum_{x,\mu}(\partial^c_\mu \xi_x)^T C\,\bigl\langle Z_{S,N} S^\mu_N(x)\,\mathcal{O}_{\mathrm{comp}}(y)\bigr\rangle_N = -Z_{S,N} g_N\bigl\langle Q_\xi \mathcal{O}_{\mathrm{comp}}(y)\bigr\rangle_N + Z_{S,N}\sum_x \xi_x^T C\,\bigl\langle B_N(x)\,\mathcal{O}_{\mathrm{comp}}(y)\bigr\rangle_N.
$$
Using $a_N^4(\nabla^c_\mu\alpha)(x) S^\mu_{\mathrm{phys},N}(x) = a_N^4 (a_N^{-1}\partial^c_\mu\alpha)(x)(a_N^{-7/2} S^\mu_N(x)) = (\partial^c_\mu\xi_x) S^\mu_N(x)$ and $a_N^4 \alpha^T(x) C (a_N^{-9/2} B_N(x)) = \xi_x^T C B_N(x)$ verifies exact power matching ($4 - 1 - 7/2 = -1/2$ and $4 - 9/2 = -1/2$). Next, add $Z_{S,N} A_N \sum_{x,\mu} a_N^4(\nabla^c_\mu\alpha)^T(x) C\,\langle T^\mu_{\mathrm{phys},N}(x)\mathcal{O}_{\mathrm{comp}}(y)\rangle_N$ to both sides. By antiperiodic summation by parts over the full torus $\Lambda_N$,
$$
\sum_{x \in \Lambda_N}\sum_{\mu=0}^3 a_N^4\bigl(\nabla^c_\mu\alpha\bigr)^T(x) C\,T^\mu_{\mathrm{phys},N}(x) = -\sum_{x \in \Lambda_N}\sum_{\mu=0}^3 a_N^4 \alpha^T(x) C\,\bigl(\nabla^c_\mu T^\mu_{\mathrm{phys},N}\bigr)(x) \tag{13}
$$
holds identically with zero boundary term. Partitioning the right-hand sum of (13) into $x \in \mathcal{B}_{r_{\mathrm{col}}}(y)$ vs $x \notin \mathcal{B}_{r_{\mathrm{col}}}(y)$ via (10) gives $-Z_{S,N}\mathcal{C}^{\mathrm{contact}}_{\alpha,\mathrm{UV}} - Z_{S,N} A_N \sum_{x \notin \mathcal{B}} a_N^4 \alpha^T C (\nabla^c_\mu T^\mu_{\mathrm{phys},N})\mathcal{O}_{\mathrm{comp}} + Z_{S,N}\mathcal{C}^{\mathrm{sub}}_{\alpha,N} = +Z_{S,N} A_N \sum_{x \in \Lambda_N} a_N^4(\nabla^c_\mu\alpha)^T C T^\mu_{\mathrm{phys},N}\mathcal{O}_{\mathrm{comp}}$ identically. Finally, adding and subtracting $\frac{\hat{\mu}_{E,N}}{a_N}\chi^E_{\mathrm{phys},N} + \frac{\hat{\mu}_{B,N}}{a_N}\chi^B_{\mathrm{phys},N}$ inside $a_N^{-9/2} B_N = a_N^{-9/2} B_{0,N} + \frac{m_N}{a_N}(\chi^E_{\mathrm{phys},N} + \chi^B_{\mathrm{phys},N})$ and using the exact linear identity
$$
c_E \chi^E + c_B \chi^B = \frac{c_E + c_B}{2}(\chi^E + \chi^B) + \frac{c_E - c_B}{2}(\chi^E - \chi^B) = \frac{c_E + c_B}{2}\chi + (c_E - c_B)\chi^- \tag{14}
$$
yields (11)--(12). $\square$

### Corollary 1A.1 (Discrete Cube Surface-Flux Gauss Identity Separating Coincident Contacts from Bulk Defects)

Let $\Omega_r(x_0) := \{x \in \Lambda_N : |x - x_0|_\infty \le r\}$ ($1 \le r < N/2 - 2$) be a discrete hypercube around $x_0 \in \Lambda_N$. For any lattice vector/spinor-current $J^\mu(x)$ with backward lattice divergence $(\nabla^*_\mu J^\mu)(x) := a_N^{-1}\sum_{\mu=0}^3 [J^\mu(x) - J^\mu(x - \hat{\mu})]$ (and likewise for central divergence $\nabla^c_\mu J^\mu$ summed over the two-layer boundary shell), telescoping along each axis $\mu \in \{0,1,2,3\}$ yields the exact discrete Gauss surface-flux identity
$$
\sum_{x \in \Omega_r(x_0)} a_N^4\,\bigl(\nabla^*_\mu J^\mu\bigr)(x) = a_N^3 \sum_{\mu=0}^3 \sum_{\substack{x_\perp \in \Lambda_N^{(\perp\mu)} \\ |x_\perp - x_{0,\perp}|_\infty \le r}} \Bigl[J^\mu(x_\perp, x_{0,\mu} + r) - J^\mu(x_\perp, x_{0,\mu} - r - 1)\Bigr] =: \Phi^{\mathrm{surf}}_{\partial\Omega_r(x_0)}(J). \tag{14a}
$$
In particular, whenever a pointwise Ward divergence decomposes inside $\Omega_r(x_0)$ into a coincident contact insertion $\delta_{x, x_0}\,\mathcal{C}_{\mathrm{loc}}(x_0)$ at $x_0$ plus an interior Ward/mass defect $B_{\mathrm{int}}(x)$,
$$
\Phi^{\mathrm{surf}}_{\partial\Omega_r(x_0)}(S_{\mathrm{ren},N}) = a_N^4\,\mathcal{C}_{\mathrm{loc}}(x_0) + \sum_{x \in \Omega_r(x_0)} a_N^4\,B_{\mathrm{int}}(x), \tag{14b}
$$
so integrating the renormalized supercurrent flux over the small 3-cubical surface $\partial\Omega_r(x_0)$ ($a_N \ll a_N r \ll \ell$) isolates the non-perturbative coincident SUSY variation $\mathcal{C}_{\mathrm{loc}}(x_0)$ while keeping every current insertion strictly at positive distance $r a_N > 0$ from $x_0$.

---

### 2.2 Proposition 1B: Exact Analysis of `T1s` (`N|\hat{\mu}_E - \hat{\mu}_B| \to 0`) and Mesoscopic vs Zero-Temperature Regimes

In Theorem 1A Eq. (11), tuning a **single** real bare mass $m_N$ sets $\mathfrak{m}^{\mathrm{sym}}_N = 0$ ($m_N = -\frac{1}{2}(\hat{\mu}_{E,N} + \hat{\mu}_{B,N})$), leaving the electric-magnetic anisotropy defect $\frac{\Delta\hat{\mu}_{EB,N}}{a_N} = \frac{N}{\ell}(\hat{\mu}_{E,N} - \hat{\mu}_{B,N})$. Eliminating **both** $\chi^E_N$ and $\chi^B_N$ in physical units therefore requires `T1s`: $N|\hat{\mu}_{E,N} - \hat{\mu}_{B,N}| \to 0$ (`E07` Section 4).

### Proposition 1B (Exact $O(4, \mathbb{Z})$ Coset Cancellation and Conditional `T1s` Scaling Window)

Let $O(4, \mathbb{Z})$ be the $384$-element signed hypercubic coordinate group on $\mathbb{Z}^4$, containing the thermal group $G_{96}$ as an index-$4$ subgroup with coset representatives $\mathcal{R}_{\mathrm{coset}} = \{\mathrm{id},\, \sigma_{01},\, \sigma_{02},\, \sigma_{03}\}$ (where $\sigma_{0i}$ swaps axis $0$ with spatial axis $i$ using spinor lift $S_{0i}$ satisfying $S_{0i}^T C S_{0i} = C$ and $S_{0i}\gamma_\nu S_{0i}^{-1} = (\sigma_{0i})_\nu{}^\rho \gamma_\rho$).

1. **Exact Infinite-Volume / $O(4,\mathbb{Z})$-Symmetric Vanishing:** Under the 4-coset average $\Pi_{O(4)} := \frac{1}{4}\sum_{g \in \mathcal{R}_{\mathrm{coset}}} \mathcal{U}_g$, the total operator $\chi = \chi^E + \chi^B$ and the difference $\chi^- = \frac{1}{2}(\chi^E - \chi^B)$ satisfy the exact algebraic identities
   $$
   \Pi_{O(4)}(\chi) = \chi, \qquad \Pi_{O(4)}(\chi^E) = \frac{1}{2}\chi, \qquad \Pi_{O(4)}(\chi^B) = \frac{1}{2}\chi, \qquad \Pi_{O(4)}(\chi^-) = 0. \tag{15}
   $$
   Consequently, in any $O(4,\mathbb{Z})$-invariant state (in particular, the infinite-volume limit on $\mathbb{Z}^4$ where temporal and spatial boundary conditions become indistinguishable), the bulk short-distance coefficients satisfy $\hat{\mu}^{\infty}_{E,N} = \hat{\mu}^{\infty}_{B,N}$ identically.

2. **Conditional Two-Sided Error Bound on $N_s^3 \times N_t$ ($N_s = N$):** Suppose the `E07` Section 4 linear system at probe separation $1 \le t_N \le N_t/3$ has uniformly bounded inverse conditioning and satisfies:
   - **(UV subleading decay):** Higher-dimension ($d \ge 11/2$) operators contribute at most $C_{\mathrm{UV}} t_N^{-2}$ to $|\hat{\mu}_{E,N}(t_N) - \hat{\mu}_{B,N}(t_N)|$ (`B08` Section 2);
   - **(`H-OPE-T` thermal boundary anisotropy):** Conditional on `H-OPE-T`, dividing the $O(r_N^{-1}\beta_{\mathrm{th}}^{-4})$ slice-summed defect-probe thermal deviation (together with the $O(\beta_{\mathrm{th}}^{-4})$ probe-denominator shift) at physical distance $r_N = a_N t_N \ll \beta_{\mathrm{th}} = a_N N_t$ by the whole-space slice-summed probe denominator $G^\chi_{\mathrm{phys}}(r_N) \ge c_\chi r_N^{-4}$ bounds $|(\hat{\mu}_{E,N}(t_N) - \hat{\mu}_{B,N}(t_N))/a_N| \le C_{\mathrm{th}}(r_N^{-1}\beta_{\mathrm{th}}^{-4}) / r_N^{-4} = C_{\mathrm{th}} r_N^3 \beta_{\mathrm{th}}^{-4}$, shifting $\hat{\mu}_{E,N}(t_N) - \hat{\mu}_{B,N}(t_N)$ by at most $C_{\mathrm{th}} a_N r_N^3 \beta_{\mathrm{th}}^{-4} = C_{\mathrm{th}} t_N^3 N_t^{-4}$.

   Then:
   $$
   N\,\bigl|\hat{\mu}_{E,N}(t_N) - \hat{\mu}_{B,N}(t_N)\bigr| \le C_{\mathrm{UV}}\,\frac{N}{t_N^2} + C_{\mathrm{th}}\,\Bigl(\frac{N}{N_t}\Bigr)\Bigl(\frac{t_N}{N_t}\Bigr)^{\!3}. \tag{16}
   $$
   In particular:
   - **Mesoscopic window at fixed isotropic torus $N_t = N$ ($\beta_{\mathrm{th}} = \ell$):** Choosing $t_N = \lfloor N^\theta \rfloor$ with **$1/2 < \theta < 1$** (e.g. $\theta = 3/4$: $N/t_N^2 \asymp N^{-1/2} \to 0$ and $(t_N/N)^3 \asymp N^{-3/4} \to 0$) gives $N|\hat{\mu}_{E,N}(t_N) - \hat{\mu}_{B,N}(t_N)| \to 0$. By contrast, at macroscopic $t_N = N/3$ ($\theta = 1$), $(t_N/N)^3 = 1/27$ does **not** vanish because physical thermal anisotropy at temperature $1/\ell$ is $O(1/\ell)$.
   - **Zero-temperature limit $N_t / N \to \infty$ ($\beta_{\mathrm{th}}/\ell \to \infty$):** Even at $t_N = N/3$, $(N/N_t)(t_N/N_t)^3 = \frac{1}{27}(N/N_t)^4 \to 0$ and $N/t_N^2 = 9/N \to 0$, so `T1s` holds simultaneously at mesoscopic and macroscopic spatial-box scales.

**Proof.** Let $P_{\rho\sigma} := \sum_a \gamma_\rho\gamma_\sigma F^a_{\rho\sigma}\lambda^a$ for the $6$ unordered planes $\{\rho, \sigma\} \subset \{0,1,2,3\}$ ($\rho < \sigma$; note $\gamma_\sigma\gamma_\rho F^a_{\sigma\rho} = (-\gamma_\rho\gamma_\sigma)(-F^a_{\rho\sigma}) = +\gamma_\rho\gamma_\sigma F^a_{\rho\sigma}$, so $P_{\rho\sigma}$ depends **only** on the unordered pair $\{\rho, \sigma\}$!). Under conjugation by $\sigma_{0i}$, the unordered plane set $\{0,1,2,3\}^{(2)}$ is permuted by swapping $0 \leftrightarrow i$: specifically, for $\chi^E = P_{01} + P_{02} + P_{03}$,
$$
\begin{aligned}
\mathcal{U}_{\mathrm{id}}(\chi^E) &= P_{01} + P_{02} + P_{03}, \\
\mathcal{U}_{\sigma_{01}}(\chi^E) &= P_{01} + P_{12} + P_{13}, \\
\mathcal{U}_{\sigma_{02}}(\chi^E) &= P_{12} + P_{02} + P_{23}, \\
\mathcal{U}_{\sigma_{03}}(\chi^E) &= P_{13} + P_{23} + P_{03}.
\end{aligned}
$$
Each of the $6$ planes $\{01, 02, 03, 12, 13, 23\}$ appears **exactly twice** in the sum of these four lines! Dividing by $4$ gives $\Pi_{O(4)}(\chi^E) = \frac{2}{4}\sum_{\rho<\sigma} P_{\rho\sigma} = \frac{1}{2}\chi$, and since $\Pi_{O(4)}(\chi) = \chi$, $\Pi_{O(4)}(\chi^B) = \frac{1}{2}\chi$ and $\Pi_{O(4)}(\chi^-) = 0$, proving (15). Multiplying the two error contributions in part 2 by $N = \ell/a_N$ yields (16). $\square$

---

## 3. Theorem 2: Exact $Spin(4) \cong SU(2)_+ \times SU(2)_-$ Weyl-Majorana Algebra and Four-Supercharge Action on Chiral, Konishi, and Semi-Chiral Operators

### 3.1 Explicit Orthogonal Dictionary Between Pinned Transfer Basis and Chiral Weyl Basis

In the repository's pinned transfer basis (`all_slab_majorana_transfer.md` Section 2 Eq. (2); `SLD` lines 200--205; `w1_body_soul` Lemma R.0),
$$
\gamma_0 = \sigma_3 \otimes I_2, \qquad \gamma_i = -\sigma_2 \otimes \tau_i = \begin{pmatrix} 0 & i\tau_i \\ -i\tau_i & 0 \end{pmatrix} \quad (i = 1,2,3), \qquad \gamma_5 = \gamma_0\gamma_1\gamma_2\gamma_3 = -\sigma_1 \otimes I_2, \qquad C = \sigma_1 \otimes \varepsilon,
$$
where $\tau_1 = \begin{pmatrix}0&1\\1&0\end{pmatrix}$, $\tau_2 = \begin{pmatrix}0&-i\\i&0\end{pmatrix}$, $\tau_3 = \begin{pmatrix}1&0\\0&-1\end{pmatrix}$, and $\varepsilon := \begin{pmatrix}0 & 1 \\ -1 & 0\end{pmatrix}$ ($\varepsilon^2 = -I_2$).

Let $\sigma_\mu := (I_2, -i\tau_1, -i\tau_2, -i\tau_3)$ and $\bar{\sigma}_\mu := (I_2, +i\tau_1, +i\tau_2, +i\tau_3) = \sigma_\mu^\dagger$, and define the Euclidean Majorana-chiral Weyl basis
$$
\gamma^{\mathrm{ch}}_\mu := \begin{pmatrix} 0 & \sigma_\mu \\ \bar{\sigma}_\mu & 0 \end{pmatrix}, \qquad C^{\mathrm{ch}} := \begin{pmatrix} \varepsilon & 0 \\ 0 & -\varepsilon \end{pmatrix}, \qquad \Gamma_{\chi} := \begin{pmatrix} I_2 & 0 \\ 0 & -I_2 \end{pmatrix} = -\gamma^{\mathrm{ch}}_0\gamma^{\mathrm{ch}}_1\gamma^{\mathrm{ch}}_2\gamma^{\mathrm{ch}}_3. \tag{17}
$$
Define the real symmetric involutive orthogonal Hadamard block matrix
$$
O_{\mathrm{ch}} := \frac{1}{\sqrt{2}}\begin{pmatrix} I_2 & I_2 \\ I_2 & -I_2 \end{pmatrix} = \frac{1}{\sqrt{2}}(\sigma_3 + \sigma_1) \otimes I_2, \qquad O_{\mathrm{ch}}^T = O_{\mathrm{ch}} = O_{\mathrm{ch}}^{-1}, \quad \det O_{\mathrm{ch}} = +1. \tag{18}
$$
Direct block multiplication gives the simultaneous intertwiner identities
$$
O_{\mathrm{ch}}^T\,\gamma_\mu\,O_{\mathrm{ch}} = \gamma^{\mathrm{ch}}_\mu \quad (\mu = 0,1,2,3), \qquad O_{\mathrm{ch}}^T\,C\,O_{\mathrm{ch}} = C^{\mathrm{ch}}, \qquad O_{\mathrm{ch}}^T\,(-\gamma_5)\,O_{\mathrm{ch}} = \Gamma_{\chi},
$$
preserving real orthogonality, unit determinant ($\operatorname{Pf}(O_{\mathrm{ch}}^T C O_{\mathrm{ch}}) = \det(O_{\mathrm{ch}})\operatorname{Pf}(C) = \operatorname{Pf}(C^{\mathrm{ch}}) = -1$), and Majorana Berezin orientation without introducing any complex phase.

### 3.2 Self-Dual and Anti-Self-Dual Curvature Spinors $f_{\alpha\beta}$ and $\bar{f}_{\dot{\alpha}\dot{\beta}}$

In the chiral basis (17), decompose four-component spinors into $Spin(4) \cong SU(2)_+ \times SU(2)_-$ Weyl components ($\alpha \in \{+, -\}$, $\dot{\alpha} \in \{\dot{+}, \dot{-}\}$):
$$
\lambda = \begin{pmatrix} \lambda_+ \\ \lambda_- \\ \bar{\lambda}^{\dot{+}} \\ \bar{\lambda}^{\dot{-}} \end{pmatrix}, \qquad \xi = \begin{pmatrix} \xi_+ \\ \xi_- \\ \bar{\xi}^{\dot{+}} \\ \bar{\xi}^{\dot{-}} \end{pmatrix}. \tag{19}
$$
For $\mu \ne \nu$, $\gamma^{\mathrm{ch}}_\mu \gamma^{\mathrm{ch}}_\nu = \operatorname{diag}(\sigma^{\mu\nu},\, \bar{\sigma}^{\mu\nu})$ where $\sigma^{\mu\nu} := \frac{1}{2}(\sigma_\mu\bar{\sigma}_\nu - \sigma_\nu\bar{\sigma}_\mu)$ and $\bar{\sigma}^{\mu\nu} := \frac{1}{2}(\bar{\sigma}_\mu\sigma_\nu - \bar{\sigma}_\nu\sigma_\mu)$ satisfy exact Euclidean self-duality and anti-self-duality ($\epsilon_{0123} = +1$):
$$
\frac{1}{2}\sum_{\rho,\sigma=0}^3 \epsilon_{\mu\nu\rho\sigma}\sigma^{\rho\sigma} = +\sigma^{\mu\nu} \quad (\text{self-dual, }(\mathbf{3},\mathbf{1})), \qquad \frac{1}{2}\sum_{\rho,\sigma=0}^3 \epsilon_{\mu\nu\rho\sigma}\bar{\sigma}^{\rho\sigma} = -\bar{\sigma}^{\mu\nu} \quad (\text{anti-self-dual, }(\mathbf{1},\mathbf{3})). \tag{20}
$$
Define the symmetric $2\times 2$ spinor curvature tensors $S^{\mu\nu} := \varepsilon\sigma^{\mu\nu} = (S^{\mu\nu})^T$ and $\bar{S}^{\mu\nu} := \varepsilon\bar{\sigma}^{\mu\nu} = (\bar{S}^{\mu\nu})^T$, and set
$$
f_{\alpha\beta} := \sum_{0 \le \mu < \nu \le 3} S^{\mu\nu}_{\alpha\beta} F_{\mu\nu} = \begin{pmatrix} f_{++} & f_{+-} \\ f_{+-} & f_{--} \end{pmatrix}, \qquad \bar{f}_{\dot{\alpha}\dot{\beta}} := \sum_{0 \le \mu < \nu \le 3} \bar{S}^{\mu\nu}_{\dot{\alpha}\dot{\beta}} F_{\mu\nu}. \tag{21}
$$
Explicitly, in terms of $F^+_1 := F_{01} + F_{23}$, $F^+_2 := F_{02} - F_{13}$, $F^+_3 := F_{03} + F_{12}$:
$$
f_{++} = i F^+_1 - F^+_2, \qquad f_{--} = -i F^+_1 - F^+_2, \qquad f_{+-} = f_{-+} = -i F^+_3, \qquad f_{++}f_{--} - f_{+-}^2 = (F^+_1)^2 + (F^+_2)^2 + (F^+_3)^2, \tag{22}
$$
and since $\varepsilon^2 = -I_2$, the curvature Clifford matrix $\gamma^{\mathrm{ch}}(F) = \sum_{\mu<\nu}\gamma^{\mathrm{ch}}_\mu\gamma^{\mathrm{ch}}_\nu F_{\mu\nu}$ takes the block-diagonal form
$$
\gamma^{\mathrm{ch}}(F) = \begin{pmatrix} -\varepsilon\,f & 0 \\ 0 & -\varepsilon\,\bar{f} \end{pmatrix}. \tag{23}
$$
*(Sign check on $(23)$: $\bar{S}^{\mu\nu} = \varepsilon\bar{\sigma}^{\mu\nu} \implies -\varepsilon\bar{S}^{\mu\nu} = -\varepsilon^2\bar{\sigma}^{\mu\nu} = +\bar{\sigma}^{\mu\nu}$, so BOTH blocks have $-\varepsilon f$ and $-\varepsilon\bar{f}$!)*

---

### 3.3 Theorem 2 (Exact Four-Supercharge Variations of $f_{\alpha\beta}$, $\operatorname{Tr}(\lambda^\alpha\lambda_\alpha)$, and $\operatorname{Tr}(f_{++} f_{++})$)

Let $D_\mu := \partial_\mu + \operatorname{ad}(A_\mu)$ be the continuum covariant derivative for any smooth $SU(2)$ connection $A_\mu = A_\mu^a T_a$, with curvature $F_{\mu\nu} = \partial_\mu A_\nu - \partial_\nu A_\mu + [A_\mu, A_\nu]$ and massless Dirac operator
$$
\not\! D\lambda = \sum_{\mu=0}^3 \gamma^{\mathrm{ch}}_\mu D_\mu\lambda = \begin{pmatrix} (\not\! D\lambda)_+ \\ (\not\! D\lambda)_- \\ (\not\! D\lambda)_{\dot{+}} \\ (\not\! D\lambda)_{\dot{-}} \end{pmatrix} = \begin{pmatrix} (D_0 - i D_3)\bar{\lambda}^{\dot{+}} - (i D_1 + D_2)\bar{\lambda}^{\dot{-}} \\ -(i D_1 - D_2)\bar{\lambda}^{\dot{+}} + (D_0 + i D_3)\bar{\lambda}^{\dot{-}} \\ (D_0 + i D_3)\lambda_+ + (i D_1 + D_2)\lambda_- \\ (i D_1 - D_2)\lambda_+ + (D_0 - i D_3)\lambda_- \end{pmatrix}. \tag{24}
$$
Consider the continuum odd SUSY derivation of `CW` Section 5 (`Q_\xi A_\mu = +g\,\lambda^T C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_\mu\xi`, `Q_\xi\lambda = -g^{-1}\gamma^{\mathrm{ch}}(F)\xi`), denoting the four basis derivations for $\xi = e_+, e_-, \bar{e}^{\dot{+}}, \bar{e}^{\dot{-}}$ by $(Q_+, Q_-, \bar{Q}_{\dot{+}}, \bar{Q}_{\dot{-}})$.

> **Explicit Convention Reconciliation Box (`Lowered` $\xi_\alpha$ vs `Raised` $\epsilon^\alpha = \varepsilon^{\alpha\beta}\xi_\beta$):**
> Since $C^{\mathrm{ch}} = \operatorname{diag}(\varepsilon, -\varepsilon)$, raising indices with $\epsilon^\alpha := \varepsilon^{\alpha\beta}\xi_\beta$ gives $\epsilon^+ = +\xi_-$ and $\epsilon^- = -\xi_+$. Thus:
> - Lowered **$Q_+ := Q_{\xi = e_+}$** equals raised **$-Q^{(\epsilon^-)}$** (`\epsilon = (0, -1)`): it annihilates $f_{++}$ **identically off-shell** ($Q_+ f_{++} = 0$).
> - Lowered **$Q_- := Q_{\xi = e_-}$** equals raised **$+Q^{(\epsilon^+)}$** (`\epsilon = (+1, 0)`): it maps $f_{++}$ to **$-2g\,(\not\! D\lambda)_-$** (vanishing **on-shell** up to the $\bar{\lambda}$ Dirac equation of motion!).
> - Anti-chiral **$\bar{Q}_{\dot{\pm}} := Q_{\xi = \bar{e}^{\dot{\pm}}}$** annihilate $\lambda_\alpha$ identically off-shell ($\bar{Q}_{\dot{\pm}}\lambda_\alpha = 0$) and map $f_{++}$ to **non-EOM** covariant derivatives of $\lambda_-$.

**Theorem 2 (Exact Classical vs On-Shell Supercharge Action on Chiral and Semi-Chiral Composites).**
For every smooth $SU(2)$ gauge-gluino field $(A_\mu, \lambda)$:

1. **Non-Abelian Covariant Variation of $F_{\mu\nu}$ and Gluino Transformation:**
   $$
   Q_\xi F_{\mu\nu} = D_\mu(Q_\xi A_\nu) - D_\nu(Q_\xi A_\mu), \qquad Q_\xi\begin{pmatrix}\lambda_+ \\ \lambda_-\end{pmatrix} = \frac{1}{g}\begin{pmatrix} f_{+-}\xi_+ + f_{--}\xi_- \\ -f_{++}\xi_+ - f_{+-}\xi_- \end{pmatrix}, \qquad Q_\xi\begin{pmatrix}\bar{\lambda}^{\dot{+}} \\ \bar{\lambda}^{\dot{-}}\end{pmatrix} = \frac{1}{g}\,\varepsilon\,\bar{f}\begin{pmatrix}\bar{\xi}^{\dot{+}} \\ \bar{\xi}^{\dot{-}}\end{pmatrix}. \tag{25}
   $$
2. **Master Chiral Variation Identity on $f_{\alpha\beta}$ ($Q_+$ and $Q_-$):** For every $\delta, \alpha, \beta \in \{+, -\}$:
   $$
   Q_\delta f_{\alpha\beta} = g\sum_{\gamma \in \{+,-\}}\Bigl(\varepsilon_{\delta\alpha}\varepsilon_{\beta\gamma} + \varepsilon_{\delta\beta}\varepsilon_{\alpha\gamma}\Bigr)\bigl(\not\! D\lambda\bigr)_\gamma. \tag{26}
   $$
   Explicitly:
   $$
   \begin{aligned}
   Q_+ f_{++} &= 0, & Q_+ f_{+-} &= +g\,(\not\! D\lambda)_-, & Q_+ f_{--} &= -2g\,(\not\! D\lambda)_+, \\
   Q_- f_{++} &= -2g\,(\not\! D\lambda)_-, & Q_- f_{+-} &= +g\,(\not\! D\lambda)_+, & Q_- f_{--} &= 0.
   \end{aligned} \tag{27}
   $$
   Consequently, on the self-dual scalar bilinear $\mathcal{O}_{++++} := \operatorname{Tr}_{\mathbf{2}}(f_{++} f_{++})$:
   - **Holomorphic / Semi-Chiral Closure ($Q_+^2 = 0$):** $Q_+ \mathcal{O}_{++++} = 0$ **identically off-shell**, and $Q_+^2 = 0$ identically off-shell on the semi-chiral subcomplex generated by $(A_\mu, \bar{\lambda}^{\dot{\alpha}}, \lambda_-, f_{++})$ (with $Q_+\lambda_- = -\frac{1}{g}f_{++}$ and $Q_+\operatorname{Tr}_{\mathbf{2}}(\lambda_- f_{++}) = -\frac{1}{g}\mathcal{O}_{++++}$), whereas on the remaining Wess-Zumino components $(\lambda_+, f_{+-}, f_{--})$ without an auxiliary $D^a$-field, $\{Q_\alpha, Q_\beta\}$ vanishes **on-shell modulo $\not\! D\lambda$** (in particular $Q_+^2\lambda_+ = (\not\! D\lambda)_-$);
   - **Second Chiral Partner ($Q_-$) On-Shell Vanishing vs EOM Operator:**
     $$
     Q_-\bigl(\operatorname{Tr}_{\mathbf{2}}(f_{++} f_{++})\bigr) = -4g\,\operatorname{Tr}_{\mathbf{2}}\!\Bigl(f_{++}\,\bigl(\not\! D\lambda\bigr)_-\Bigr), \tag{28}
     $$
     which vanishes **classically on-shell** ($\not\! D\lambda = 0$), so classically $\mathcal{O}_{++++}$ is killed by both $Q_+$ and $Q_-$, whereas off-shell (and inside quantum/lattice correlation functions) (28) is an explicit composite equation-of-motion operator!
3. **Anti-Chiral Action ($\bar{Q}_{\dot{+}}, \bar{Q}_{\dot{-}}$) and Contrast with Chiral Gluino-Ball $S_{\mathrm{ch}}$:**
   - For the chiral gluino-ball $S_{\mathrm{ch}} := \frac{1}{2}\lambda^T C^{\mathrm{ch}} P_+\lambda = -\operatorname{tr}_{\mathbf{2}}(\lambda^T C^{\mathrm{ch}} P_+\lambda) = -2\operatorname{Tr}_{\mathbf{2}}(\lambda_+\lambda_-)$, Eq. (25) gives
     $$
     \bar{Q}_{\dot{+}} S_{\mathrm{ch}} = 0, \qquad \bar{Q}_{\dot{-}} S_{\mathrm{ch}} = 0 \qquad (\text{identically off-shell}), \tag{29}
     $$
     whereas $Q_+ S_{\mathrm{ch}} = -\frac{2}{g}\operatorname{Tr}_{\mathbf{2}}(f_{+-}\lambda_- + f_{++}\lambda_+)$ and $Q_- S_{\mathrm{ch}} = -\frac{2}{g}\operatorname{Tr}_{\mathbf{2}}(f_{--}\lambda_- + f_{+-}\lambda_+)$.
   - By contrast, on $f_{++}$,
     $$
     \bar{Q}_{\dot{+}} f_{++} = 2g\,(i D_1 - D_2)\lambda_-, \qquad \bar{Q}_{\dot{-}} f_{++} = -2g\,(D_0 + i D_3)\lambda_-, \tag{30}
     $$
     neither of which lies in the span of $(\not\! D\lambda)_{\dot{+}}$ and $(\not\! D\lambda)_{\dot{-}}$ (since $(\not\! D\lambda)_{\dot{\alpha}}$ couples both $\lambda_+$ and $\lambda_-$ across all four directions $D_0, D_1, D_2, D_3$, whereas $\bar{Q}_{\dot{\pm}} f_{++}$ depends solely on $\lambda_-$ along two complex-conjugate planes!). Thus $\bar{Q}_{\dot{\pm}}\operatorname{Tr}_{\mathbf{2}}(f_{++}f_{++}) \ne 0$ even classically on-shell.
4. **Full Four-Supercharge Anticommutator Closure ($\{Q_I, Q_J\}$ Modulo Gauge & Dirac EOM):** For all $I, J \in \{+, -, \dot{+}, \dot{-}\}$ and $\mu \in \{0,1,2,3\}$,
   $$
   \{Q_I, Q_J\} A_\mu = 2\sum_{\nu=0}^3 \bigl(C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_\nu\bigr)_{IJ}\,F_{\nu\mu} = 2\sum_{\nu=0}^3 \bigl(C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_\nu\bigr)_{IJ}\,\partial_\nu A_\mu - D_\mu\Lambda_{IJ}, \tag{30a}
   $$
   with field-dependent gauge parameter $\Lambda_{IJ} := 2\sum_{\nu=0}^3(C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_\nu)_{IJ} A_\nu$. Consequently, on every gauge-covariant local tensor (using the Bianchi identity $D_{[\lambda}F_{\rho\sigma]} = 0$), $\{Q_\alpha, \bar{Q}_{\dot{\alpha}}\} = 2(\varepsilon\sigma^\nu)_{\alpha\dot{\alpha}} D_\nu$ up to $\not\! D\lambda$ equation-of-motion terms -- explicitly $\{Q_+, \bar{Q}_{\dot{+}}\} \simeq 2(-i D_1 + D_2)$, $\{Q_+, \bar{Q}_{\dot{-}}\} \simeq 2(D_0 + i D_3)$, $\{Q_-, \bar{Q}_{\dot{+}}\} \simeq 2(-D_0 + i D_3)$, and $\{Q_-, \bar{Q}_{\dot{-}}\} \simeq 2(i D_1 + D_2)$.

**Proof.** For $F_{\mu\nu} = \partial_\mu A_\nu - \partial_\nu A_\mu + [A_\mu, A_\nu]$, applying the odd derivation $Q_\xi$ (acting on commuting $A_\mu$) gives $\partial_\mu(Q_\xi A_\nu) - \partial_\nu(Q_\xi A_\mu) + [Q_\xi A_\mu, A_\nu] + [A_\mu, Q_\xi A_\nu] = D_\mu(Q_\xi A_\nu) - D_\nu(Q_\xi A_\mu)$, and inserting (23) into $-g^{-1}\gamma^{\mathrm{ch}}(F)\xi$ gives (25). Next, compute $C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_\nu = \begin{pmatrix} 0 & \varepsilon\sigma_\nu \\ -\varepsilon\bar{\sigma}_\nu & 0 \end{pmatrix}$. For $\xi = e_\delta$ ($\delta \in \{+,-\}$), only the lower-left block $-\varepsilon\bar{\sigma}_\nu$ acts on $\bar{\lambda}^{\dot{\alpha}}$, giving $Q_\delta A_\nu = -g\,\bar{\lambda}^T (\varepsilon\bar{\sigma}_\nu) e_\delta$. Contracting $D_\mu(Q_\delta A_\nu) - D_\nu(Q_\delta A_\mu)$ with $S^{\mu\nu}_{\alpha\beta} = (\varepsilon\sigma^{\mu\nu})_{\alpha\beta}$ over $0 \le \mu < \nu \le 3$ uses the exact $2\times 2$ quaternion completeness identity
$$
\sum_{0 \le \mu < \nu \le 3} S^{\mu\nu}_{\alpha\beta}\Bigl[D_\mu\bigl(-(\varepsilon\bar{\sigma}_\nu)_{\dot{\gamma}\delta}\bigr) - D_\nu\bigl(-(\varepsilon\bar{\sigma}_\mu)_{\dot{\gamma}\delta}\bigr)\Bigr]\bar{\lambda}^{\dot{\gamma}} = \sum_{\gamma \in \{+,-\}}\bigl(\varepsilon_{\delta\alpha}\varepsilon_{\beta\gamma} + \varepsilon_{\delta\beta}\varepsilon_{\alpha\gamma}\bigr)\sum_{\mu=0}^3 (\sigma_\mu)_{\gamma\dot{\gamma}} D_\mu\bar{\lambda}^{\dot{\gamma}},
$$
which holds entry-by-entry across all $2\times 3 \times 4 \times 2 = 48$ basis coefficients (machine-checked in both `SupercurrentSemiChiralContacts.lean` and `verify_supercurrent_semichiral_contacts.py`), proving (26)--(28). For $\xi = \bar{e}^{\dot{+}}$, column $2$ of $C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_\nu$ acts on $\lambda_\alpha$ via $(\varepsilon\sigma_0)_{1,0} = -1$, $(\varepsilon\sigma_1)_{0,0} = -i$, $(\varepsilon\sigma_2)_{0,0} = +1$, and $(\varepsilon\sigma_3)_{1,0} = +i$, giving $(\bar{Q}_{\dot{+}} A_0, \bar{Q}_{\dot{+}} A_1, \bar{Q}_{\dot{+}} A_2, \bar{Q}_{\dot{+}} A_3) = g(-\lambda_-,\, -i\lambda_+,\, +\lambda_+,\, +i\lambda_-)$. Contracting $D_\mu(\bar{Q}_{\dot{+}} A_\nu) - D_\nu(\bar{Q}_{\dot{+}} A_\mu)$ with $(S^{01}_{++}, S^{02}_{++}, S^{03}_{++}, S^{12}_{++}, S^{13}_{++}, S^{23}_{++}) = (i, -1, 0, 0, 1, i)$ cancels all $\lambda_+$ terms ($i D_0(-i\lambda_+) - D_0(\lambda_+) = 0$ and $-D_3(-i\lambda_+) - i D_3(\lambda_+) = 0$) and leaves $2g(i D_1 - D_2)\lambda_-$, while column $3$ ($\xi = \bar{e}^{\dot{-}}$) analogously yields $-2g(D_0 + i D_3)\lambda_-$, proving (30). Next, $\bar{Q}_{\dot{\pm}}\lambda_\alpha = 0$ gives (29), and for $Q_+ S_{\mathrm{ch}}$ with odd $\lambda_\pm$ ($\operatorname{Tr}_{\mathbf{2}}(\lambda_+\lambda_-) = -\frac{1}{2}\sum_a \lambda_+^a \lambda_-^a$), $Q_+(-2\operatorname{Tr}_{\mathbf{2}}(\lambda_+\lambda_-)) = -2\operatorname{Tr}_{\mathbf{2}}((Q_+\lambda_+)\lambda_- - \lambda_+(Q_+\lambda_-)) = -\frac{2}{g}\operatorname{Tr}_{\mathbf{2}}(f_{+-}\lambda_- + f_{++}\lambda_+)$. Finally, $Q_I(Q_J A_\mu) = g\sum_C (Q_I\lambda_C)(C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_\mu)_{CJ} = -(\gamma^{\mathrm{ch}}(F)^T C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_\mu)_{IJ}$, and symmetrizing in $(I, J)$ via $\gamma^{\mathrm{ch}}(F)^T C^{\mathrm{ch}} = -C^{\mathrm{ch}}\gamma^{\mathrm{ch}}(F)$ gives $-\bigl(C^{\mathrm{ch}}[\gamma^{\mathrm{ch}}(F), \gamma^{\mathrm{ch}}_\mu]\bigr)_{IJ} = 2\sum_\nu (C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_\nu)_{IJ} F_{\nu\mu}$, proving (30a). $\square$

---

## 4. Theorem 3: Lattice Collar-Subtracted Semi-Chiral Ward Identity, Exact Berezin EOM Separation, and Cohomological Anomaly Invariance

We now lift $\mathcal{O}_{++++} = \operatorname{Tr}_{\mathbf{2}}(f_{++}f_{++})$ and the chiral gluino-ball $S_{\mathrm{ch}}$ to the finite 4D $SU(2)$ Wilson-Majorana lattice $\Lambda_N$ and prove how hypercubic representation branching and collared supercurrent Ward identities cleanly separate **removable Wilson UV mixing counterterms** from **universal EOM / cohomological quantum anomalies**.

### 4.1 Lattice Semi-Chiral Composite Operator, Hypercubic $H_4^+$ Branching, and Allowed Local Mixing Basis

Using the exact real orthogonal basis change $O_{\mathrm{ch}}$ of (18), define the lattice self-dual clover curvature and raw semi-chiral composite at $y \in \Lambda_N$:
$$
f^{\mathrm{lat}}_{++}(y) := a_N^{-2}\sum_{0 \le \mu < \nu \le 3} S^{\mu\nu}_{++}\,F^{(N)}_{\mu\nu}(y), \qquad \mathcal{O}^{\mathrm{raw}}_{++++,N}(y) := \operatorname{Tr}_{\mathbf{2}}\!\Bigl(f^{\mathrm{lat}}_{++}(y)\,f^{\mathrm{lat}}_{++}(y)\Bigr), \tag{31}
$$
together with the finite-dimensional space $\mathcal{V}^{\mathrm{mix}}_{\le 4}$ of local gauge-invariant operators of engineering dimension $\le 4$ sharing its bosonic parity:
$$
\mathcal{O}^{\mathrm{ren}}_{++++,N}(y) := Z_{ff,N}\!\left(\mathcal{O}^{\mathrm{raw}}_{++++,N}(y) - \sum_{I \in \mathcal{I}_{\mathrm{mix}}} c_{I,N}\,\mathcal{O}^{\mathrm{mix}}_{I,N}(y)\right), \tag{32}
$$
where $\mathcal{O}^{\mathrm{mix}}_{I,N}(y)$ a priori spans $\{\mathbf{1},\, a_N^{-1}\mathcal{M}_{\mathrm{phys},N}(y),\, a_N^{-1}\mathcal{P}_{\mathrm{phys},N}(y),\, \operatorname{Tr}(F^{\mathrm{phys}}_{0i}{}^2),\, \operatorname{Tr}(F^{\mathrm{phys}}_{ij}{}^2),\, \epsilon^{\mu\nu\rho\sigma}\operatorname{Tr}(F^{\mathrm{phys}}_{\mu\nu}F^{\mathrm{phys}}_{\rho\sigma}),\, \operatorname{Tr}(f^{\mathrm{lat}}_{++} f^{\mathrm{lat}}_{--})\}$ plus dimension-$4$ non-singlet hypercubic curvature partners when $E^+$ and $T_2^+$ renormalize with distinct Z-factors.

### Proposition 4.1A (Hypercubic Branching $(2,0)|_{H_4^+} \cong \mathbf{2}_{E^+} \oplus \mathbf{3}_{T_2^+}$, Exclusion of $d < 4$ Counterterms, and Block-Diagonal Mixing)

Let $W(B_4) = O(4, \mathbb{Z})$ be the $384$-element hypercubic group, $H_4^+ := SO(4) \cap W(B_4)$ its $192$-element proper rotation subgroup, and $G_{48}^+ := G_{96} \cap SO(4)$ the $48$-element proper thermal rotation subgroup on $\Lambda_N$. Write $F^\pm_1 := F_{01} \pm F_{23}$, $F^\pm_2 := F_{02} \mp F_{13}$, $F^\pm_3 := F_{03} \pm F_{12}$.

1. **Exact Branching and Zero Singlet Leak:** On the $6$-dimensional self-dual quadratic curvature space $\mathrm{Sym}^2(\mathbf{3}_+) = \operatorname{span}\{\operatorname{Tr}_{\mathbf{2}}(F^+_i F^+_j)\}_{1 \le i \le j \le 3}$, both $H_4^+$ and $G_{48}^+$ decompose $\mathrm{Sym}^2(\mathbf{3}_+)$ into pairwise orthogonal irreducible representations
   $$
   \mathrm{Sym}^2(\mathbf{3}_+) = \mathbf{1}_{A_1^+} \oplus \mathbf{2}_{E^+} \oplus \mathbf{3}_{T_2^+}, \qquad \mathrm{Sym}^2_0(\mathbf{3}_+)\big|_{H_4^+} = \mathbf{5}_{(2,0)}\big|_{H_4^+} = \mathbf{2}_{E^+} \oplus \mathbf{3}_{T_2^+}, \tag{32a}
   $$
   with $\langle\chi_{E^+}, \chi_{E^+}\rangle_{H_4^+} = \langle\chi_{T_2^+}, \chi_{T_2^+}\rangle_{H_4^+} = 1$ and $\langle\chi_{E^+}, \chi_{T_2^+}\rangle_{H_4^+} = \langle\chi_{\mathbf{5}}, \mathbf{1}_{A_1^+}\rangle_{H_4^+} = 0$ (already irreducible on $G_{48}^+$!). Explicitly, $\mathcal{O}_{++++} = \operatorname{Tr}_{\mathbf{2}}((i F^+_1 - F^+_2)^2)$ splits strictly across $E^+ \oplus T_2^+$ with **zero singlet ($A_1^\pm$) projection**:
   $$
   \mathcal{O}_{++++} = -\mathcal{E}_1^+ - 2i\,\mathcal{T}_{12}^+, \qquad \mathcal{E}_1^+ := \operatorname{Tr}_{\mathbf{2}}\bigl((F^+_1)^2 - (F^+_2)^2\bigr) \in \mathbf{2}_{E^+}, \quad \mathcal{T}_{12}^+ := \operatorname{Tr}_{\mathbf{2}}\bigl(F^+_1 F^+_2\bigr) \in \mathbf{3}_{T_2^+}. \tag{32b}
   $$
2. **Exact Absence of Lower-Dimension ($d < 4$) Power-Divergent Counterterms on $E^+ \oplus T_2^+$:** Because $\mathfrak{su}(2)$ is traceless ($\operatorname{tr}_{\mathbf{2}} F_{\mu\nu} = 0$) and the $16$ spinor bilinears $\sum_{a=1}^3 \lambda^{a T} M \lambda^a$ vanish identically on all $10$ symmetric matrices $C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_\mu$ ($4$) and $C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_{\mu\nu}$ ($6$), the complete set of local gauge-invariant operators of dimension $d < 4$ consists of $\mathbf{1}$ ($d=0$, $A_1^+$), $\mathcal{M}_N, \mathcal{P}_N$ ($d=3$, $A_1^+ \oplus A_1^-$), and the axial vector $J^5_{\mu,N} = \frac{1}{2}\sum_a \lambda^{a T} C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_\mu\Gamma_\chi\lambda^a$ ($d=3$, odd under $-I_4 \in G_{48}^+$). None transforms in $E^+$ or $T_2^+$; hence projecting onto $E^+ \oplus T_2^+$ forces $c_{\mathbf{1},N} = c_{\mathcal{M},N} = c_{\mathcal{P},N} = 0$ identically on $\Lambda_N$.
3. **Short-Distance $H_4^+ / W(B_4)$ UV Counterterm Renormalization vs Finite-Temperature $G_{96} / G_{48}^+$ Thermal Mixing:**
   - **Short-distance / whole-space $\mathbb{Z}^4$ ($T \to \infty$ or $O(4,\mathbb{Z})/G_{96}$ 4-coset-averaged) UV counterterm scheme ($W(B_4)$ / $H_4^+$):** Because the local Wilson-Majorana action density preserves all $384$ elements of $W(B_4)$ (including single-axis reflections with spinor lift $S_\mu = i\gamma_5\gamma_\mu$ satisfying $S_\mu^T C S_\mu = +C$), short-distance UV renormalization constants $(Z_{E,N}, Z_{T_2^+,N})$ calibrated in a state-independent whole-space $\mathbb{Z}^4$ ($T \to \infty$) or $O(4,\mathbb{Z})/G_{96}$ 4-coset-averaged short-distance scheme (mirroring `Calibration.Mixing.pin` in `U01`) obey the full $H_4^+ / W(B_4)$ selection rules $\langle\chi_{(2,0)}, \chi_{(1,1)}\rangle_{H_4^+} = 0$, $\langle\chi_{T_2^+}, \chi_{(0,2)}\rangle_{H_4^+} = 0$, and $\langle\chi_{(2,0)}, \chi_{(1,0)\oplus(0,1)}\rangle_{H_4^+} = 0$. This excludes all dimension-$4$ symmetric traceless stress-tensor ($T_{\mu\nu}$), $(0,2)$ ($T_2^-$), and gluino-derivative bilinears from UV counterterm mixing: $\mathcal{T}_{12}^+$ renormalizes multiplicatively by a scalar $Z_{T_2^+,N}$, while $\mathcal{E}_1^+$ mixes at most via an invertible $2\times 2$ block $Z_{E,N}$ with its anti-self-dual partner $\mathcal{E}_1^- := \operatorname{Tr}_{\mathbf{2}}((F^-_1)^2 - (F^-_2)^2)$ (diagonalized into parity eigenstates $\mathcal{E}_1^+ \pm \mathcal{E}_1^-$ under $W(B_4)$). Recombining $\mathcal{O}^{\mathrm{ren}}_{++++,N} := -\mathcal{E}^+_{1,\mathrm{ren},N} - 2i\,\mathcal{T}^+_{12,\mathrm{ren},N}$ restores spin-$(2,0)$ covariance whenever $\det Z_{E,N} \ne 0$ and $Z_{T_2^+,N} \ne 0$ (whereas forcing a single unsplit scalar $Z_{\mathrm{naive}}$ when $Z_{E^+} \ne Z_{T_2^+}$ leaves a spurious $\mathcal{O}_{----} = \operatorname{Tr}_{\mathbf{2}}(f_{--}^2)$ contaminant).
   - **Finite-temperature torus $\Lambda_N$ ($G_{96} = O_h \times \mathbb{Z}_2^{\mathrm{time}}$ / $G_{48}^+$):** On $G_{48}^+$ (order $48$) and $G_{96}$ (order $96$), $\mathbf{2}_{E^+}$ and $\mathbf{3}_{T_2^+}$ remain strictly orthogonal to $\mathbf{1}_{A_1^\pm}$ ($\langle\chi_{\mathbf{5}}, \chi_{A_1^\pm}\rangle_{G_{48}^+} = 0$), so all $d < 4$ counterterms ($\mathbf{1}, \mathcal{M}_N, \mathcal{P}_N, J^5_\mu$) and all $O_h$-singlet dimension-$4$ operators ($\operatorname{Tr}(F_{0i}^2), \operatorname{Tr}(F_{ij}^2), \operatorname{Tr}(F\tilde{F})$) still vanish identically. Under thermal $x_0 \ne x_i$ boundary anisotropy, however, $\langle\chi_{E^+}, \chi_{(1,1)}\rangle_{G_{48}^+} = 1$, $\langle\chi_{T_2^+}, \chi_{(1,1)}\rangle_{G_{48}^+} = 1$ ($\langle\chi_{(2,0)}, \chi_{(1,1)}\rangle_{G_{48}^+} = 2 \ne 0$), and $\langle\chi_{T_2^+}, \chi_{(0,2)}\rangle_{G_{48}^+} = 1 \ne 0$, opening spatial stress quadrupoles $(E_g, T_0 = +1)$, $(T_{2g}, T_0 = +1)$ and $T_2^-$. Calibrating $(Z_{E,N}, Z_{T_2^+,N})$ in the $H_4^+ / W(B_4)$-covariant short-distance scheme ensures that any $G_{96}$ quadrupole overlap on $\Lambda_N$ enters solely as a **UV-finite $O((a_N/\beta_{\mathrm{th}})^4)$ thermal state effect** rather than UV counterterm mixing.

**Proof.** Every $g \in H_4^+$ acts on $\mathbf{3}_+ = \operatorname{span}(F^+_1, F^+_2, F^+_3)$ by a signed $3\times 3$ permutation matrix $R_+(g) \in O(3,\mathbb{Z}) \cap SO(3) \cong S_4$, under which diagonal traceless forms $\mathbf{2}_{E^+} = \operatorname{span}\{Q_{11}-Q_{22},\, 2Q_{33}-Q_{11}-Q_{22}\}$ ($Q_{ij} := \operatorname{Tr}_{\mathbf{2}}(F^+_i F^+_j)$), off-diagonal forms $\mathbf{3}_{T_2^+} = \operatorname{span}\{Q_{12}, Q_{13}, Q_{23}\}$, and the trace $\mathbf{1}_{A_1^+} = \operatorname{span}\{Q_{11}+Q_{22}+Q_{33}\}$ are invariant and irreducible (verified by exact rational character summation over all $192$ elements of $H_4^+$ and $48$ elements of $G_{48}^+$ in `verify_supercurrent_semichiral_contacts.py`). Expanding $(i F^+_1 - F^+_2)^2 = -(F^+_1)^2 + (F^+_2)^2 - i(F^+_1 F^+_2 + F^+_2 F^+_1)$ and taking $\operatorname{Tr}_{\mathbf{2}}$ gives (32b). Part 2 follows from $(C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_\mu)^T = +C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_\mu$, $(C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_{\mu\nu})^T = +C^{\mathrm{ch}}\gamma^{\mathrm{ch}}_{\mu\nu}$, and $(-I_4)\cdot \mathcal{O}_{++++} = +\mathcal{O}_{++++}$ vs $(-I_4)\cdot J^5_\mu = -J^5_\mu$. Part 3 follows from Schur's lemma on $H_4^+$ ($\langle\chi_{(2,0)}, \chi_{(1,1)}\rangle_{H_4^+} = 0$, $\langle\chi_{T_2^+}, \chi_{(0,2)}\rangle_{H_4^+} = 0$, and $\det(Z_E \oplus Z_{T_2^+}) = (\det Z_E)\,Z_{T_2^+}$) contrasted with the exact $G_{48}^+$ character inner products $\langle\chi_{(2,0)}, \chi_{(1,1)}\rangle_{G_{48}^+} = 2$ and $\langle\chi_{T_2^+}, \chi_{(0,2)}\rangle_{G_{48}^+} = 1$, together with local $W(B_4)$ invariance of the short-distance Wilson-Majorana action density. $\square$

### Lemma 4.1 (Exact Lattice Decomposition of $\delta^{\mathrm{lat}}_{Q_\pm}\mathcal{O}^{\mathrm{raw}}_{++++,N}(y)$ and Vanishing Separated Berezin EOM)

Let $\alpha(x)$ be a smooth antiperiodic spinor profile that equals a constant chiral spinor $\alpha_0 = (\alpha_{0,+}, \alpha_{0,-}, 0, 0)^T$ on the $3$-cell stencil of $\mathcal{O}^{\mathrm{raw}}_{++++,N}(y)$.

1. **Exact Lattice $Q_\pm$ Decomposition:** Applying $\delta^{\mathrm{lat}}_\alpha = g_N Q_{a_N^{-1/2}\alpha}$ of (9) to $\mathcal{O}^{\mathrm{raw}}_{++++,N}(y)$ and substituting $K\lambda_{\mathrm{phys}} = a_N^{-1} D_W(m_N)\lambda_{\mathrm{phys}} - a_N^{-1} W\lambda_{\mathrm{phys}} - (m_N/a_N)\lambda_{\mathrm{phys}}$ (`CW` Eq. (9)) yields the exact pointwise lattice identity
   $$
   \begin{aligned}
   \bigl(\delta^{\mathrm{lat}}_\alpha \mathcal{O}^{\mathrm{raw}}_{++++,N}\bigr)(y)
   &= -4 g_N \alpha_{0,-}\,\operatorname{Tr}_{\mathbf{2}}\!\Bigl(f^{\mathrm{lat}}_{++}(y)\,\bigl(a_N^{-1} D_W(m_N;U)\lambda_{\mathrm{phys}}\bigr)_-(y)\Bigr) \\
   &\quad + 4 g_N \alpha_{0,-}\,\operatorname{Tr}_{\mathbf{2}}\!\Bigl(f^{\mathrm{lat}}_{++}(y)\,\Bigl[a_N^{-1}(W\lambda_{\mathrm{phys}})_-(y) + \frac{m_N}{a_N}\lambda_{\mathrm{phys},-}(y)\Bigr]\Bigr) \\
   &\quad + \Delta^{\mathrm{clov}}_{\alpha_0, N}(y),
   \end{aligned} \tag{33}
   $$
   where:
   - At pure $Q_+$ ($\alpha_{0,-} = 0$), **both** the $(D_W\lambda)_-$ term and the Wilson+mass $(W\lambda + m_N\lambda)_-$ term vanish identically, leaving only the higher-order clover point-splitting discrepancy $\Delta^{\mathrm{clov}}_{\alpha_{0,+},N}(y)$ ($O(a_N)$ on smooth fields);
   - At $Q_-$ ($\alpha_{0,+} = 0, \alpha_{0,-} = 1$), $\delta^{\mathrm{lat}}_{Q_-}\mathcal{O}^{\mathrm{raw}}_{++++,N}(y)$ splits into the **exact lattice Dirac EOM insertion** $-4g_N\operatorname{Tr}(f^{\mathrm{lat}}_{++}(a_N^{-1} D_W\lambda_{\mathrm{phys}})_-)$ plus the **explicit Wilson-mass chiral defect** $+4g_N\operatorname{Tr}(f^{\mathrm{lat}}_{++}[a_N^{-1}W\lambda_{\mathrm{phys}} + (m_N/a_N)\lambda_{\mathrm{phys}}]_-)$ plus $\Delta^{\mathrm{clov}}_{\alpha_{0,-},N}(y)$.

2. **Exact Undivided Berezin EOM Evaluation (Zero Internal Self-Contraction of $f^{\mathrm{lat}}_{++}(D_W\lambda)_-$):** For **every** gauge-gluino observable $\mathcal{O}_{\mathrm{spec}}$ (even or odd) and **every** real $m_N \in \mathbb{R}$ (including singular Dirac strata $\det D_W(m_N; U) = 0$), the unnormalized Berezin integral satisfies
   $$
   \widehat{\Bigl\langle \operatorname{Tr}_{\mathbf{2}}\!\Bigl(f^{\mathrm{lat}}_{++}(y)\,\bigl(D_W(m_N;U)\lambda\bigr)_-(y)\Bigr)\,\mathcal{O}_{\mathrm{spec}}\Bigr\rangle}_N = -\frac{1}{2}\sum_{a=1}^3\sum_{B=1}^4 (C^{\mathrm{ch}\,-1})_{-, B}\,\widehat{\Bigl\langle f^{\mathrm{lat},a}_{++}(y)\,\frac{\overrightarrow{\partial}\mathcal{O}_{\mathrm{spec}}}{\partial\lambda^a_B(y)}\Bigr\rangle}_N. \tag{34}
   $$
   In particular, **whenever $y \notin \operatorname{supp}_\lambda(\mathcal{O}_{\mathrm{spec}})$ (for every separated spectator!), the right-hand side of (34) is IDENTICALLY ZERO on the finite lattice**, because $f^{\mathrm{lat}}_{++}(y)$ is purely bosonic ($\partial_{\lambda(y)} f^{\mathrm{lat}}_{++}(y) \equiv 0$)! Thus **100% of any non-vanishing separated quantum anomaly in $Q_-\mathcal{O}^{\mathrm{ren}}_{++++}$ originates from the short-distance Wilson-clover defect $+4g_N\operatorname{Tr}(f^{\mathrm{lat}}_{++}[a_N^{-1} W\lambda_{\mathrm{phys}} + (m_N/a_N)\lambda_{\mathrm{phys}}]_-)$ and collared supercurrent collisions**, mirroring the Karsten-Smit / Fujikawa mechanism for the lattice Konishi anomaly!

**Proof.** On the 4-plaquette clover loops of $F^{(N)}_{\mu\nu}(y)$, Taylor-expanding the endpoint link variation `CW` Eq. (15) around the central covariant difference $K\lambda$ separates the continuum algebraic contraction (27) evaluated on $K\lambda = D_W\lambda - W\lambda - m_N\lambda$ from the finite-difference clover remainder $\Delta^{\mathrm{clov}}_{\alpha_0,N}(y)$, giving (33). Next, fix $U \in SU(2)^{E(\Lambda_N)}$: since $f^{\mathrm{lat},a}_{++}(y)$ depends solely on link variables $U$, it commutes past $\frac{\overrightarrow{\partial}}{\partial\lambda}$ and factors out of the Berezin integral $\int \mathrm{d}_C\lambda\, e^{-\frac{1}{2}\lambda^T C D_W \lambda}(D_W\lambda)^a_-(y)\,\mathcal{O}_{\mathrm{spec}}(U,\lambda)$. Applying `CW` Eq. (13) (`\int \mathrm{d}_C\lambda\, e^{-\frac{1}{2}\lambda^T C D_W\lambda}(D_W\lambda)_i \Phi = \sum_j (C^{-1})_{ij}\int \mathrm{d}_C\lambda\, e^{-\frac{1}{2}\lambda^T C D_W\lambda}\partial_{\lambda_j}\Phi`, an exact polynomial identity holding without invertibility of $D_W$) and $\operatorname{Tr}_{\mathbf{2}}(X Y) = -\frac{1}{2}\sum_a X^a Y^a$ yields (34). When $\mathcal{O}_{\mathrm{spec}}$ contains no $\lambda(y)$ generator, $\frac{\overrightarrow{\partial}\mathcal{O}_{\mathrm{spec}}}{\partial\lambda^a_B(y)} = 0$ identically. $\square$

---

### 4.2 Theorem 3 (Collar-Subtracted Semi-Chiral Supercurrent Ward Identity and $Q_+$-Cohomological Anomaly Invariance)

To isolate the intrinsic operator transformation of $\mathcal{O}^{\mathrm{ren}}_{++++,N}(y)$ without any UV singularity from $S^\mu_{\mathrm{ren},N}(x)$ colliding with $y$ (implementing the integrated collared contact prescription highlighted in `QCD/docs/mass-current-normalization.md` lines 53--55 and `10_ope_contacts.md` Section 7.4), let $r_{\mathrm{col},N} \in \mathbb{N}$ be a collar radius (`2 < r_{\mathrm{col},N} < \frac{1}{3}\min_j |y - z_j|_\infty`) and choose a smooth test spinor $\alpha_{\mathrm{col}}(x)$ such that:
- $\alpha_{\mathrm{col}}(x) \equiv \alpha_0 = (\alpha_{0,+}, \alpha_{0,-}, 0, 0)^T$ for all $|x - y|_\infty \le r_{\mathrm{col},N} + 1$, and
- $\alpha_{\mathrm{col}}(x) \equiv 0$ for all $|x - y|_\infty \ge 2 r_{\mathrm{col},N}$ (so $\operatorname{supp}(\alpha_{\mathrm{col}})$ is disjoint from all external spectators $\mathcal{O}_{\mathrm{spec}}(z)$!).

Then $\nabla^c_\mu \alpha_{\mathrm{col}}(x)$ is supported **strictly inside the macroscopic/mesoscopic shell** $r_{\mathrm{col},N} < |x - y|_\infty \le 2 r_{\mathrm{col},N} + 1$, at positive distance from both $y$ and $z$!

### Theorem 3 (Exact Lattice Collar-Subtracted Semi-Chiral Ward Identity and Cohomological Scheme Invariance)

1. **Exact Finite-Lattice Collar-Subtracted Identity (Unconditional on $\Lambda_N$):** For every $\Lambda_N$ ($3 \mid N$), $|m_N| \le 1/2592$, collar profile $\alpha_{\mathrm{col}}$ as above, and separated spectator $\mathcal{O}_{\mathrm{spec}}(z)$ ($\operatorname{supp}(\mathcal{O}_{\mathrm{spec}}) \cap B_{2r_{\mathrm{col},N}+2}(y) = \emptyset$):
   $$
   -\sum_{r_{\mathrm{col},N} < |x - y|_\infty \le 2 r_{\mathrm{col},N}+1} a_N^4\,\bigl(\nabla^c_\mu \alpha_{\mathrm{col}}\bigr)^T(x)\,C\,\Bigl\langle S^\mu_{\mathrm{ren},N}(x)\,\mathcal{O}^{\mathrm{ren}}_{++++,N}(y)\,\mathcal{O}_{\mathrm{spec}}(z)\Bigr\rangle_N = Z_{S,N}\Bigl\langle \mathcal{A}^{\mathrm{collar}}_{\alpha_0, N}\bigl(\mathcal{O}^{\mathrm{ren}}_{++++,N}; y\bigr)\,\mathcal{O}_{\mathrm{spec}}(z)\Bigr\rangle_N, \tag{35}
   $$
   where the **separated Berezin EOM core $-4g_N\alpha_{0,-}\operatorname{Tr}(f^{\mathrm{lat}}_{++}(a_N^{-1} D_W\lambda_{\mathrm{phys}})_-)$ has dropped out identically**, and the local collared operator insertion at $y$ is
   $$
   \begin{aligned}
   \mathcal{A}^{\mathrm{collar}}_{\alpha_0, N}\bigl(\mathcal{O}^{\mathrm{ren}}_{++++,N}; y\bigr)
   &:= Z_{ff,N}\!\left[4 g_N \alpha_{0,-}\,\operatorname{Tr}_{\mathbf{2}}\!\Bigl(f^{\mathrm{lat}}_{++}(y)\Bigl[a_N^{-1}(W\lambda_{\mathrm{phys}})_-(y) + \frac{m_N}{a_N}\lambda_{\mathrm{phys},-}(y)\Bigr]\Bigr) + \Delta^{\mathrm{clov}}_{\alpha_0,N}(y) - \sum_{I \in \mathcal{I}_{\mathrm{mix}}} c_{I,N}\bigl(\delta^{\mathrm{lat}}_{\alpha_0}\mathcal{O}^{\mathrm{mix}}_{I,N}\bigr)(y)\right] \\
   &\quad - \sum_{x \in \operatorname{supp}(\alpha_{\mathrm{col}})} a_N^4\,\alpha_{\mathrm{col}}^T(x)\,C\,\Bigl(\mathfrak{m}^{\mathrm{sym}}_N\chi_{\mathrm{phys},N}(x) + \frac{\Delta\hat{\mu}_{EB,N}}{a_N}\chi^-_{\mathrm{phys},N}(x) + a_N^{-9/2} B^{\mathrm{bulk,sub}}_{0,N}(x)\Bigr)\,\mathcal{O}^{\mathrm{ren}}_{++++,N}(y) \\
   &\quad + A_N \sum_{x \in \operatorname{supp}(\alpha_{\mathrm{col}})} a_N^4\,\alpha_{\mathrm{col}}^T(x)\,C\,\bigl(\nabla^c_\mu T^\mu_{\mathrm{phys},N}\bigr)(x)\,\mathcal{O}^{\mathrm{ren}}_{++++,N}(y),
   \end{aligned} \tag{36}
   $$
   where $B^{\mathrm{bulk,sub}}_{0,N}(x) := B_{0,N}(x) - \hat{\mu}_{E,N}\chi^E_N(x) - \hat{\mu}_{B,N}\chi^B_N(x)$ is the subtracted dimensionless bulk defect (`B08` Eq. (24)), and the last line equals $-A_N \sum_{r_{\mathrm{col},N} < |x-y|_\infty \le 2r_{\mathrm{col},N}+1} a_N^4(\nabla^c_\mu\alpha_{\mathrm{col}})^T(x) C T^\mu_{\mathrm{phys},N}(x)\mathcal{O}^{\mathrm{ren}}_{++++,N}(y)$ by (13) -- **also supported strictly on the non-coincident shell $x \ne y$**!

2. **Two-Step UV Mixing Cancellation vs Universal Cohomological Anomaly (`Q_+` vs `Q_-`):**
   Let $(\mathcal{C}^\bullet, Q_+)$ be the continuum graded local operator complex equipped with nilpotent holomorphic differential $Q_+$ ($Q_+^2 = 0$) and anti-commuting second chiral partner $Q_-$ ($Q_+ Q_- + Q_- Q_+ = 0$, $Q_-^2 = 0$). Suppose along a trajectory satisfying `H-B08`, `H-C18`, `T1s`, and `(N)` (`T2b`), the collared limit $\lim_{r_{\mathrm{phys}}\downarrow 0}\lim_{N\to\infty}\mathcal{A}^{\mathrm{collar}}_{e_\pm, N}(\mathcal{O}^{\mathrm{ren}}_{++++,N}; y)$ converges in separated correlations to local dimension-$9/2$ continuum operators $\mathcal{Q}_+(\mathcal{O}_{\mathrm{ren}})(y)$ and $\mathcal{Q}_-(\mathcal{O}_{\mathrm{ren}})(y)$:
   - **(Step A -- Fixing non-closed Wilson counterterms via $Q_+$):** Requiring $\mathcal{Q}_+(\mathcal{O}_{\mathrm{ren}}) = 0$ eliminates all local counterterm variations $\sum_I c_I Q_+ \mathcal{O}^{\mathrm{mix}}_I$ outside $\ker Q_+$, leaving only residual scheme freedom $\mathcal{O}_{\mathrm{ren}} \mapsto \mathcal{O}'_{\mathrm{ren}} = \mathcal{O}_{\mathrm{ren}} + Q_+ \Lambda_{\mathrm{loc}} + \sum_{a} \kappa_a \mathcal{O}^{\mathrm{closed}}_a$ within $\ker Q_+$.
   - **(Step B -- $Q_+$-Cohomological Invariance of the Anomalous $Q_-$ Action):** Whenever $\mathcal{Q}_+^2 = 0$ and $\mathcal{Q}_+\mathcal{Q}_- + \mathcal{Q}_-\mathcal{Q}_+ = 0$ on renormalized local operators:
     1. Closure $\mathcal{Q}_+(\mathcal{O}_{\mathrm{ren}}) = 0$ implies $\mathcal{Q}_+\bigl(\mathcal{Q}_-(\mathcal{O}_{\mathrm{ren}})\bigr) = -\mathcal{Q}_-\bigl(\mathcal{Q}_+(\mathcal{O}_{\mathrm{ren}})\bigr) = 0$, so $\mathcal{Q}_-(\mathcal{O}_{\mathrm{ren}}) \in \ker \mathcal{Q}_+$ defines a cohomology class $[\mathcal{Q}_-(\mathcal{O}_{\mathrm{ren}})] \in H^\bullet(\mathcal{Q}_+) = \ker \mathcal{Q}_+ / \operatorname{im} \mathcal{Q}_+$;
     2. Under **any** $\mathcal{Q}_+$-exact local counterterm redefinition $\mathcal{O}'_{\mathrm{ren}} = \mathcal{O}_{\mathrm{ren}} + \mathcal{Q}_+\Lambda_{\mathrm{loc}}$,
        $$
        \mathcal{Q}_-(\mathcal{O}'_{\mathrm{ren}}) = \mathcal{Q}_-(\mathcal{O}_{\mathrm{ren}}) + \mathcal{Q}_-(\mathcal{Q}_+\Lambda_{\mathrm{loc}}) = \mathcal{Q}_-(\mathcal{O}_{\mathrm{ren}}) - \mathcal{Q}_+(\mathcal{Q}_-\Lambda_{\mathrm{loc}}), \tag{37}
        $$
        so $[\mathcal{Q}_-(\mathcal{O}'_{\mathrm{ren}})] = [\mathcal{Q}_-(\mathcal{O}_{\mathrm{ren}})]$ in $H^\bullet(\mathcal{Q}_+)$ is **strictly independent of all $\mathcal{Q}_+$-exact UV counterterm choices**! In particular, a non-zero class $[\mathcal{Q}_-(\mathcal{O}_{\mathrm{ren}})] \ne 0 \in H^\bullet(\mathcal{Q}_+)$ (the quantum semi-chiral anomaly lifting $\operatorname{Tr}(f_{++}f_{++})$ out of the $Q_-$-invariant subring at loop level) **cannot** be removed by any $\mathcal{Q}_+$-preserving local counterterm shift $\mathcal{O}_{\mathrm{ren}} \mapsto \mathcal{O}_{\mathrm{ren}} + \mathcal{Q}_+\Lambda_{\mathrm{loc}}$.

**Proof.** Apply Theorem 1A Eq. (11) to the product $\mathcal{O}^{\mathrm{ren}}_{++++,N}(y)\,\mathcal{O}_{\mathrm{spec}}(z)$ with test profile $\alpha_{\mathrm{col}}$. Because $\operatorname{supp}(\alpha_{\mathrm{col}}) \cap \operatorname{supp}(\mathcal{O}_{\mathrm{spec}}(z)) = \emptyset$, $\delta^{\mathrm{lat}}_{\alpha_{\mathrm{col}}}\mathcal{O}_{\mathrm{spec}}(z) = 0$ identically, so the graded Leibniz rule reduces $\delta^{\mathrm{lat}}_{\alpha_{\mathrm{col}}}(\mathcal{O}^{\mathrm{ren}}_{++++,N}(y)\mathcal{O}_{\mathrm{spec}}(z))$ to $(\delta^{\mathrm{lat}}_{\alpha_0}\mathcal{O}^{\mathrm{ren}}_{++++,N})(y)\,\mathcal{O}_{\mathrm{spec}}(z)$ (since $\alpha_{\mathrm{col}} \equiv \alpha_0$ on the stencil of $\mathcal{O}^{\mathrm{ren}}_{++++,N}(y)$). Substituting Lemma 4.1 Eqs. (33)--(34) sets the $(D_W\lambda)_-(y)$ expectation to **exact zero** because $y \notin \operatorname{supp}_\lambda(\mathcal{O}_{\mathrm{spec}}(z))$, while $\nabla^c_\mu\alpha_{\mathrm{col}}(x) = 0$ for $|x - y|_\infty \le r_{\mathrm{col},N}$ restricts the left-hand sum to the separated shell $r_{\mathrm{col},N} < |x - y|_\infty \le 2r_{\mathrm{col},N}+1$, proving (35)--(36). Part 2 follows immediately from $\mathcal{Q}_+^2 = 0$ and $\mathcal{Q}_+\mathcal{Q}_- = -\mathcal{Q}_-\mathcal{Q}_+$: $\mathcal{Q}_+(\mathcal{O}_{\mathrm{ren}} + \mathcal{Q}_+\Lambda_{\mathrm{loc}}) = 0 + \mathcal{Q}_+^2\Lambda_{\mathrm{loc}} = 0$, and $\mathcal{Q}_-(\mathcal{O}_{\mathrm{ren}} + \mathcal{Q}_+\Lambda_{\mathrm{loc}}) - \mathcal{Q}_-(\mathcal{O}_{\mathrm{ren}}) = -\mathcal{Q}_+(\mathcal{Q}_-\Lambda_{\mathrm{loc}}) \in \operatorname{im}\mathcal{Q}_+$. $\square$

---

## 5. Summary of Negative Controls and Cross-Walk to Pinned November Archives

| Control ID | Faulty Assumption / Omission | Mathematical Failure Mode | Formal & Rational Verification |
|---|---|---|---|
| `NC1` | Confuse scalar gluino mass $\mathcal{M}_N = \frac{1}{2}\lambda^T C\lambda$ (even, dim $3$) with spinor defect $\chi_N = \sum_a \gamma(F^a)\lambda^a$ (odd, dim $7/2$), or use weak `T1w` ($|\Delta\hat{\mu}_{EB}| \to 0$) instead of `T1s` ($N|\Delta\hat{\mu}_{EB}| \to 0$) | Grading violation ($\mathcal{G}^{\mathrm{even}} \ne \mathcal{G}^{\mathrm{odd}}$); $\Delta\hat{\mu}_{EB} = \kappa N^{-1/2} \to 0$ still diverges as $\kappa N^{1/2}/\ell \to \infty$ in physical units, and macroscopic $t_N = N/3$ fails thermal suppression $(t_N/N)^3 = 1/27$ | Lean `nc1_weak_t1w_diverges_in_physical_units` & `nc1_macroscopic_slice_thermal_residual` + Python `NC1` |
| `NC2` | Claim anti-chiral $\bar{Q}_{\dot{\pm}} f_{++}$ vanishes on-shell (confusing $(Q_+, Q_-)$ with $(\bar{Q}_{\dot{+}}, \bar{Q}_{\dot{-}})$) | $\bar{Q}_{\dot{+}} f_{++} = 2g(i D_1 - D_2)\lambda_-$ and $\bar{Q}_{\dot{-}} f_{++} = -2g(D_0 + i D_3)\lambda_-$ lie strictly outside $\operatorname{span}\{(\not\! D\lambda)_{\dot{+}}, (\not\! D\lambda)_{\dot{-}}\}$ and are non-zero on lossless Dirac solutions | Lean `nc2_antichiral_fpp_not_dirac_eom` + Python `NC2` |
| `NC3` | Omit Wilson improvement current $A_N T^\mu_N$, drop coincident Berezin spectator contacts or separated $(W\lambda + m_N\lambda)_-$ defects in $Q_-\operatorname{Tr}(f_{++}f_{++})$, or force a single naive Z-factor across $E^+ \oplus T_2^+$ | Leaves unsubtracted $\gamma^\mu\chi$ mixing, falsifies the finite-lattice Ward identity at both $z = y$ and $z \ne y$, and contaminates $\mathcal{O}_{++++}$ with spurious $\operatorname{Tr}(f_{--}^2)$ when $Z_{E^+} \ne Z_{T_2^+}$ | Lean `nc3_omitted_contact_and_improvement_obstructions` & `nc3_confusing_e_plus_and_t2_plus_breaks_spin_2_0` + Python `NC3` |
| `NC4` | Attempt to cancel a non-trivial $\mathcal{Q}_+$-cohomology anomaly class $[\mathcal{A}_{\mathrm{anom}}] \ne 0 \in H^\bullet(\mathcal{Q}_+)$ via $\mathcal{Q}_+$-preserving local counterterm redefinitions $\mathcal{O} \mapsto \mathcal{O} + \mathcal{Q}_+\Lambda$ | $\mathcal{Q}_-(\mathcal{O} + \mathcal{Q}_+\Lambda) = \mathcal{Q}_-\mathcal{O} - \mathcal{Q}_+(\mathcal{Q}_-\Lambda)$ shifts only by a $\mathcal{Q}_+$-coboundary, leaving the cohomology pairing with any $\mathcal{Q}_+$-cocycle functional strictly non-zero | Lean `nc4_cohomological_anomaly_irremovable` + Python `NC4` |

### Cross-Walk to Pinned November Sources

1. **`OpenAI-QCD-20261104` (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`) & `QCD` (`9b2971888b9d525431bdb398ae2cb3ac33bf28e5`):**
   - `proof/YM/Massive/Target/Calibration.lean` (`UV.RawSym`, L128--140; `Calibration.Transported`, L167--171; `SectionLaws.mesons`, L189--191; `Mixing`, L197--206): Fixes unrenormalized symmetry actions before quotienting and calibrates local composite mixing matrices `P.mix d u i` along a single trajectory, mirrored in our renormalized current $S^\mu_{\mathrm{ren},N} = Z_{S,N}(S^\mu_N + A_N T^\mu_N)$ (Eq. (7)), hypercubic $E^+ \oplus T_2^+$ block renormalization (Proposition 4.1A), and composite subtraction $\mathcal{O}^{\mathrm{ren}}_{++++,N}$ (Eq. (32)).
   - `proof/YM/Massive/Aperture/Mass.lean` (`flux`, L44; `panelised`, L59--65; `prized`, L72--77) and `proof/YM/Massive/Kindred/Studio.lean` (`Camera`, L59--62; `Launch`, L71--72): Provide exact Grassmann bilinear source exponentiation and multi-scale source aperture transport.
   - `docs/mass-current-normalization.md` in `QCD` (L19--55): Distinguishes raw continuum divergence equations from contact-driven current normalization (`PCAC.axialWard`, `PCAC.charge`) and identifies integrated collared Ward identities across internal composite insertions (L53--55) as the exact normalization test -- directly realized for `SU(2)` Wilson-Majorana supercurrents in Theorem 1A, Corollary 1A.1, and Theorem 3 Eq. (35).
2. **`OpenAI-chiral-20261115` (`986dd35e0c0c930b90b0cd5886fb066ff7126be0`):**
   - `YM/CF/Matter/Indices.lean` (`ExTwo.gen`, L13; `trace_gen`, L39--41; `quad_gen`, L42--45; `cubic_gen`, L46--50) and `YM/CF/Matter/Anomaly.lean` (`det_one_deriv`, L21--50; `SU.local_polynomial`, L104--111): Formalize exact representation trace polynomials separating vanishing vs non-vanishing local anomaly invariants without inferring nonperturbative restoration from perturbative matching (L5--6).
   - `GaugeFieldConstruction/ContinuumIngredients.lean` (`WilsonProjectionAndPhase`, L112--121; `BareMeasurementsOnOnePath.on_elected`, L157--167): Separates chiral projection/phase algebra and terminal vacuum-screen bounds (`1/2 < ||IntegralReadOnTorus||`, L165) from local bare insertion identities.
3. **`OpenAI-YM-20261104` (`c1bb5a5566b2bad9d593980d470439f815895317`):**
   - `lean/YangMills/Existence.lean` (`Wilson.ContinuumLimit`, L20--38; `Wilson.Construction.Realizes`, L41--46): Pins the pure-gauge continuum reconstruction baseline; supersymmetry currents, Majorana gluinos, and semi-chiral composite Ward contacts are absent there and require the explicit `SU(2)` Wilson-Majorana constructions developed here.
