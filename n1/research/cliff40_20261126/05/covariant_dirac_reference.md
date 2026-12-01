# Covariant interacting Dirac reference and irrelevant bilinear contraction on curved histories

Task `cliff40-05`, [Issue #139](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/139), parent [#118](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/118), umbrella [#134](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/134). Route: `wilson_majorana`, frozen gate `C16` (feeding `C15` via `cliff40-03`).
Human operator: Li Botao (`lbotao399-stack`). Authoring AI system: Google Antigravity (`Gemini`, main research agent). Separate mathematical and scope review: distinct internal AI review subagent (`independent_review.md`), not external human refereeing or formal Lean verification.
Branch base on `main`: `1393f147044ca7e3357b55e805cbdd4beca172c6` (incorporating declared baseline `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`).

## 1. Conventions, pinned inputs, and summary of proved statements

All spinor, color, block-averaging, seam, and Gaussian-rescaling conventions match [N15], [W1], [W4], [Bridge], [W2], and [C03] verbatim:

- Lattice spacing and precision: fine torus \(\Lambda_N = \prod_{\nu=0}^3 \mathbb{Z}/N_\nu\mathbb{Z}\), coarse torus \(\Lambda_n = \prod_{\nu=0}^3 \mathbb{Z}/n_\nu\mathbb{Z}\) with \(N_\nu = L n_\nu\) for odd block ratio \(L \ge 3\), and Majorana kernel precision \(a = 1\).
- Euclidean Clifford and charge matrices on \(\mathbb{C}^4_{\mathrm{spin}}\) ([N15], Section 1.3):
  \[
  \gamma_0 = \sigma_3 \otimes \mathbf{1}_2,\qquad
  \gamma_i = -\sigma_2 \otimes \sigma_i\ (i=1,2,3),\qquad
  C = \sigma_1 \otimes (\mathrm{i}\sigma_2),\qquad
  \gamma_5 = \gamma_0\gamma_1\gamma_2\gamma_3 = -\sigma_1\otimes\mathbf{1}_2,
  \]
  satisfying \(\gamma_\nu^\dagger = \gamma_\nu\), \(\{\gamma_\nu,\gamma_\rho\} = 2\delta_{\nu\rho}\mathbf{1}_4\), \(C^{\mathsf T} = -C\), \(C^2 = -\mathbf{1}_4\), \(C\gamma_\nu C^{-1} = -\gamma_\nu^{\mathsf T}\), and quaternionic reality \(B := C\gamma_5 = -\mathbf{1}_2\otimes(\mathrm{i}\sigma_2)\) with \(B\gamma_\nu B^{-1} = \gamma_\nu^{\mathsf T} = \overline{\gamma_\nu}\), \(B^{\mathsf T} C B = C\), \(\det B = 1\).
- Adjoint color and antiperiodic temporal seam ([N15], Section 1.2): for compact link field \(V : \Lambda_n \times \{0,1,2,3\} \to \mathrm{SU}(2)\), \(\operatorname{Ad}(V_{X,\nu})_{ab} = \frac{1}{2}\operatorname{tr}(\sigma_a V_{X,\nu}\sigma_b V_{X,\nu}^\dagger) \in \mathrm{SO}(3)\), seam factor \(s_\nu(X) = -1\) if \(\nu = 0\) and \(X_0 = \tau_c\) (and \(+1\) otherwise), and signed orthogonal link \(\widetilde{V}_{X\to X+e_\nu} := s_\nu(X)\operatorname{Ad}(V_{X,\nu}) \in \mathrm{O}(3)\), \(\widetilde{V}_{X+e_\nu\to X} := \widetilde{V}_{X\to X+e_\nu}^{\mathsf T}\).
- Single-substep vs sequential ratio-\(3\) Schur composition ([ROUTE] Section 1, [W4] Eqs. (1)–(3), [W2] item 2, [C03] Eq. (1)):
  For one odd-ratio substep of ratio \(L_{\mathrm{sub}} \ge 3\) at unit precision \(a = 1\) with retained Grassmann rescaling \(\chi = \sqrt{L_{\mathrm{sub}}}\,\chi'\), the single-substep Schur map is
  \[
  \mathcal{S}_{L_{\mathrm{sub}}}(D; U) := L_{\mathrm{sub}}\Bigl[\mathbf{1} - Q_{L_{\mathrm{sub}}}(U)\bigl(D + Q_{L_{\mathrm{sub}}}(U)^{\mathsf T} Q_{L_{\mathrm{sub}}}(U)\bigr)^{-1} Q_{L_{\mathrm{sub}}}(U)^{\mathsf T}\Bigr],
  \tag{1a}
  \]
  whose flat covariance contact is \(\frac{1}{L_{\mathrm{sub}}}\mathbf{1}\). In `Route W-Oct`, a scale step of total block ratio \(L = 3^j\) (\(j \ge 1\)) across intermediate link configurations \(\mathbf{U} = (U^{(0)}, \dots, U^{(j-1)})\) on \(\Lambda_{3^{j-s} n}\) is the **\(j\)-fold composition of ratio-\(3\) substeps**:
  \[
  \mathcal{S}_3^{(0)}(D;\mathbf{U}) := D,\qquad
  \mathcal{S}_3^{(s+1)}(D;\mathbf{U}) := \mathcal{S}_3\bigl(\mathcal{S}_3^{(s)}(D;\mathbf{U});\, U^{(s)}\bigr)\quad (0 \le s \le j-1).
  \tag{1b}
  \]
  At the flat connection \(\mathbf{U} = \mathbf{1}\), \(\mathcal{S}_3^{(j)}(D;\mathbf{1}) = \mathcal{S}_3^{\circ j}(D;\mathbf{1})\) has geometric-sum contact \(\sum_{r=1}^j 3^{-r} = \frac{1 - 3^{-j}}{2}\) ([W4] Eq. (3)), which coincides with the single-step map \(\mathcal{S}_{3^j}(D;\mathbf{1})\) **only at \(j = 1\)** (`NC4` in `verify_covariant_reference.py`). All scalar/Pfaffian normalizers and Berezin Jacobians of the conditional measure remain untouched in the body factor.
- Exponential spatial operator and Grassmann norms ([Bridge] Section 6, [W1] Definition N): for an operator \(A\) on \(\mathcal{H}_n = \mathbb{C}^{\Lambda_n}\otimes\mathbb{C}^3\otimes\mathbb{C}^4\) with \(12\times 12\) blocks \(A(X,Y) \in \operatorname{End}(\mathbb{C}^3\otimes\mathbb{C}^4)\) and torus \(\ell^1\)-distance \(\operatorname{dist}_1(X,Y) = \min_{\ell\in\mathbb{Z}^4} |X - Y + n\ell|_1\), define for \(\alpha \ge 0\):
  \[
  \|A\|_{\mathrm{op},\alpha} := \max\!\left\{
  \sup_{X\in\Lambda_n}\sum_{Y\in\Lambda_n}\mathrm{e}^{\alpha\operatorname{dist}_1(X,Y)}\|A(X,Y)\|,\;
  \sup_{Y\in\Lambda_n}\sum_{X\in\Lambda_n}\mathrm{e}^{\alpha\operatorname{dist}_1(X,Y)}\|A(X,Y)\|
  \right\},
  \tag{2}
  \]
  and on \(\mathbb{Z}^4\) write \(\|K\|_{\mathrm{op},\alpha,\mathbb{Z}^4} := \sum_{r\in\mathbb{Z}^4}\mathrm{e}^{\alpha|r|_1}\|K(r)\|\). By Schur's test and the triangle inequality, \(\|A\| \le \|A\|_{\mathrm{op},0} \le \|A\|_{\mathrm{op},\alpha}\) and \(\|AB\|_{\mathrm{op},\alpha} \le \|A\|_{\mathrm{op},\alpha}\|B\|_{\mathrm{op},\alpha}\). For any curved operator \(A\) with \((C_c A)^{\mathsf T} = -C_c A\), Cauchy–Schwarz and the Frobenius-to-operator bound on \(\mathbb{C}^{12}\) give \(\sum_{u,v=1}^{12}|(C_c A)(X,Y)_{uv}| \le 12\|(C_c A)(X,Y)\|_{\mathrm{F}} \le 12\sqrt{12}\|A(X,Y)\| = 24\sqrt{3}\|A(X,Y)\| < 48\|A(X,Y)\|\); accounting for root choice among the two endpoints (cancelling \(1/2\)) bounds the complete Majorana bilinear \(\mathcal{B}_A(\psi) := \frac{1}{2}\psi^{\mathsf T} C_c A \psi\) in [W1] Definition N by
  \[
  \|\mathcal{B}_A\|_{h,\alpha} \le 48 h^2 \|A\|_{\mathrm{op},\alpha}.
  \tag{3}
  \]

This packet proves four bounded theorems inside `n1/research/cliff40_20261126/05/`:

1. **Joint strip holomorphy and signed-mass exponential kernel bounds (Theorem 2.1):** Across \(|\mu| \le 2^{-16}\), \(1/2 \le z \le 2\), and \(\max_\nu |\operatorname{Im} p_\nu| \le 2^{-24}\), \(D_{\mu,z}(p)\) satisfies \(D_{\mu,z}(p) = z D_{\mu,1}(p)[\mathbf{1}_4 + \frac{z-1}{2} D_{\mu,1}(p)]^{-1}\), is jointly holomorphic in \((\mu, p^\circ)\) with \(\|D_{\mu,z}(p)\| \le 3\), and its Fourier coefficients \(K_{\mu,z}(r) := (2\pi)^{-4}\int_{[-\pi,\pi]^4}\mathrm{e}^{-\mathrm{i}p\cdot r}D_{\mu,z}(p)\,\mathrm{d}^4 p\) satisfy \(\|K_{\mu,z}(r)\| \le 3\mathrm{e}^{-2^{-24}|r|_1}\) and \(\|\partial_\mu K_{\mu,z}(r)\| \le 3\cdot 2^{17}\mathrm{e}^{-2^{-24}|r|_1}\) on \(|\mu| \le 2^{-17}\).
2. **Gauge-covariant reference \(D_{\mu,z}(V)\) on curved thermal histories (Theorem 3.1):** Lifting \(K_{\mu,z}(r)\) along forward displacements \(\psi(X + r \bmod n)\) via symmetric averages \(W_V(X;r)\) over all shortest lattice paths \(\mathcal{P}(r)\) produces a local, \(\mathrm{SU}(2)\)-covariant operator \(D_{\mu,z}(V)\) matching the thermal-periodized invariant family on \(\mathrm{e}^{+\mathrm{i}p\cdot X}\) modes at \(V = \mathbf{1}\) (and reproducing \(D_W(m; V)\) verbatim when applied to \(K_{D_W(m)}\)), preserving the 96-element thermal hypercubic group, satisfying exact Majorana skew-symmetry \((C_c D_{\mu,z}(V))^{\mathsf T} = -C_c D_{\mu,z}(V)\) and quaternionic reality \((I\otimes B)D_{\mu,z}(V)(I\otimes B)^{-1} = \overline{D_{\mu,z}(V)}\), with explicit compatible-frame Lipschitz and frame-free plaquette-spread bounds.
3. **Exact mass/kinetic coordinate bijection and weighted contraction of the complete irrelevant bilinear (Proposition 4.1 & Theorem 4.1):** Matching \(D^{\mathrm{flat}}(0) = m_{\mathrm{lat}}\mathbf{1}_4\) and \(\partial_{p_\nu} D^{\mathrm{flat}}(0) = z_{\mathrm{lat}}\mathrm{i}\gamma_\nu\) via \(z = z_{\mathrm{lat}}(1 - m_{\mathrm{lat}}/2)^{-2}\), \(\mu = m_{\mathrm{lat}}(1 - m_{\mathrm{lat}}/2)/z_{\mathrm{lat}}\) isolates the complete second-order-vanishing remainder \(R^{\mathrm{flat}} = D^{\mathrm{flat}} - D_{\mu,z}\) without discarding any higher-derivative or Wilson axial-defect channel. Under \(j\)-fold ratio-\(3\) blocking \(\mathcal{S}_3^{\circ j}(\,\cdot\,;\mathbf{1})\) (\(L = 3^j\)), the complete remainder contracts by \(O(3^{-j})\) on the real torus and by \(O(3^{-j/2})\) in \(\|\cdot\|_{\mathrm{op},\alpha_{\mathrm{out}}}\), uniformly across both signs of real \(\mu\) (plus an unconditional initial massive Wilson bridge at depth zero).
4. **Curved Combes–Thomas Schur forcing and quantitative Task 03 admission (Theorem 5.1):** Combes–Thomas exponential conjugation yields volume-independent weighted bounds both for a single curved substep \(\mathcal{S}_{L_{\mathrm{sub}}}\) and for \(j\) sequential curved ratio-\(3\) substeps \(\mathcal{S}_3^{(j)}\) with explicit link-error and interaction-quadratic forcing, directly supplying checkable sufficient conditions in the actual norm for [C03] Eq. (20) (centered at \(D_{3^j\mu,z}(V_{\mathrm{flat}})\)) and [C03] Eq. (19) (centered at \(D_j(\mathbf{1})\)).

---

## 2. Joint strip holomorphy and signed-mass spatial bounds for \(D_{\mu,z}\)

Recall [W4] Eq. (4) at \(a = 1\): for \(z \in [1/2, 2]\), \(\mu \in \mathbb{C}\), and \(p \in \mathbb{C}^4\) away from singularities,
\[
D_{\mu,z}(p)^{-1} = \frac{1}{2}\mathbf{1}_4 + \frac{1}{z}\sum_{n\in\mathbb{Z}^4} w_n(p)\,\bigl[\mu\mathbf{1}_4 + \mathrm{i}\gamma\cdot(p + 2\pi n)\bigr]^{-1},
\qquad
w_n(p) := \prod_{\nu=0}^3 \left[\frac{2\sin(p_\nu/2)}{p_\nu + 2\pi n_\nu}\right]^2,
\tag{4}
\]
with removable quotients given by their entire values. Because \(D_{\mu,z}(p)^{-1} - \frac{1}{2}\mathbf{1}_4 = \frac{1}{z}\bigl(D_{\mu,1}(p)^{-1} - \frac{1}{2}\mathbf{1}_4\bigr)\), we have the exact kinetic resolvent identity
\[
\boxed{
D_{\mu,z}(p) = z\,D_{\mu,1}(p)\!\left[\mathbf{1}_4 + \frac{z-1}{2}\,D_{\mu,1}(p)\right]^{-1},
}
\tag{5}
\]
where \([\mathbf{1}_4 + \frac{z-1}{2}D_{\mu,1}(p)]^{-1} = \mathbf{1}_4 - \frac{z-1}{2z}D_{\mu,z}(p)\) extends holomorphically across every point where \(D_{\mu,z}(p)\) is holomorphic.

**Lemma 2.1 (Exact Parseval filter identities on the complex strip).** Let \(p = k + \mathrm{i}\eta\) with \(k \in [-\pi,\pi]^4\) and \(\eta \in \mathbb{R}^4\). Then:
\[
\sum_{n\in\mathbb{Z}^4} w_n(p) = 1,
\qquad
\sum_{n\in\mathbb{Z}^4} |w_n(k+\mathrm{i}\eta)| = \prod_{\nu=0}^3 \frac{\sinh\eta_\nu}{\eta_\nu} \le \mathrm{e}^{4\|\eta\|_\infty},
\qquad
\sum_{n\in\mathbb{Z}^4} |w_n(k+\mathrm{i}\eta) - w_n(k)| \le \mathrm{e}^{4\|\eta\|_\infty} - 1,
\tag{6}
\]
where \(\sinh(0)/0 := 1\).

*Proof.* Define \(G_{k,\eta}(s) := \exp\bigl(-(\mathrm{i}k - \eta)\cdot s\bigr)\) for \(s \in [-1/2, 1/2]^4\). Its Fourier coefficient at \(n \in \mathbb{Z}^4\) relative to the orthonormal basis \(\{\mathrm{e}^{\mathrm{i}2\pi n\cdot s}\}_{n\in\mathbb{Z}^4}\) of \(L^2([-1/2,1/2]^4)\) satisfies \(w_n(k+\mathrm{i}\eta) = \bigl(\widehat{G_{k,\eta}}(n)\bigr)^2\). Plancherel's identity applied to \(\langle \overline{G_{k,\eta}(-\,\cdot\,)}, G_{k,\eta}\rangle_{L^2([-1/2,1/2]^4)} = \int_{[-1/2,1/2]^4} 1\,\mathrm{d}^4 s = 1\) gives \(\sum_{n\in\mathbb{Z}^4} w_n(p) = 1\) for all \(p \in \mathbb{C}^4\). Parseval's identity gives
\[
\sum_{n\in\mathbb{Z}^4} |w_n(k+\mathrm{i}\eta)| = \|G_{k,\eta}\|_{L^2}^2 = \prod_{\nu=0}^3 \int_{-1/2}^{1/2} \mathrm{e}^{2\eta_\nu s}\,\mathrm{d}s = \prod_{\nu=0}^3 \frac{\sinh\eta_\nu}{\eta_\nu} \le \mathrm{e}^{\|\eta\|_1} \le \mathrm{e}^{4\|\eta\|_\infty},
\]
and Cauchy–Schwarz gives \(\sum_n |w_n(k+\mathrm{i}\eta) - w_n(k)| \le \|G_{k,\eta} - G_{k,0}\|_{L^2}(\|G_{k,\eta}\|_{L^2} + \|G_{k,0}\|_{L^2}) \le (\mathrm{e}^{2\|\eta\|_\infty}-1)(\mathrm{e}^{2\|\eta\|_\infty}+1) = \mathrm{e}^{4\|\eta\|_\infty} - 1\). \(\square\)

**Theorem 2.1 (Joint strip holomorphy and signed-mass kernel decay).** For every \(z \in [1/2, 2]\), every \(\mu \in \mathbb{C}\) with \(|\mu| \le 2^{-16}\), and every \(p \in \mathcal{T}_{2^{-24}} := \{p \in \mathbb{C}^4 : \max_\nu |\operatorname{Im} p_\nu| \le 2^{-24}\}\), \(D_{\mu,z}(p)\) extends to a \(2\pi\mathbb{Z}^4\)-periodic mapping jointly holomorphic in \((\mu, p^\circ)\) with
\[
\boxed{
\|D_{\mu,z}(p)\| \le 3 \qquad \bigl(|\mu| \le 2^{-16},\; \tfrac{1}{2} \le z \le 2,\; \max_\nu |\operatorname{Im} p_\nu| \le 2^{-24}\bigr).
}
\tag{7}
\]
With the forward-shift Fourier convention \(D_{\mu,z}(p) = \sum_{r\in\mathbb{Z}^4}\mathrm{e}^{+\mathrm{i}p\cdot r} K_{\mu,z}(r)\), its \(\mathbb{Z}^4\) coefficients
\[
K_{\mu,z}(r) := \frac{1}{(2\pi)^4}\int_{[-\pi,\pi]^4} \mathrm{e}^{-\mathrm{i}p\cdot r} D_{\mu,z}(p)\,\mathrm{d}^4 p
\tag{8a}
\]
satisfy for all \(r \in \mathbb{Z}^4\):
\[
\|K_{\mu,z}(r)\| \le 3\,\mathrm{e}^{-2^{-24}|r|_1} \quad (|\mu| \le 2^{-16}),
\qquad
\|\partial_\mu K_{\mu,z}(r)\| \le 3\cdot 2^{17}\,\mathrm{e}^{-2^{-24}|r|_1} \quad (|\mu| \le 2^{-17}).
\tag{8b}
\]

*Proof.* For any \(\mu \in \mathbb{C}\) and \(q = u + \mathrm{i}\eta \in \mathbb{C}^4\) (\(u,\eta \in \mathbb{R}^4\)) with \(|u|_2^2 > |\mu|^2 + |\eta|_2^2\), \((\mu\mathbf{1}_4 + \mathrm{i}\gamma\cdot q)(\mu\mathbf{1}_4 - \mathrm{i}\gamma\cdot q) = (\mu^2 + \sum_{\nu=0}^3 q_\nu^2)\mathbf{1}_4\) gives
\[
\left\|\bigl[\mu\mathbf{1}_4 + \mathrm{i}\gamma\cdot(u+\mathrm{i}\eta)\bigr]^{-1}\right\|
\le \frac{|\mu| + |u|_2 + |\eta|_2}{|u|_2^2 - |\mu|^2 - |\eta|_2^2}.
\tag{9}
\]
Split \(\operatorname{Re} p = k \in [-\pi,\pi]^4\) into two overlapping regions:

*Region A (\(|p_\nu| \le 1/32\) for all \(\nu\), \(|\mu| \le 2^{-16}\)).* Here \(|k|_2 \le 1/16\), \(|\eta|_2 \le 1/16\), and \(\mathrm{e}^{4\|\eta\|_\infty} \le \mathrm{e}^{1/8} \le 8/7\). Every \(n \in \mathbb{Z}^4\setminus\{0\}\) has \(|k + 2\pi n|_2 \ge 2\pi - 1/32 > 6\), so (9) gives \(\|[\mu\mathbf{1}_4 + \mathrm{i}\gamma\cdot(p+2\pi n)]^{-1}\| < 1/5\). Moreover \(|w_0(p) - 1| \le \mathrm{e}^{1/8} - 1 \le 1/7\), so \(|w_0(p)| \ge 6/7\) and \(\sum_{n\ne 0}|w_n(p)| \le 8/7 - 6/7 = 2/7\). Left-multiplying (4) by \(z(\mu\mathbf{1}_4 + \mathrm{i}\gamma\cdot p)\) cancels the complex Dirac cone \(\mu^2 + \sum_\nu p_\nu^2 = 0\) identically:
\[
D_{\mu,z}(p) = \left[
w_0(p)\mathbf{1}_4 + (\mu\mathbf{1}_4 + \mathrm{i}\gamma\cdot p)\left\{
\frac{z}{2}\mathbf{1}_4 + \sum_{n\ne 0} w_n(p)\,\bigl[\mu\mathbf{1}_4 + \mathrm{i}\gamma\cdot(p+2\pi n)\bigr]^{-1}
\right\}
\right]^{-1} z(\mu\mathbf{1}_4 + \mathrm{i}\gamma\cdot p).
\tag{10}
\]
Since \(\|\mu\mathbf{1}_4 + \mathrm{i}\gamma\cdot p\| \le 2^{-16} + 1/16 + 1/16 = 8193/65536\) and the brace has norm \(\le 1 + (2/7)(1/5) = 37/35\), the square bracket differs from \(\mathbf{1}_4\) by at most \(1/7 + (8193/65536)(37/35) = 630821/2293760 < 1/3\), giving joint holomorphy and \(\|D_{\mu,z}(p)\| \le \frac{3}{2}\cdot 2\cdot\frac{8193}{65536} = \frac{24579}{65536} < 1\).

*Region B (\(\|k\|_\infty \ge 1/64\), \(\|\eta\|_\infty \le 2^{-24}\), \(|\mu| \le 2^{-16}\)).* Every image \(u = k + 2\pi n\) has \(|u|_2 \ge 1/64\) while \(|\eta|_2 \le 2^{-23}\). By (9), \(\|[\mu\mathbf{1}_4 + \mathrm{i}\gamma\cdot(u+\mathrm{i}\eta)]^{-1}\| \le \frac{16}{15|u|_2} \le \frac{1024}{15}\). Comparing \(D_{\mu,z}(k+\mathrm{i}\eta)^{-1}\) with \(D_{0,z}(k)^{-1}\) via Lemma 2.1 and \(1/z \le 2\) gives
\[
\begin{aligned}
\left\|D_{\mu,z}(k+\mathrm{i}\eta)^{-1} - D_{0,z}(k)^{-1}\right\|
&\le \frac{2048}{15}\frac{4\cdot 2^{-24}}{1 - 4\cdot 2^{-24}}
+ \frac{32\cdot 64^2}{15}(2^{-16} + 2^{-23})
= \frac{541196159}{4026530880} < \frac{1}{6}.
\end{aligned}
\tag{11}
\]
Since \(\operatorname{Re} D_{0,z}(k)^{-1} = \frac{1}{2}\mathbf{1}_4\) (\(\|D_{0,z}(k)\| \le 2\)), (11) gives \(\|D_{\mu,z}(k+\mathrm{i}\eta)\| \le 2/(1 - 2/6) = 3\), agreeing with Region A on \(\|k\|_\infty < 1/64\) since \(1/64 + 2^{-24} < 1/32\). Shifting the contour in (8a) to \(\operatorname{Im} p_\nu = -2^{-24}\operatorname{sgn}(r_\nu)\) makes \(|\mathrm{e}^{-\mathrm{i}p\cdot r}| = \mathrm{e}^{-2^{-24}|r|_1}\), proving the first inequality in (8b); Cauchy's integral formula on \(|\zeta - \mu| = 2^{-17}\) proves the second. \(\square\)

---

## 3. Gauge-covariant lift \(D_{\mu,z}(V)\), Majorana reality, and curvature bounds

For each lattice displacement \(r \in \mathbb{Z}^4\), let \(\mathcal{P}(r)\) denote the set of all \(M(r) := \frac{|r|_1!}{|r_0|!\,|r_1|!\,|r_2|!\,|r_3|!}\) shortest nearest-neighbor paths on \(\mathbb{Z}^4\) from \(0\) to \(r\). Given a compact link field \(V\) on \(\Lambda_n\) with signed orthogonal links \(\widetilde{V}_{X\to X\pm e_\nu} \in \mathrm{O}(3)\) incorporating the antiperiodic seam \(s_\nu(X)\), define the symmetric shortest-path parallel transport from \(X \in \Lambda_n\) along \(r \in \mathbb{Z}^4\) by
\[
W_V(X; r) := \frac{1}{M(r)} \sum_{\wp \in \mathcal{P}(r)} \widetilde{V}(X; \wp) \in \operatorname{End}(\mathbb{R}^3_{\mathrm{color}}),
\qquad
W_V(X; 0) = \mathbf{1}_3,
\tag{12}
\]
and define the curved reference operator \(D_{\mu,z}(V)\) on \(\mathcal{H}_n = \mathbb{C}^{\Lambda_n}\otimes\mathbb{C}^3\otimes\mathbb{C}^4\) by
\[
\boxed{
\bigl(D_{\mu,z}(V)\psi\bigr)(X)
:= \sum_{r\in\mathbb{Z}^4} \bigl(W_V(X; r) \otimes K_{\mu,z}(r)\bigr)\,\psi(X + r \bmod n),
}
\tag{13}
\]
with torus matrix blocks
\[
D_{\mu,z}(V)(X, Y) = \sum_{\ell\in\mathbb{Z}^4} W_V(X; Y - X + n\ell) \otimes K_{\mu,z}(Y - X + n\ell).
\tag{14}
\]
Writing \(\mathcal{L}_V(K)\) for the lift (13) of any absolutely summable \(\mathbb{Z}^4\) kernel \(K(r) = (2\pi)^{-4}\int_{[-\pi,\pi]^4}\mathrm{e}^{-\mathrm{i}p\cdot r} D(p)\,\mathrm{d}^4 p\), the bare Wilson symbol \(D_W(m;p) = \bigl(m + \sum_\nu(1-\cos p_\nu)\bigr)\mathbf{1}_4 + \mathrm{i}\sum_\nu\gamma_\nu\sin p_\nu\) has \(K_{D_W(m)}(0) = (m+4)\mathbf{1}_4\) and \(K_{D_W(m)}(\pm e_\mu) = -\frac{1}{2}(\mathbf{1}_4 \mp \gamma_\mu)\) (with \(M(\pm e_\mu) = 1\)), so \(\mathcal{L}_V(K_{D_W(m)}) = D_W(m; V)\) reproduces [N15] Section 1.3 verbatim.

**Theorem 3.1 (Structural, reality, and curvature properties of \(D_{\mu,z}(V)\)).** Fix \(z \in [1/2, 2]\) and \(|\mu| \le 2^{-16}\). For every compact \(\mathrm{SU}(2)\) link configuration \(V\) on \(\Lambda_n\) and every thermal seam slice \(\tau_c\):

1. *Free and flat-holonomy inclusion:* At \(V = \mathbf{1}\) (with seam \(\tau_c = n_0 - 1\) and \(0 \le X_0, Y_0 \le n_0 - 1\)), \(W_{\mathbf{1}}(X; Y - X + n\ell) = (-1)^{\ell_0}\mathbf{1}_3\). On every thermal Fourier mode \(\psi_p(X) = \mathrm{e}^{+\mathrm{i}p\cdot X} v\) (\(p_0 \in \frac{2\pi}{n_0}(\mathbb{Z} + \frac{1}{2})\), \(p_i \in \frac{2\pi}{n_i}\mathbb{Z}\) as in [N15] Proposition (Q6')), \((D_{\mu,z}(\mathbf{1})\psi_p)(X) = \mathrm{e}^{\mathrm{i}p\cdot X}\bigl(\sum_{r\in\mathbb{Z}^4}\mathrm{e}^{+\mathrm{i}p\cdot r} K_{\mu,z}(r)\bigr)v = \mathrm{e}^{\mathrm{i}p\cdot X}(\mathbf{1}_3\otimes D_{\mu,z}(p))v\), matching [W4] and [Bridge] Eq. (22) identically. On any flat periodic \(\mathrm{SU}(2)\) connection \(V_{\mathrm{flat}}\), simultaneous diagonalization of commuting cycle holonomies identifies \(D_{\mu,z}(V_{\mathrm{flat}})\) with the holonomy-shifted free family.
2. *Exact \(\mathrm{SU}(2)\) gauge covariance and thermal hypercubic covariance:* For every gauge transformation \(g : \Lambda_n \to \mathrm{SU}(2)\) (\(V_{X,\nu}^g = g_X V_{X,\nu} g_{X+e_\nu}^{-1}\)),
   \[
   D_{\mu,z}(V^g) = \operatorname{Ad}(g)\,D_{\mu,z}(V)\,\operatorname{Ad}(g)^{-1},
   \tag{15}
   \]
   changing \(\tau_c\) conjugates \(D_{\mu,z}(V)\) by the corresponding \(\mathbb{Z}_2\) slab gauge sign, and \(D_{\mu,z}(V)\) is equivariant under the full 96-element spatial-cubic plus time-reflection spinor/coordinate group ([N15] (Q1.d)).
3. *Exact Majorana skew-symmetry and quaternionic reality:* On every curved link configuration \(V\),
   \[
   \bigl(C_c D_{\mu,z}(V)\bigr)^{\mathsf T} = -C_c D_{\mu,z}(V),
   \]
   and for real \(\mu \in [-2^{-16}, 2^{-16}]\),
   \[
   (\mathbf{1}_{\Lambda_n}\otimes\mathbf{1}_3\otimes B)\,D_{\mu,z}(V)\,(\mathbf{1}_{\Lambda_n}\otimes\mathbf{1}_3\otimes B)^{-1} = \overline{D_{\mu,z}(V)}.
   \tag{16}
   \]
4. *All-compact exponential locality, compatible-frame Lipschitz bound, and gauge-invariant path spread:* For every \(0 \le \alpha < 2^{-24}\),
   \[
   \|D_{\mu,z}(V)\|_{\mathrm{op},\alpha} \le 3\,S(2^{-24} - \alpha),
   \qquad
   S(\beta) := \sum_{r\in\mathbb{Z}^4}\mathrm{e}^{-\beta|r|_1} = \left(\frac{1 + \mathrm{e}^{-\beta}}{1 - \mathrm{e}^{-\beta}}\right)^4.
   \tag{17}
   \]
   If each oriented adjoint link satisfies \(\|\widetilde{V}_e - \widetilde{V}_{\mathrm{flat},e}\| \le \epsilon_V\) in a common gauge frame, then for every \(0 \le \alpha < 2^{-24}\),
   \[
   \|D_{\mu,z}(V) - D_{\mu,z}(V_{\mathrm{flat}})\|_{\mathrm{op},\alpha}
   \le 3\,M_1(2^{-24} - \alpha)\,\epsilon_V,
   \qquad
   M_1(\beta) := \sum_{r\in\mathbb{Z}^4}|r|_1\mathrm{e}^{-\beta|r|_1}
   = \frac{8\mathrm{e}^{-\beta}(1+\mathrm{e}^{-\beta})^3}{(1-\mathrm{e}^{-\beta})^5}.
   \tag{18}
   \]
   On any curved field \(V\) with elementary plaquette chord \(\delta_{\mathrm{plaq}}(V) := \max_\square \|\operatorname{Ad}(V_\square) - \mathbf{1}_3\|\), any two shortest paths \(\wp, \wp' \in \mathcal{P}(r)\) satisfy the frame-free bound
   \[
   \|\widetilde{V}(X;\wp) - \widetilde{V}(X;\wp')\| \le \sum_{0\le\mu<\nu\le 3}|r_\mu|\,|r_\nu|\,\delta_{\mathrm{plaq}}(V) \le \frac{3}{8}|r|_1^2\,\delta_{\mathrm{plaq}}(V).
   \tag{19}
   \]

*Proof.* Items (1) and (2) follow from \(\mathrm{e}^{\mathrm{i}p\cdot(Y + n\ell)} = (-1)^{\ell_0}\mathrm{e}^{\mathrm{i}p\cdot Y}\), \(\widetilde{V}^g(X;\wp) = \operatorname{Ad}(g_X)\widetilde{V}(X;\wp)\operatorname{Ad}(g_{X+r})^{-1}\), and bijection of \(\mathcal{P}(r)\) under signed spatial permutations and time reversal.

For Item (3), write \(D_{\mu,z}(p) = S_{\mu,z}(p)\mathbf{1}_4 + \mathrm{i}\sum_{\nu=0}^3 V_{\mu,z;\nu}(p)\gamma_\nu\) with \(S_{\mu,z}(-p) = S_{\mu,z}(p)\) and \(V_{\mu,z;\nu}(-p) = -V_{\mu,z;\nu}(p)\). Substituting \(\mathrm{e}^{-\mathrm{i}p\cdot r} = \cos(p\cdot r) - \mathrm{i}\sin(p\cdot r)\) into (8a) gives \(K_{\mu,z}(r) = S_{\mu,z;r}\mathbf{1}_4 + \sum_{\nu=0}^3 A_{\mu,z;\nu;r}\gamma_\nu\) where \(S_{\mu,z;-r} = S_{\mu,z;r}\) and \(A_{\mu,z;\nu;r} = -A_{\mu,z;\nu;-r} = +(2\pi)^{-4}\int_{[-\pi,\pi]^4}\sin(p\cdot r)V_{\mu,z;\nu}(p)\,\mathrm{d}^4 p\). Since \(C^{\mathsf T} = -C\) and \((C\gamma_\nu)^{\mathsf T} = +C\gamma_\nu\), \((C K_{\mu,z}(r))^{\mathsf T} = -C K_{\mu,z}(-r)\). Reversing paths \(\wp \mapsto \wp^{-1}\) maps \(\mathcal{P}(r) \to \mathcal{P}(-r)\) bijectively with \(W_V(X;r)^{\mathsf T} = W_V(X+r;-r)\), proving \((C_c D_{\mu,z}(V))^{\mathsf T} = -C_c D_{\mu,z}(V)\). For real \(\mu \in [-2^{-16}, 2^{-16}]\) and real \(p\), \(S_{\mu,z}(p), V_{\mu,z;\nu}(p) \in \mathbb{R}\), hence \(S_{\mu,z;r}, A_{\mu,z;\nu;r} \in \mathbb{R}\); since \(\overline{\gamma_\nu} = B\gamma_\nu B^{-1}\) and \(W_V(X;r)\) is real, (16) holds.

For Item (4), (17) and (18) follow from \(\|W_V(X;r)\| \le 1\) and telescoping ([C03] Eq. (17)). Labelling identical axis letters in left-to-right order in any two multiset words \(\wp, \wp' \in \mathcal{P}(r)\) gives a permutation in \(\mathfrak{S}_{|r|_1}\) with zero inversions between identical letters, so bubble-sort connects \(\wp\) to \(\wp'\) in at most \(\sum_{\mu<\nu}|r_\mu||r_\nu| = \frac{1}{2}(|r|_1^2 - \sum_{\mu=0}^3 r_\mu^2) \le \frac{3}{8}|r|_1^2\) adjacent orthogonal swaps; parallel temporal edges of an elementary square carry identical seam signs \(s_0\), proving (19). \(\square\)

---

## 4. Exact mass/kinetic extraction and weighted contraction of the complete irrelevant bilinear

Let \(D^{\mathrm{flat}}(p) = \sum_{r\in\mathbb{Z}^4}\mathrm{e}^{+\mathrm{i}p\cdot r} K^{\mathrm{flat}}(r)\) be any translation-covariant spinor symbol satisfying \(D^{\mathrm{flat}}(0) = m_{\mathrm{lat}}\mathbf{1}_4\) and \(\partial_{p_\nu} D^{\mathrm{flat}}(0) = z_{\mathrm{lat}}\,\mathrm{i}\gamma_\nu\) with real \(m_{\mathrm{lat}} \in (-2, 2)\) and \(z_{\mathrm{lat}} > 0\).

**Proposition 4.1 (Exact zero-momentum extraction bijection and \(j\)-substep RG map).** The unique continuum parameters \((\mu, z) \in \mathbb{R}\times(0,\infty)\) with \(1 + z\mu/2 > 0\) for which \(D_{\mu,z}(0) = m_{\mathrm{lat}}\mathbf{1}_4\) and \(\partial_{p_\nu} D_{\mu,z}(0) = z_{\mathrm{lat}}\,\mathrm{i}\gamma_\nu\) (\(\nu=0,1,2,3\)) are
\[
\boxed{
z = \frac{z_{\mathrm{lat}}}{(1 - m_{\mathrm{lat}}/2)^2},
\qquad
\mu = \frac{m_{\mathrm{lat}}(1 - m_{\mathrm{lat}}/2)}{z_{\mathrm{lat}}}.
}
\tag{20}
\]
Under this extraction, \(R^{\mathrm{flat}}(p) := D^{\mathrm{flat}}(p) - D_{\mu,z}(p)\) satisfies \(R^{\mathrm{flat}}(0) = 0\) and \(\partial_{p_\nu} R^{\mathrm{flat}}(0) = 0\) (\(\nu = 0,1,2,3\)). Under the \(j\)-fold ratio-\(3\) composition \(\mathcal{S}_3^{\circ j}(\,\cdot\,;\mathbf{1})\) (\(L = 3^j\), \(j \ge 1\)), \((\mu, z) \mapsto (3^j\mu, z)\), equivalently
\[
m_{\mathrm{lat}}' = \frac{3^j m_{\mathrm{lat}}}{1 + (3^j - 1)m_{\mathrm{lat}}/2},
\qquad
z_{\mathrm{lat}}' = \frac{z_{\mathrm{lat}}}{\bigl[1 + (3^j - 1)m_{\mathrm{lat}}/2\bigr]^2}.
\tag{21}
\]

*Proof.* By [W4] Eq. (8) at \(a = 1\), \(D_{\mu,z}(0) = \frac{z\mu}{1 + z\mu/2}\mathbf{1}_4\) and \(\partial_{p_\nu} D_{\mu,z}(0) = \frac{z}{(1 + z\mu/2)^2}\mathrm{i}\gamma_\nu\). Because \(x \mapsto \frac{x}{1+x/2} = 2 - \frac{4}{2+x}\) maps \((-2,\infty)\) bijectively onto \((-\infty,2)\), solving gives \(z\mu = \frac{m_{\mathrm{lat}}}{1 - m_{\mathrm{lat}}/2}\) and (20). Under \(\mathcal{S}_3^{\circ j}(\,\cdot\,;\mathbf{1})\), [W4] Eq. (7) maps \(D_{\mu,z} \mapsto D_{3^j\mu,z}\), yielding (21) in agreement with [W4] Eqs. (9)–(10). \(\square\)

**Theorem 4.1 (Uniform signed-mass spatial contraction of the complete irrelevant bilinear).** Let \(L = 3^j\) (\(j \ge 1\)), \(\alpha_{\mathrm{in}} \in (0, 2^{-24}]\), \(z \in [1/2, 2]\), and real \(\mu\) satisfy \(|L\mu| \le 2^{-16}\). Suppose \(D^{\mathrm{flat}}(p) = D_{\mu,z}(p) + R^{\mathrm{flat}}(p)\) has matched zero-momentum parameters (\(R^{\mathrm{flat}}(0) = 0\), \(\partial_{p_\nu} R^{\mathrm{flat}}(0) = 0\)) with \(\mathbb{Z}^4\) kernel \(K_{R^{\mathrm{flat}}}\) obeying
\[
\alpha_{\mathrm{in}}^{-2}\,\|K_{R^{\mathrm{flat}}}\|_{\mathrm{op},\alpha_{\mathrm{in}},\mathbb{Z}^4} \le \frac{1}{144}.
\tag{22}
\]
Then:

1. *Real-torus \(3^{-j}\) contraction:* Across all real momenta \(p \in [-\pi,\pi]^4\) and both signs of \(\mu\), every intermediate ratio-\(3\) fluctuation inverse exists and
   \[
   \sup_{p\in[-\pi,\pi]^4} \left\|\mathcal{S}_3^{\circ j}(D^{\mathrm{flat}};\,\mathbf{1})(p) - D_{3^j\mu,z}(p)\right\|
   \le \frac{778}{3^j}\,\alpha_{\mathrm{in}}^{-2}\,\|K_{R^{\mathrm{flat}}}\|_{\mathrm{op},\alpha_{\mathrm{in}},\mathbb{Z}^4}.
   \tag{23}
   \]
2. *Exponential spatial \(3^{-j/2}\) contraction:* If \(\|\mathcal{S}_3^{\circ j}(D^{\mathrm{flat}};\,\mathbf{1})(p)\| \le M_{\mathrm{strip}}\) on \(\max_\nu |\operatorname{Im} p_\nu| \le \alpha_{\mathrm{strip}}\) (\(0 < \alpha_{\mathrm{strip}} \le 2^{-24}\)), then for every \(0 < \alpha_{\mathrm{out}} \le \alpha_{\mathrm{strip}}/4\), the lifted thermal operators \(\mathcal{L}_{\mathbf{1}}(\,\cdot\,)\) on \(\Lambda_n\) satisfy
   \[
   \boxed{
   \left\|\mathcal{L}_{\mathbf{1}}\!\left(K_{\mathcal{S}_3^{\circ j}(D^{\mathrm{flat}};\,\mathbf{1})}\right) - D_{3^j\mu,z}(\mathbf{1})\right\|_{\mathrm{op},\alpha_{\mathrm{out}}}
   \le S\!\left(\frac{\alpha_{\mathrm{strip}}}{2} - \alpha_{\mathrm{out}}\right)
   \sqrt{\frac{778\,(M_{\mathrm{strip}} + 3)}{3^j}\,\alpha_{\mathrm{in}}^{-2}\,\|K_{R^{\mathrm{flat}}}\|_{\mathrm{op},\alpha_{\mathrm{in}},\mathbb{Z}^4}},
   }
   \tag{24}
   \]
   and the complete Majorana bilinear remainder satisfies (3) with \(48 h^2\) times the right-hand side of (24).
3. *Unconditional initial massive Wilson orbit (\(j \ge 1\)):* For the bare Wilson symbol \(D_W(m_0; p)\) with real \(|m_0| \le 3^{-j}\cdot 2^{-18}\) (either sign of \(m_0\)), its matched parameters \((\mu_0(m_0), z_0(m_0))\) from (20) satisfy \(|3^j\mu_0(m_0)| \le 2^{-17}\), \(z_0(m_0) \in [1/2, 2]\). Without imposing (22) at \(j = 0\), the \(j\)-fold ratio-\(3\) Schur output \(D_{k-j}(m_0; p) := \mathcal{S}_3^{\circ j}(D_W(m_0);\mathbf{1})(p)\) is holomorphic on \(\mathcal{T}_{2^{-24}}\) with \(\|D_{k-j}(m_0; p)\| \le \frac{33}{8} < 5\) and obeys
   \[
   \left\|\mathcal{L}_{\mathbf{1}}\bigl(K_{D_{k-j}(m_0)}\bigr) - D_{3^j\mu_0(m_0),\,z_0(m_0)}(\mathbf{1})\right\|_{\mathrm{op},2^{-26}}
   \le \bigl(15\cdot 3^{-j/2} + 2^{21}\,3^j|m_0|\bigr)\,S(2^{-26}),
   \tag{25}
   \]
   retaining the entire Wilson axial defect of [W4] Eq. (28) without truncation.

*Proof.* For (1), since \(R^{\mathrm{flat}}(0) = 0\) and \(\partial_{q_\nu} R^{\mathrm{flat}}(0) = 0\), \(R^{\mathrm{flat}}(q) = \sum_{r\in\mathbb{Z}^4} (\mathrm{e}^{+\mathrm{i}q\cdot r} - 1 - \mathrm{i}q\cdot r) K_{R^{\mathrm{flat}}}(r)\). Using \(|\mathrm{e}^{\mathrm{i}\theta} - 1 - \mathrm{i}\theta| \le \frac{1}{2}\theta^2 \le \frac{1}{2}|q|_2^2|r|_1^2\) and \(\frac{1}{2}(\alpha_{\mathrm{in}}|r|_1)^2 \le \mathrm{e}^{\alpha_{\mathrm{in}}|r|_1}\) gives
\[
\|R^{\mathrm{flat}}(q)\| \le \alpha_{\mathrm{in}}^{-2}\,|q|_2^2\,\|K_{R^{\mathrm{flat}}}\|_{\mathrm{op},\alpha_{\mathrm{in}},\mathbb{Z}^4}
\qquad \forall q \in [-\pi,\pi]^4.
\tag{26}
\]
For real \(q \in [-\pi,\pi]^4\setminus\{0\}\) and real \(\mu\), \(|q + 2\pi n|_2 \ge |q|_2\) and \(\mu^2 + |q + 2\pi n|_2^2 \ge |q|_2^2\), so with \(1/z \le 2\) and \(|q|_2 \le 2\pi\),
\[
\|D_{\mu,z}(q)^{-1}\| \le \frac{1}{2} + \frac{2}{\sqrt{\mu^2 + |q|_2^2}} \le \frac{\pi + 2}{|q|_2} < \frac{6}{|q|_2}.
\tag{27}
\]
Under (22), \(\|D_{\mu,z}(q)^{-1} R^{\mathrm{flat}}(q)\| \le 6|q|_2 \alpha_{\mathrm{in}}^{-2}\|K_{R^{\mathrm{flat}}}\|_{\mathrm{op},\alpha_{\mathrm{in}},\mathbb{Z}^4} \le \frac{12\pi}{144} < \frac{1}{3}\), so \(\|[\mathbf{1}_4 + D_{\mu,z}(q)^{-1} R^{\mathrm{flat}}(q)]^{-1}\| \le 3/2\) and \(\|D^{\mathrm{flat}}(q)^{-1} - D_{\mu,z}(q)^{-1}\| \le 54\alpha_{\mathrm{in}}^{-2}\|K_{R^{\mathrm{flat}}}\|_{\mathrm{op},\alpha_{\mathrm{in}},\mathbb{Z}^4} \le 3/8\). At each intermediate step \(1 \le s \le j\) with \(D^{(s-1)} := \mathcal{S}_3^{\circ(s-1)}(D^{\mathrm{flat}};\mathbf{1})\), iterating [W4] Eq. (13) cancels the \(\frac{1 - 3^{-s}}{2}\) contacts identically and gives \(\Delta_{\mathrm{cov},3^s} := \sup_{p\ne 0}\|\mathcal{S}_3^{\circ s}(D^{\mathrm{flat}};\mathbf{1})(p)^{-1} - D_{3^s\mu,z}(p)^{-1}\| \le 3^{-s}\cdot 54\alpha_{\mathrm{in}}^{-2}\|K_{R^{\mathrm{flat}}}\|_{\mathrm{op},\alpha_{\mathrm{in}},\mathbb{Z}^4} \le 1/8\). Since \(|3^s\mu| \le |3^j\mu| \le 2^{-16}\), Theorem 2.1 gives \(\|D_{3^s\mu,z}(p)\| \le 3\), so \(\|\mathcal{S}_3^{\circ s}(D^{\mathrm{flat}};\mathbf{1})(p)\| \le 3/(1 - 3/8) = 24/5\) and \(\|\mathcal{S}_3^{\circ s}(D^{\mathrm{flat}};\mathbf{1})(p) - D_{3^s\mu,z}(p)\| \le 3\cdot\frac{24}{5}\,\Delta_{\mathrm{cov},3^s} = \frac{3888}{5\cdot 3^s}\alpha_{\mathrm{in}}^{-2}\|K_{R^{\mathrm{flat}}}\|_{\mathrm{op},\alpha_{\mathrm{in}},\mathbb{Z}^4} < \frac{778}{3^s}\alpha_{\mathrm{in}}^{-2}\|K_{R^{\mathrm{flat}}}\|_{\mathrm{op},\alpha_{\mathrm{in}},\mathbb{Z}^4}\). Moreover, every intermediate \(3^4\)-alias fluctuation matrix \(\operatorname{diag}_\ell D^{(s-1)}(q_\ell) + u u^{\mathsf T}\) (\(q_\ell = (p+2\pi\ell)/3\)) is invertible at **every** \(p \in [-\pi,\pi]^4\): for \(p \ne 0\), all \(81\) fine aliases \(q_\ell \ne 0\) have \(D^{(s-1)}(q_\ell)\) invertible (\(\Delta_{\mathrm{cov},3^{s-1}} \le 3/8\), \(\|D_{3^{s-1}\mu,z}(q_\ell)\| \le 3\)) and Sylvester's determinant identity gives \(\det\bigl(\operatorname{diag}_\ell D^{(s-1)}(q_\ell) + u u^{\mathsf T}\bigr) = \det\bigl(\mathbf{1}_4 + \sum_\ell u_3(q_\ell)^2 D^{(s-1)}(q_\ell)^{-1}\bigr)\prod_\ell \det D^{(s-1)}(q_\ell) = \det\bigl(3\,\mathcal{S}_3^{\circ s}(D^{\mathrm{flat}};\mathbf{1})(p)^{-1}\bigr)\prod_\ell \det D^{(s-1)}(q_\ell) \ne 0\); at \(p = 0\), \(u_3(2\pi\ell/3) = \delta_{\ell,0}\) block-diagonalizes the fluctuation matrix into invertible \(D^{(s-1)}(0) + \mathbf{1}_4 = D_{3^{s-1}\mu,z}(0) + \mathbf{1}_4\) (\(\|D_{3^{s-1}\mu,z}(0)\| < 1\)) and invertible \(D^{(s-1)}(2\pi\ell/3)\) (\(\ell \ne 0\)). This proves (23) unconditionally at \(s = j\).

For (2), contour shifting in (8a) to \(\operatorname{Im} p_\nu = -\alpha_{\mathrm{strip}}\operatorname{sgn}(r_\nu)\) bounds the \(\mathbb{Z}^4\) difference kernel \(\delta(r)\) by \(\min\{(M_{\mathrm{strip}}+3)\mathrm{e}^{-\alpha_{\mathrm{strip}}|r|_1},\, \frac{778}{3^j}\alpha_{\mathrm{in}}^{-2}\|K_{R^{\mathrm{flat}}}\|\} \le \sqrt{\frac{778(M_{\mathrm{strip}}+3)}{3^j}\alpha_{\mathrm{in}}^{-2}\|K_{R^{\mathrm{flat}}}\|}\,\mathrm{e}^{-(\alpha_{\mathrm{strip}}/2)|r|_1}\); summing against \(\mathrm{e}^{\alpha_{\mathrm{out}}|r|_1}\) proves (24).

For (3), at \(m_0 = 0\), [Bridge] Eq. (4) has contact \((1 - 3^{-j})/2\) matching \(\mathcal{S}_3^{\circ j}(D_W(0);\mathbf{1})\) identically, and [Bridge] Eq. (23) (noting \(K(r)\) at forward shift \(r = Y - X\) equals [Bridge]'s \(D(-r)\) at \(X - Y\), with identical \(\ell^1\)-weighted sums) proves the \(15\cdot 3^{-j/2}S(2^{-26})\) bound. For complex \(|\zeta| \le 3^{-j}\cdot 2^{-17} = 2^{-17} L^{-1}\):
- In Region A (\(|p_\nu| \le 1/32\)), \(\|L D_W(\zeta; p/L)\| \le L|\zeta| + 65/496 \le 2^{-17} + 65/496 = 532511/4063232\), while each non-principal alias has \(\|D_W(\zeta; (p+2\pi\ell)/L)^{-1}\| \le (\frac{3}{L} - 2^{-17}L^{-1})^{-1} = \frac{2^{17}}{3\cdot 2^{17}-1} L\), keeping the square-bracket perturbation in [Bridge] Eq. (11) below \(\frac{1}{7} + \frac{532511}{4063232}\bigl(\frac{1}{2} + \frac{8}{7}\frac{2^{17}}{3\cdot 2^{17}-1}\bigr) < \frac{1}{3}\) and \(\|D_{k-j}(\zeta;p)\| < 1\).
- In Region B (\(\|\operatorname{Re} p\|_\infty \ge 1/64\), \(\|\operatorname{Im} p\|_\infty \le 2^{-24}\)), every real alias \(q_{\mathrm{re}} = (\operatorname{Re} p + 2\pi\ell)/L \in [-\pi,\pi]^4\) obeys \(\|D_W(0; q_{\mathrm{re}})^{-1}\| \le 32\pi L\), while \(\delta_W := \|D_W(\zeta; q_{\mathrm{re}} + \mathrm{i}\operatorname{Im} p/L) - D_W(0; q_{\mathrm{re}})\| \le \frac{1}{L}\bigl(2^{-17} + \frac{8\cdot 2^{-24}}{1 - 2^{-24}}\bigr)\). Thus \(\rho_W := \|D_W(0;q_{\mathrm{re}})^{-1}\|\delta_W \le 32\pi\bigl(2^{-17} + \frac{8\cdot 2^{-24}}{1 - 2^{-24}}\bigr) < \frac{1}{1000}\). Using the exact Neumann factor \((1 - \rho_W)^{-1} < \frac{1000}{999}\) together with [Bridge] Eq. (5) gives
  \[
  \left\|D_{k-j}(\zeta; p)^{-1} - D_{k-j}(0; \operatorname{Re} p)^{-1}\right\|
  \le 32\pi\bigl(\mathrm{e}^{4\cdot 2^{-24}} - 1\bigr) + \mathrm{e}^{4\cdot 2^{-24}}\frac{1000}{999}(32\pi)^2\left(2^{-17} + \frac{8\cdot 2^{-24}}{1 - 2^{-24}}\right) < \frac{1}{11}.
  \]
  Since \(\|D_{k-j}(0;\operatorname{Re} p)\| \le 3\) (\(j \ge 1\)), \(\|D_{k-j}(\zeta;p)\| \le \frac{3}{1 - 3/11} = \frac{33}{8} < 5\).
For \(|m_0| \le 3^{-j}\cdot 2^{-18}\), every point on \([0, m_0]\) lies at distance \(\ge 3^{-j}\cdot 2^{-18}\) from \(|\zeta| = 3^{-j}\cdot 2^{-17}\), so Cauchy's derivative estimate bounds \(\|K_{D_{k-j}(m_0)}(r) - K_{D_{k-j}(0)}(r)\| \le \frac{33}{8}\cdot 2^{18}\,3^j|m_0|\,\mathrm{e}^{-2^{-24}|r|_1} < 5\cdot 2^{18}\,3^j|m_0|\,\mathrm{e}^{-2^{-24}|r|_1}\). Meanwhile \(|3^j\mu_0(m_0)| = 3^j|m_0|(1 - m_0/2) \le \frac{3}{2}\,3^j|m_0| < 2^{-17}\) and \(|z_0(m_0) - 1| = |(1 - m_0/2)^{-2} - 1| \le 2|m_0|\), so combining (8b) on \(K_{3^j\mu_0,z_0} - K_{0,z_0}\) (\(\le \frac{9}{4}\cdot 2^{18}\,3^j|m_0|\,\mathrm{e}^{-2^{-24}|r|_1}\)) with (5) on \(K_{0,z_0} - K_{0,1}\) (\(\le 8|z_0 - 1|\mathrm{e}^{-2^{-24}|r|_1} \le 16\,3^j|m_0|\,\mathrm{e}^{-2^{-24}|r|_1}\)) gives \(\|K_{3^j\mu_0, z_0}(r) - K_{0,1}(r)\| \le 3\cdot 2^{18}\,3^j|m_0|\,\mathrm{e}^{-2^{-24}|r|_1}\). Adding \((5 + 3)\cdot 2^{18} = 2^{21}\) proves (25). \(\square\)

---

## 5. Curved Combes–Thomas Schur forcing and quantitative admission into Task 03

**Lemma 5.1 (Volume-independent Combes–Thomas bound for gapped curved fluctuations).** On \(\mathcal{H}_N\) (or on \(\ell^2(\mathbb{Z}^4;\mathbb{C}^3\otimes\mathbb{C}^4)\) with \(\operatorname{dist}_{1,\mathbb{Z}^4}(x,y) = |x - y|_1\)), let \(F\) satisfy \(\operatorname{Re} F \ge \frac{\gamma}{2}\mathbf{1}\) (\(\gamma > 0\)) and \(\|F\|_{\mathrm{op},\alpha_1} \le M_F < \infty\) (\(\alpha_1 > 0\)). Set
\[
\beta := \frac{\gamma\,\alpha_1}{\gamma + 4 M_F} \in (0, \alpha_1).
\tag{28}
\]
Then for every \(x, y\) and every \(0 \le \sigma < \beta\),
\[
\|F^{-1}(x,y)\| \le \frac{4}{\gamma}\,\mathrm{e}^{-\beta\operatorname{dist}_1(x,y)},
\qquad
\|F^{-1}\|_{\mathrm{op},\sigma} \le \frac{4}{\gamma}\,S(\beta - \sigma),
\tag{29}
\]
with constants completely independent of the torus periods \(N_\nu\).

*Proof.* Fix \(y\) and let \((M_{\beta,R}\psi)(x) := \mathrm{e}^{\beta\min(\operatorname{dist}_1(x,y),\,R)}\psi(x)\) (\(R > 0\); on finite \(\Lambda_N\) choose \(R > \operatorname{diam}_1(\Lambda_N)\)). For all \(t \in \mathbb{R}\) and \(0 < \beta < \alpha_1\), \(|\mathrm{e}^{\beta t} - 1| \le \mathrm{e}^{\beta|t|} - 1 \le \frac{\beta}{\alpha_1 - \beta}\mathrm{e}^{\alpha_1|t|}\). By \(|\min(\operatorname{dist}_1(x,y),R) - \min(\operatorname{dist}_1(z,y),R)| \le \operatorname{dist}_1(x,z)\), Schur's test gives \(\|M_{\beta,R} F M_{\beta,R}^{-1} - F\| \le \frac{\beta}{\alpha_1 - \beta} M_F = \frac{\gamma}{4}\), hence \(\operatorname{Re}(M_{\beta,R} F M_{\beta,R}^{-1}) \ge \frac{\gamma}{4}\mathbf{1}\) and \(\|M_{\beta,R} F^{-1} M_{\beta,R}^{-1}\| \le \frac{4}{\gamma}\); letting \(R \to \infty\) proves the pointwise bound in (29). Selecting minimal-\(\ell^1\)-norm representatives \(r^*(z) \in \mathbb{Z}^4\) of \(z - x \pmod N\) on \(\Lambda_N\) (or \(r^*(z) = z - x\) on \(\mathbb{Z}^4\)) bounds the row and column sums by \(S(\beta - \sigma)\). \(\square\)

**Lemma 5.2 (Coarse-to-fine exponential norm transfer for \(Q_L(U)\)).** For every odd \(L \ge 3\), every compact fine link field \(U\) on \(\Lambda_N\) (\(N_\nu = L n_\nu\); or \(U = \mathbf{1}\) mapping \(\ell^2((L\mathbb{Z})^4) \to \ell^2(\mathbb{Z}^4)\)), every operator \(G\), and every \(\sigma \ge 0\),
\[
\bigl\|Q_L(U)\,G\,Q_L(U)^{\mathsf T}\bigr\|_{\mathrm{op},\,L\sigma}
\le \mathrm{e}^{4(L-1)\sigma}\,\|G\|_{\mathrm{op},\sigma}.
\tag{30}
\]
If \(\|\widetilde{U}_e - \widetilde{U}_{\mathrm{flat},e}\| \le \epsilon_U\) on all fine links in a compatible frame, then for every \(\sigma \ge 0\),
\[
\|Q_L(U)^{\mathsf T} Q_L(U) - Q_L(U_{\mathrm{flat}})^{\mathsf T} Q_L(U_{\mathrm{flat}})\|_{\mathrm{op},\sigma}
\le 4(L - 1)\,\mathrm{e}^{4(L-1)\sigma}\,\epsilon_U,
\tag{31}
\]
and
\[
\bigl\|Q_L(U) G Q_L(U)^{\mathsf T} - Q_L(U_{\mathrm{flat}}) G Q_L(U_{\mathrm{flat}})^{\mathsf T}\bigr\|_{\mathrm{op},\,L\sigma}
\le 4(L - 1)\,\mathrm{e}^{4(L-1)\sigma}\,\|G\|_{\mathrm{op},\sigma}\,\epsilon_U.
\tag{32}
\]

*Proof.* Since \(L\operatorname{dist}_{1,\Lambda_n}(X,Y) \le \operatorname{dist}_{1,\Lambda_N}(x,y) + 4(L-1)\) for \(x \in B(X), y \in B(Y)\) (and identically on \(\mathbb{Z}^4\)), \(L^{-4}|B(X)| = 1\) and \(\bigsqcup_Y B(Y) = \Lambda_N\) yield (30) for row sums (and symmetrically \(L^{-4}|B(Y)| = 1\) for column sums). Path telescoping \(\|\Pi_U(X\leftarrow x) - \Pi_{U_{\mathrm{flat}}}(X\leftarrow x)\| \le 2(L-1)\epsilon_U\) yields (31) and (32). \(\square\)

We now assemble the curved weighted contraction across \(j\) sequential ratio-\(3\) substeps \(\mathbf{U} = (U^{(0)}, \dots, U^{(j-1)})\) ending at coarse links \(V\) (\(L = 3^j\), \(j \ge 1\); at \(j = 1\), \(\mathbf{U} = (U^{(0)})\) is a single ratio-\(3\) substep).

**Theorem 5.1 (Curved sequential ratio-\(3\) contraction and quantitative Task 03 admission).** Fix \(z \in [1/2, 2]\), real \(\mu\) with \(|3^j\mu| \le 2^{-16}\) (\(L = 3^j\), \(j \ge 1\)), fine decay rate \(\alpha_0 = 2^{-26}\), and let \((\mathbf{U}, V) = (U^{(0)}, \dots, U^{(j-1)}, V)\) and \((\mathbf{U}_{\mathrm{flat}}, V_{\mathrm{flat}})\) be a curved history and its compatible flat-holonomy history with oriented adjoint link errors \(\|\widetilde{U}_e^{(s)} - \widetilde{U}_{\mathrm{flat},e}^{(s)}\| \le \epsilon_s\) (\(0 \le s \le j-1\)) and \(\|\widetilde{V}_e - \widetilde{V}_{\mathrm{flat},e}\| \le \epsilon_V\). Write the initial curved input as
\[
D_{\mathrm{in}}(U^{(0)}) = D_{\mu,z}(U^{(0)}) + R_{\mathrm{tot}}(U^{(0)}),
\qquad
R_{\mathrm{tot}}(U^{(0)}) := R_{\mathrm{in}}(U^{(0)}) + \Delta_{\mathrm{in}}^{\mathrm{int}}(U^{(0)}),
\tag{33}
\]
where on the flat history \(R_{\mathrm{tot}}(U_{\mathrm{flat}}^{(0)}) = \mathcal{L}_{U_{\mathrm{flat}}^{(0)}}(K_{R_{\mathrm{tot}}^{\mathrm{flat}}})\) is the flat-holonomy lift of a translation-invariant \(\mathbb{Z}^4\) kernel whose **combined** zero-momentum mass and kinetic slope have been extracted into \((\mu, z)\) via Proposition 4.1 (\(R_{\mathrm{tot}}^{\mathrm{flat}}(0) = 0\), \(\partial_{p_\nu} R_{\mathrm{tot}}^{\mathrm{flat}}(0) = 0\)) and which satisfies (22): \(\alpha_0^{-2}\|K_{R_{\mathrm{tot}}^{\mathrm{flat}}}\|_{\mathrm{op},\alpha_0,\mathbb{Z}^4} \le \frac{1}{144}\). Let \(D^{(s)}(\mathbf{W}) := \mathcal{S}_3^{(s)}(D_{\mathrm{in}}(W^{(0)}); \mathbf{W})\) on \(\mathcal{H}_{3^{j-s} n}\) and \(D_{\mathbb{Z}^4}^{(s),\mathrm{flat}} := \mathcal{S}_3^{\circ s}(D_{\mu,z} + R_{\mathrm{tot}}^{\mathrm{flat}}; \mathbf{1})\) on \(\ell^2(\mathbb{Z}^4)\), and suppose all \(j\) ratio-\(3\) fluctuations on the curved torus \(\mathcal{H}_{3^{j-s} n}\) and on the continuous \(\mathbb{Z}^4\) flat symbol satisfy the Task 03 margin \(\gamma_{\mathrm{in}} > 0\):
\[
\operatorname{Re}\!\left[D^{(s)}(\mathbf{U}) + Q_3(U^{(s)})^{\mathsf T} Q_3(U^{(s)})\right] \ge \frac{\gamma_{\mathrm{in}}}{2}\mathbf{1}_{\mathcal{H}_{3^{j-s}n}},
\qquad
\operatorname{Re}\!\left[D_{\mathbb{Z}^4}^{(s),\mathrm{flat}} + Q_3(\mathbf{1})^{\mathsf T} Q_3(\mathbf{1})\right] \ge \frac{\gamma_{\mathrm{in}}}{2}\mathbf{1}_{\ell^2(\mathbb{Z}^4)}
\qquad (0 \le s \le j-1).
\tag{34}
\]
(Because every compatible flat holonomy \(\mathbf{U}_{\mathrm{flat}}\) on \(\Lambda_{3^{j-s}n}\) restricts coarse momenta to a holonomy-shifted finite subset of \([-\pi,\pi]^4\), the second inequality in (34) automatically implies \(\operatorname{Re}[D^{(s)}(\mathbf{U}_{\mathrm{flat}}) + Q_3(U_{\mathrm{flat}}^{(s)})^{\mathsf T} Q_3(U_{\mathrm{flat}}^{(s)})] \ge \frac{\gamma_{\mathrm{in}}}{2}\mathbf{1}_{\mathcal{H}_{3^{j-s}n}}\) at every torus size.) Define recursively the volume-independent sequence for \(s = 0, \dots, j-1\):
- \(M_{F,0} := 3 S(3\cdot 2^{-26}) + \max\bigl\{\|R_{\mathrm{tot}}(U^{(0)})\|_{\mathrm{op},\alpha_0},\, \|K_{R_{\mathrm{tot}}^{\mathrm{flat}}}\|_{\mathrm{op},\alpha_0,\mathbb{Z}^4}\bigr\} + \mathrm{e}^{8\alpha_0}\), and for \(1 \le s \le j-1\),
  \[
  M_{F,s} := 3 + \frac{12}{\gamma_{\mathrm{in}}}\,\mathrm{e}^{8\sigma_{s-1}} S(\sigma_{s-1}) + \mathrm{e}^{8\alpha_s};
  \]
- \(\beta_s := \frac{\gamma_{\mathrm{in}}\alpha_s}{\gamma_{\mathrm{in}} + 4 M_{F,s}}\), \(\sigma_s := \beta_s/2\), and \(\alpha_{s+1} := \min(2^{-26},\, 3\sigma_s)\).
Since torus periodization satisfies \(\|R_{\mathrm{tot}}(U_{\mathrm{flat}}^{(0)})\|_{\mathrm{op},\alpha_0} \le \|K_{R_{\mathrm{tot}}^{\mathrm{flat}}}\|_{\mathrm{op},\alpha_0,\mathbb{Z}^4}\), Lemma 5.1 and Lemma 5.2 with this single sequence \((M_{F,s}, \beta_s, \sigma_s, \alpha_s)\) simultaneously bound \(F_s(\mathbf{U})\), \(F_s(\mathbf{U}_{\mathrm{flat}})\) on \(\mathcal{H}_{3^{j-s}n}\), and \(F_s^{\mathrm{flat}}\) on \(\ell^2(\mathbb{Z}^4)\), yielding \(\|K_{\mathcal{S}_3^{\circ j}(D_{\mu,z}+R_{\mathrm{tot}}^{\mathrm{flat}};\mathbf{1})}\|_{\mathrm{op},\alpha_j,\mathbb{Z}^4} \le M_{\mathrm{strip}} := 3 + \frac{12}{\gamma_{\mathrm{in}}}\mathrm{e}^{8\sigma_{j-1}} S(\sigma_{j-1})\) and hence \(\|\mathcal{S}_3^{\circ j}(D_{\mu,z}+R_{\mathrm{tot}}^{\mathrm{flat}};\mathbf{1})(p)\| \le M_{\mathrm{strip}}\) across \(\max_\nu |\operatorname{Im} p_\nu| \le \alpha_{\mathrm{strip}} := \alpha_j\) (by \(|(\operatorname{Im} p)\cdot r| \le \|\operatorname{Im} p\|_\infty |r|_1\)). Set the output decay rate \(\alpha_{\mathrm{out}} := \alpha_j / 4 \le 2^{-28}\), and let \(\delta_{\mathrm{curv},0} := 3 M_1(3\cdot 2^{-26})\epsilon_0 + \|R_{\mathrm{tot}}(U^{(0)}) - R_{\mathrm{tot}}(U_{\mathrm{flat}}^{(0)})\|_{\mathrm{op},\sigma_0}\), propagating for \(0 \le s \le j-1\) via
\[
\delta_{\mathrm{curv},s+1} := 3\mathrm{e}^{8\sigma_s}\!\left[
\frac{32}{\gamma_{\mathrm{in}}} S(\sigma_s)\,\epsilon_s
+ \frac{16}{\gamma_{\mathrm{in}}^2} S(\sigma_s)^2\bigl(\delta_{\mathrm{curv},s} + 8\mathrm{e}^{8\sigma_s}\epsilon_s\bigr)
\right].
\tag{35a}
\]
Then for the complete output \(D_{\mathrm{out}}(\mathbf{U}, V) := D^{(j)}(\mathbf{U}) + \Delta_{\mathrm{out}}^{\mathrm{int}}(V)\) including the generated interaction quadratic \(\Delta_{\mathrm{out}}^{\mathrm{int}}(V)\) of [C03] Eq. (24):

1. *Curved weighted contraction and forcing bound:*
   \[
   \boxed{
   \begin{aligned}
   \bigl\|D_{\mathrm{out}}(\mathbf{U}, V) - D_{3^j\mu,z}(V)\bigr\|_{\mathrm{op},\alpha_{\mathrm{out}}}
   &\le S\!\left(\frac{\alpha_j}{4}\right)\sqrt{\frac{778\,(M_{\mathrm{strip}} + 3)}{3^j}\,\alpha_0^{-2}\,\|K_{R_{\mathrm{tot}}^{\mathrm{flat}}}\|_{\mathrm{op},\alpha_0,\mathbb{Z}^4}} \\
   &\quad + \delta_{\mathrm{curv},j}
   + 3\,M_1(2^{-24} - \alpha_{\mathrm{out}})\,\epsilon_V
   + \|\Delta_{\mathrm{out}}^{\mathrm{int}}(V)\|_{\mathrm{op},\alpha_{\mathrm{out}}}.
   \end{aligned}
   }
   \tag{35b}
   \]
2. *Direct feed into Task 03 next-step curved gap ([C03] Eq. (20) and Eq. (19)):* At the next odd block ratio \(L_{\mathrm{next}} \ge 3\) with free reference margin \(\gamma_{\mathrm{ref}}(3^j\mu, z; L_{\mathrm{next}}) := \frac{2}{(2+\pi)^2 L_{\mathrm{next}}^3(L_{\mathrm{next}}^2 - 1)}\) (for \(|3^j\mu| \le \frac{1}{256(2+\pi)^2 L_{\mathrm{next}}^3(L_{\mathrm{next}}^2 - 1)}\)):
   - *(Reference-centered [C03] Eq. (20)):* If the sum of the right-hand side of (35b), \(3 M_1(2^{-24})\epsilon_V\), and \(4(L_{\mathrm{next}} - 1)\epsilon_V\) is at most \(\frac{1}{2}\gamma_{\mathrm{ref}}(3^j\mu, z; L_{\mathrm{next}})\), then
     \[
     \operatorname{Re}\!\left[D_{\mathrm{out}}(\mathbf{U}, V) + Q_{L_{\mathrm{next}}}(V)^{\mathsf T} Q_{L_{\mathrm{next}}}(V)\right]
     \ge \frac{1}{2}\gamma_{\mathrm{ref}}(3^j\mu, z; L_{\mathrm{next}})\,\mathbf{1},
     \tag{36}
     \]
     establishing the curved fluctuation inverse bound \(2/\gamma_{\mathrm{ref}}\) and positive oriented Majorana Pfaffian homotopy at the next step (whenever \(C_c\Delta_{\mathrm{out}}^{\mathrm{int}}(V)\) retains skew-symmetry and quaternionic reality).
   - *(Literal Wilson-orbit-centered [C03] Eq. (19)):* Adding \(\|D_{3^j\mu,z}(V_{\mathrm{flat}}) - D_j(V_{\mathrm{flat}})\| \le \|D_{3^j\mu,z} - D_{0,z}\| + \|D_{0,z} - D_{0,1}\| + \|D_{0,1} - D_j(\mathbf{1})\| \le 512|3^j\mu| + 4|z - 1| + 25\cdot 3^{-j}\) (from [W4] Eq. (21), Eq. (5), and [Bridge] Eq. (19)) to the norm difference from \(D_{3^j\mu,z}(V_{\mathrm{flat}})\) directly implies [C03] Eq. (19) verbatim whenever that total plus \(4(L_{\mathrm{next}} - 1)\epsilon_V\) is at most \(\gamma_j / 2\).

*Proof.* Decompose
\[
\begin{aligned}
D_{\mathrm{out}}(\mathbf{U},V) - D_{3^j\mu,z}(V)
&= \bigl[D^{(j)}(\mathbf{U}) - D^{(j)}(\mathbf{U}_{\mathrm{flat}})\bigr]
+ \bigl[D^{(j)}(\mathbf{U}_{\mathrm{flat}}) - D_{3^j\mu,z}(V_{\mathrm{flat}})\bigr] \\
&\quad + \bigl[D_{3^j\mu,z}(V_{\mathrm{flat}}) - D_{3^j\mu,z}(V)\bigr]
+ \Delta_{\mathrm{out}}^{\mathrm{int}}(V).
\end{aligned}
\tag{37}
\]
At each ratio-\(3\) substep \(s = 0, \dots, j-1\), induction on \(s\) using Lemma 5.1 and Lemma 5.2 shows that \(F_s(\mathbf{U})\), \(F_s(\mathbf{U}_{\mathrm{flat}})\) on \(\mathcal{H}_{3^{j-s}n}\) and \(F_{s,\mathbb{Z}^4}^{\mathrm{flat}} := D_{\mathbb{Z}^4}^{(s),\mathrm{flat}} + Q_3(\mathbf{1})^{\mathsf T} Q_3(\mathbf{1})\) on \(\ell^2(\mathbb{Z}^4)\) all have \(\|\cdot\|_{\mathrm{op},\alpha_s} \le M_{F,s}\) and \(\operatorname{Re}(\,\cdot\,) \ge \frac{\gamma_{\mathrm{in}}}{2}\mathbf{1}\), so Lemma 5.1 gives \(\|F_s(\mathbf{W})^{-1}\|_{\mathrm{op},\sigma_s} \le \frac{4}{\gamma_{\mathrm{in}}} S(\sigma_s)\) for both \(\mathbf{W} \in \{\mathbf{U}, \mathbf{U}_{\mathrm{flat}}\}\) and \(\|(F_{s,\mathbb{Z}^4}^{\mathrm{flat}})^{-1}\|_{\mathrm{op},\sigma_s,\mathbb{Z}^4} \le \frac{4}{\gamma_{\mathrm{in}}} S(\sigma_s)\) (which via (1a) and (30) inductively establishes \(\|\cdot\|_{\mathrm{op},\alpha_{s+1}} \le 3 + \frac{12}{\gamma_{\mathrm{in}}}\mathrm{e}^{8\sigma_s} S(\sigma_s)\) at step \(s+1\)). Applying Lemma 5.2 at \(L_{\mathrm{sub}} = 3\) (\(4(L_{\mathrm{sub}}-1) = 8\), \(L_{\mathrm{sub}}\sigma_s = 3\sigma_s \ge \alpha_{s+1}\)) to [C03] Eqs. (21)–(23) gives \(\|D^{(s+1)}(\mathbf{U}) - D^{(s+1)}(\mathbf{U}_{\mathrm{flat}})\|_{\mathrm{op},\alpha_{s+1}} \le \delta_{\mathrm{curv},s+1}\) inductively, ending at \(\|D^{(j)}(\mathbf{U}) - D^{(j)}(\mathbf{U}_{\mathrm{flat}})\|_{\mathrm{op},\alpha_{\mathrm{out}}} \le \delta_{\mathrm{curv},j}\) (since \(\alpha_{\mathrm{out}} = \alpha_j/4 \le \alpha_j\)). On \(\ell^2(\mathbb{Z}^4)\), the \(s = j-1\) bound gives \(\|K_{\mathcal{S}_3^{\circ j}(D_{\mu,z}+R_{\mathrm{tot}}^{\mathrm{flat}};\mathbf{1})}\|_{\mathrm{op},\alpha_j,\mathbb{Z}^4} \le M_{\mathrm{strip}}\), hence strip holomorphy with supremum \(\le M_{\mathrm{strip}}\) on \(\max_\nu|\operatorname{Im} p_\nu| \le \alpha_j\); diagonalizing commuting flat holonomies on \(\mathbf{U}_{\mathrm{flat}}\) ([C03] Section 3) and applying Theorem 4.1(2) with \(\alpha_{\mathrm{strip}} = \alpha_j\) and \(\alpha_{\mathrm{out}} = \alpha_j/4\) (\(\frac{\alpha_{\mathrm{strip}}}{2} - \alpha_{\mathrm{out}} = \frac{\alpha_j}{4}\)) bounds the second term of (37). Equation (18) bounds the third term, proving (35b). Part (2) follows from [W4] Eqs. (19), (21), [C03] Eq. (13), and \(\|D_{0,z}(p) - D_{0,1}(p)\| \le 4|z - 1|\) on real \(p\) (since \(D_{0,1}(p)\) is normal with spectrum \(\lambda = (1/2 + \mathrm{i}\tau)^{-1}\), \(\tau \in \mathbb{R}\cup\{\infty\}\), giving \(\bigl|\frac{z\lambda}{1 + \frac{z-1}{2}\lambda} - \lambda\bigr| = |z - 1|\,\frac{|\tau|/\sqrt{1/4+\tau^2}}{\sqrt{z^2/4+\tau^2}} \le \frac{2}{z}|z - 1| \le 4|z - 1|\) for \(z \in [1/2, 2]\)). \(\square\)

---

## 6. Axial-defect preservation and explicit exclusions

1. **Full Wilson and curvature axial defects retained:** At \(\mu = 0\), \(D_{0,z}(\mathbf{1})\) satisfies \(D_{0,z}(\mathbf{1})\gamma_5 + \gamma_5 D_{0,z}(\mathbf{1}) = D_{0,z}(\mathbf{1})\gamma_5 D_{0,z}(\mathbf{1})\) for every \(z > 0\) ([W4] Eq. (26) at \(a = 1\)). On curved links \(V \ne \mathbf{1}\), \(D_{0,z}(V)\gamma_5 + \gamma_5 D_{0,z}(V) - D_{0,z}(V)\gamma_5 D_{0,z}(V)\) is strictly nonzero (`NC3` in `verify_covariant_reference.py`), and in \(D_{\mathrm{in}}(U^{(0)}) = D_{\mu,z}(U^{(0)}) + R_{\mathrm{tot}}(U^{(0)})\) the entire Wilson axial defect of [W4] Eq. (28) resides intact inside \(R_{\mathrm{tot}}(U^{(0)})\); neither defect is set to zero or discarded.
2. **Scope boundaries and excluded conclusions:**
   - Conditional compact gauge integration over \(\nu_V(\mathrm{d}U)\), large-field complement invoices, and `Regular`/`BudgetPoint` link-derivative jet bounds belong to `#138`, `#140`, `#142`, `#144`, and `#146`.
   - Zero-momentum parameter extraction Eq. (20) does **not** identify \(\mu = 0\) with the nonperturbative Ward-defined soft-gluino-mass root (`#150` / `B08`).
   - `new_lean_declarations = []`, `lean_build_run = false`; official canonical route scores remain unchanged (`score_change_requested = false`).

---

## 7. References to pinned repository sources

- **[ROUTE]** `cfdabc5d342474f46eaf425c24367afaa7c2d2e3:n1/research/october_recovery_20261125/ROUTE.md` (`afa5de471f474bf3beb66b2f3694ff5f44965bc6`).
- **[Catalog]** `b1ad828db63243a62941cc7416fe970710ffc654:n1/milestones/catalog.md` (`d2a6927ba4f102cfe3b3c1ca5ecd786b27b08886`).
- **[N15]** `17afe8b9a789252b287ff4faab11af546ad16052:n1/research/october_recovery_20261125/15_majorana_block.md` (`e1a695158d0d8dc34b9537e7fa439afc77c68f79`).
- **[W1]** `f01793f6d1f7635210d5a1b0de8629b5596e675c:n1/research/october_route_20261125/w1_body_soul/README.md` (`f39236ae0ceb8008c12fcfa7235fa62fb7f955bc`).
- **[W2]** `72cd7b4a952082f23555239bfa7ea9eef3b4bca4:n1/research/october_route_20261125/w2_fermion_block/CONTINUE.md` (`51cd48092ea766cddad28858a88f7f72e42d0ca7`).
- **[W4]** `6214ef4bd12e1bfae8d15e0c5611489f4ca7ee4f:n1/research/october_route_20261125/w4_fermion_rg_map/free/free_invariant_family.md` (`90f291c7c02118caeefe61dd9f6e2abd41f908fa`) and `w4_fermion_rg_map/README.md` (`14666fefff7d4610a3f7e19709aaf768a478c663`).
- **[Bridge]** `8014eea95b68db9e201be6f1b2e8929e86e68a15:n1/research/october_route_20261125/w5_soul_step/review/free_reference_bridge.md` (`96e4f88f2e2c52479e133e58e20f41558b168fe1`).
- **[C03]** `99659dfc3f2bd752fd64dc763bc05c4aa2155a59:n1/research/cliff40_20261126/03/admitted_curved_history.md` (`75ed57ac564ec4296b8d05c090e3c1bb965c16db`).
