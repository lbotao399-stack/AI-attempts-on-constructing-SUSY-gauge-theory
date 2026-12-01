# Cliff40 05: Covariant interacting Dirac reference and irrelevant bilinear contraction

- **Issue:** [#139](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/139). **Parent:** [#118](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/118); **umbrella:** [#134](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/134).
- **Route / frozen gate:** `wilson_majorana` / `C16` (feeding `C15` via `cliff40-03`).
- **Base on `main`:** `1393f147044ca7e3357b55e805cbdd4beca172c6` (incorporating declared baseline `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`).
- **Human operator:** Li Botao (`lbotao399-stack`).
- **AI author:** Google Antigravity (`Gemini`, main research agent).
- **Separate mathematical & scope review:** distinct internal AI review subagent (`independent_review.md`); labelled explicitly as an internal AI review, not external human refereeing or formal Lean verification.

## Proved bounded results

1. **Signed-mass complex-strip holomorphy and kernel decay (`covariant_dirac_reference.md`, Section 2, Theorem 2.1):**
   Across \(|\mu| \le 2^{-16}\), \(1/2 \le z \le 2\), and \(\max_\nu |\operatorname{Im} p_\nu| \le 2^{-24}\) (precision \(a = 1\)), \(D_{\mu,z}(p)\) satisfies \(D_{\mu,z}(p) = z D_{\mu,1}(p)[\mathbf{1}_4 + \frac{z-1}{2}D_{\mu,1}(p)]^{-1}\), is jointly holomorphic in \((\mu, p^\circ)\) with \(\|D_{\mu,z}(p)\| \le 3\), and its forward-shift Fourier coefficients \(K_{\mu,z}(r) = (2\pi)^{-4}\int_{[-\pi,\pi]^4}\mathrm{e}^{-\mathrm{i}p\cdot r}D_{\mu,z}(p)\,\mathrm{d}^4 p\) satisfy \(\|K_{\mu,z}(r)\| \le 3\mathrm{e}^{-2^{-24}|r|_1}\) and \(\|\partial_\mu K_{\mu,z}(r)\| \le 3\cdot 2^{17}\mathrm{e}^{-2^{-24}|r|_1}\) (\(|\mu| \le 2^{-17}\)).
2. **Gauge-covariant reference \(D_{\mu,z}(V)\) on curved thermal histories (`covariant_dirac_reference.md`, Section 3, Theorem 3.1):**
   Symmetric parallel transport \(W_V(X;r)\) over all shortest lattice paths \(\mathcal{P}(r)\) along forward shifts \(\psi(X + r \bmod n)\) with the literal antiperiodic temporal seam defines a local, \(\mathrm{SU}(2)\)-covariant operator \(D_{\mu,z}(V)\) on every compact link field \(V\) that restricts at \(V = \mathbf{1}\) (and on flat holonomies) to the complete invariant family on \(\mathrm{e}^{+\mathrm{i}p\cdot X}\) thermal modes, reproduces \(D_W(m; V)\) verbatim when applied to \(K_{D_W(m)}\), preserves the 96-element thermal hypercubic group, satisfies **exact Majorana skew-symmetry** \((C_c D_{\mu,z}(V))^{\mathsf T} = -C_c D_{\mu,z}(V)\) and **quaternionic reality** \((I\otimes B)D_{\mu,z}(V)(I\otimes B)^{-1} = \overline{D_{\mu,z}(V)}\), and obeys explicit compatible-frame Lipschitz and frame-free plaquette-spread bounds.
3. **Exact mass/kinetic extraction and weighted contraction of the complete irrelevant bilinear (`covariant_dirac_reference.md`, Section 4, Proposition 4.1 & Theorem 4.1):**
   Matching zero-momentum lattice coefficients \((m_{\mathrm{lat}}, z_{\mathrm{lat}})\) via \(z = z_{\mathrm{lat}}(1 - m_{\mathrm{lat}}/2)^{-2}\), \(\mu = m_{\mathrm{lat}}(1 - m_{\mathrm{lat}}/2)/z_{\mathrm{lat}}\) isolates the complete second-order-vanishing remainder \(R^{\mathrm{flat}} = D^{\mathrm{flat}} - D_{\mu,z}\) without discarding any higher-derivative or Wilson axial-defect channel. Under \(j\)-fold ratio-\(3\) composition \(\mathcal{S}_3^{\circ j}(\,\cdot\,;\mathbf{1})\) (\(L = 3^j\)), the complete remainder contracts by \(O(3^{-j})\) on the real torus and by \(O(3^{-j/2})\) in \(\|\cdot\|_{\mathrm{op},\alpha_{\mathrm{out}}}\) and \(\|\cdot\|_{h,\alpha_{\mathrm{out}}}\) across both signs of real \(\mu\) (including an unconditional initial massive Wilson orbit bridge at depth zero).
4. **Curved sequential ratio-\(3\) Combes–Thomas forcing and quantitative Task 03 admission (`covariant_dirac_reference.md`, Section 5, Theorem 5.1):**
   Combes–Thomas conjugation across \(j\) sequential curved ratio-\(3\) substeps \(\mathcal{S}_3^{(j)}\) bounds \(\|D_{\mathrm{out}}(\mathbf{U},V) - D_{3^j\mu,z}(V)\|_{\mathrm{op},\alpha_{\mathrm{out}}}\) uniformly in torus periods (including automatic strip-bound derivation from flat Combes–Thomas decay) with explicit link-error and interaction-quadratic forcing, directly supplying checkable sufficient conditions in the actual norm for `cliff40-03` Eq. (20) and Eq. (19) at the next scale.

## Files in this packet

| File | Purpose |
|---|---|
| [covariant_dirac_reference.md](covariant_dirac_reference.md) | Complete analytic proofs, constants, axial-defect preservation, and scope exclusions. |
| [verify_covariant_reference.py](verify_covariant_reference.py) | Exact rational (`Fraction`) and symbolic \(\mathbb{Q}(\mathrm{i})\) (`SymPy` / `DomainMatrix`) verifier, including four finite negative controls (`NC1`–`NC4`). |
| [exact_certificate.json](exact_certificate.json) | Deterministic executed verification certificate and SHA-256 / Git blob digests. |
| [source_registry.json](source_registry.json) | Immutable pinned input commit and Git blob registry (`new_lean_declarations = []`, `lean_build_run = false`). |
| [CONTINUE.md](CONTINUE.md) | Downstream interface to `#138`, `#140`, `#142`, `#144`, `#146`, and `#150`. |
| [independent_review.md](independent_review.md) | Separate mathematical and scope review by a distinct internal AI review subagent. |

## Reproducible execution

Run from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/05/verify_covariant_reference.py --check
```

Zero floating-point arithmetic is used. Finite checks verify Fourier kernel extraction against `[N15]`, \(147,456\) curved \(2^4\) \(\mathrm{SU}(2)\) thermal-torus matrix entries (`SU(2)` gauge covariance, Majorana skew-symmetry, quaternionic reality, seam-shift equivalence), \(6,561\) shortest-path swap bounds plus \(81\) exact multiset reversal diameters, rational strip/contraction margins, and four negative controls (`NC1` lexicographic path skew-symmetry failure, `NC2` flat-substitution gauge-covariance failure, `NC3` nonvanishing curved Ginsparg–Wilson and Wilson axial defects, `NC4` single-step \(\mathcal{S}_9\) vs composed \(\mathcal{S}_3^{\circ 2}\) contact mismatch).

## Excluded claims

No conditional compact gauge integration over \(\nu_V(\mathrm{d}U)\), no link-derivative `Regular`/`BudgetPoint` jet closure, no identification of \(\mu = 0\) with the interacting Ward soft-mass root, no Lean build, and no change to official canonical route scores (`score_change_requested = false`).
