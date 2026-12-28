# Scope review of rescaled displacement and radial estimates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. No H1 or lattice credit.**
I reviewed the `XuGap` changes from
`845593766a342a1a73bfe91ecac91a2071712003` through
[`c2a0760b7d4c6efe583cfe1f07c53209e627e3e9`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c2a0760b7d4c6efe583cfe1f07c53209e627e3e9),
tree `4159c33f3286e50fad9a1f95b5fbb848947231d8`,
`XuGap` subtree `0a9d072e52412e1f5d49a79dc9cfe8ddd16e9294`.
The first 18 additions landed at `17c85c5033b1089e9d37540e522d3ffac06b00d3`.
The final 22 complete the import chains of `InnerRadial` and `SpinFrame`.
I matched all 120 unique theorem reports across the 40 modules to
existing logs. Only `propext`, `Classical.choice` and `Quot.sound`
occurred. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 5–6 and Appendices C.1–C.2, TeX lines 922–1070 and 1742–1848,
SHA-256 `8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [ChartParity](XuGap/ChartParity.lean) | `ced281c1a4857fa6e5dc1d5e072d65f88f0ddb7f` |
| [ReferencePair](XuGap/ReferencePair.lean) | `603e836e680ada60d5965e297552d58dda1507ff` |
| [MeasuredMotion](XuGap/MeasuredMotion.lean) | `fda3018bedfe31819f47d1cb3196ba171db2be79` |
| [ActualEndpoint](XuGap/ActualEndpoint.lean) | `1f07bc42c0e2e55f85dfb829ad289d104a61b647` |
| [FiniteLeg](XuGap/FiniteLeg.lean) | `7b53d4101606cd0921a298703a820e8e87e9ec1d` |
| [SpinAdjoint](XuGap/SpinAdjoint.lean) | `473ad3f2b42235a3b3b2ff7958aeb2a9bcae5ae7` |
| [SpinFrame](XuGap/SpinFrame.lean) | `e7e6fe31fc4e876446aaa438920828bbd0f4be35` |
| [InnerRadial](XuGap/InnerRadial.lean) | `6186de7169c2de743fc7cb149bbd6a083d03597f` |
| [ActualRadial](XuGap/ActualRadial.lean) | `8f59baa04dc54119d9eb38ed210bc63d2156263f` |

## What follows

`HasParity` adds the physical grading of compact smears to `SingleParity`.
A mismatched label then forces all compact readings and point compressions
to vanish. The zero approximation handles that case. Both charge actions
reverse parity. Changing units reuses the same ordered polynomial products
term by term, so different transfer cutoffs give the same limit. The
polynomial degree and constant are uniform in units. The starting index
can depend on the units.

`measured_identity` applies the bounded transfer test to the integrated
identity. It retains the unit phases at $\pm w/2$, the common linear
gradient with frequency $i sE$, the charge of the sum of the unit and
radial terms, and the negative far endpoint. Centering, single-site
descent and unit matching remain inputs. The unit remainder still needs
a physical identification and estimate.

With low powers $2,5/2$ for the fluctuation and current, the terminal
rest frame gives $O(E^{9/2}s^{3/2})$. The extra power proves the strict
vacuum clause of `endpointW` at exponent $7/2$ for fixed positive $s$.
`LowLine.inner` also uses powers $5/2,3$ for velocity and primitive.
It obtains both odd variations with the graded sign and $\sqrt r$
charge normalization.

Coherence fixes matrix elements on finite-energy legs. Lorentz motion
preserves this union in both directions. Extending by zero elsewhere
serves the entry tests only and gives no global sesquilinearity.
The physical adjoint uses conjugate polarization. Unitarity and the
real boost factor transfer the left charge law to the right.
`SpinFrame.even` requires the tensor law and inner slices in both frames.
The boost can vary with shell energy. The reference polarization and,
at each fixed separation, reference field stay fixed.

Given `MovingSite`, `CapLift`, a normalized ray, admissible patch and
`EvenWeight` two, `radialM` gives $O(E^3\sqrt{s}/r)$ for $1<r\le E^{-1}$.
The log derivative converts $r^5$ to $r^4$. The timelike projection
remains at physical energy $E$. Strictness at each fixed $s,r$ and
the integrable majorant suffice for `RadialShell.integrate`.
The single-site powers, product tensor covariance, physical frame data,
full collision matching and common sector realization remain open.

Signed 2026-12-28 00:34 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
