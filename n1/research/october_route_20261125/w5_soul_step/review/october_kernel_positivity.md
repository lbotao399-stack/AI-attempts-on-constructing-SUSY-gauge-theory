# The actual October kernel supplies W1's finite-volume condition (K)

25 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, curved_scalar agent.
W5, Issue 119; Wilson–Majorana interface to C15/C17.
Canonical project input: 82be13a88f2fc0b8f30fa39f2201da0fc538b63f.
Route input: PR124 at 17afe8b9a789252b287ff4faab11af546ad16052.
W1 input: PR129 at f01793f6d1f7635210d5a1b0de8629b5596e675c.

This proves the finite-volume kernel hypothesis left as OPEN-3 in
[W1, Sections 4 and 7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f01793f6d1f7635210d5a1b0de8629b5596e675c/n1/research/october_route_20261125/w1_body_soul/README.md),
for the actual October kernel and its original branch hypothesis.
The quantitative constants below depend exponentially on the coarse
volume. They imply no conditional mixing or uniform source estimate.

## 1. Immutable source and hypotheses

All October source links below are at
yang-mills-group/YM, b379615f559643d30b49fb2e05e1efb83d755fc8,
under submissions/openai-20261028/submission/.
The three source files were retrieved independently through GitHub;
their Git blob hashes equal those of the local read-only source.

| Source | Declarations used | Git blob |
|---|---|---|
| [YM/RG/Patch.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Patch.lean) | KernelChoices, lines 37–45: the original penalty is strictly positive. | 1ba0ee683120d9355e9501b8139a31e8b8b752b8 |
| [YM/Gauge/MatrixGroup.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/MatrixGroup.lean) | price, chord_price, chord_le_two, price_range, lines 112–145. | 9db6c958d7502f354bb0562cec862ac6b7fd2364 |
| [YM/RG/Block.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Block.lean) | penaltyWeight, penaltyZ, noise, density, lines 52–73; likelihood_pos and chosen, lines 111–136; density_meas, density_bound, density_total, lines 170–202. | b5b53828c5fb3fe94e1a69a4b0a24625371290ad |

Retain the actual StepData \(S\), KernelChoices, every site and bond
tag, the normalized fine and coarse product Haar measures, and
the hypothesis \(S.\mathrm{patch.Branches}\ S.\mathrm{kernel}\ G\).
This is the same hypothesis used by the source's isKernel theorem.
Assume \(\beta\ge0\), as on the proposed positive-coupling trajectory.
No replacement kernel is introduced.

## 2. Strict positivity with explicit global bounds

The source's price_range is exactly
\[
                         0\le G.\mathrm{price}(v)\le2.
\]
Its original penaltyWeight and Haar normalizer therefore satisfy
\[
\begin{split}
 e^{-2\beta\,S.\mathrm{kernel.penalty}}
 &\le
 S.\mathrm{penaltyWeight}(\beta,v)\le1,\\
 e^{-2\beta\,S.\mathrm{kernel.penalty}}
 &\le S.\mathrm{penaltyZ}(\beta,G)\le1.
\end{split}
\tag{1}
\]
The second line integrates the first against probability Haar.
The normalizer is strictly positive; its independent formal proof
is penaltyZ_pos.

There are exactly \(4|\Lambda_{k-1}|\) coarse positive bonds in
the original four-dimensional product. The full noise definition
therefore gives, for every prediction and every coarse \(V\),
\[
\begin{split}
 &S.\mathrm{penaltyZ}(\beta,G)^{-4|\Lambda_{k-1}|}
       e^{-8\beta\,S.\mathrm{kernel.penalty}\,|\Lambda_{k-1}|}\\
 &\hspace{1cm}\le S.\mathrm{noise}(\beta,\mathrm{prediction},V)
 \le S.\mathrm{penaltyZ}(\beta,G)^{-4|\Lambda_{k-1}|}.
\end{split}
\tag{2}
\]
This includes all bonds, including winding bonds and repeated
occurrences at small periods.

The original likelihoods are nonnegative and sum to one by
likelihood_pos and chosen. Consequently density is a convex sum
of the entire noises in (2). In the route's notation \(K^{\rm g}\)
is that exact density, so
\[
\boxed{
 e^{-8\beta\,S.\mathrm{kernel.penalty}\,|\Lambda_{k-1}|}
 \le K^{\rm g}_\beta(U,V)
 \le e^{8\beta\,S.\mathrm{kernel.penalty}\,|\Lambda_{k-1}|}.
}
\tag{3}
\]
Every tag stays in this sum. No lower bound on an individual
tag probability is assumed.

The source proves joint measurability in density_meas and
normalization in density_total. Equation (3) additionally supplies
fine-field integrability and the missing strict marginal bound:
\[
\boxed{
 0<
 e^{-8\beta\,S.\mathrm{kernel.penalty}\,|\Lambda_{k-1}|}
 \le\int K^{\rm g}_\beta(U,V)\,dU
 \le e^{8\beta\,S.\mathrm{kernel.penalty}\,|\Lambda_{k-1}|}
 <\infty .
}
\tag{4}
\]
The fine Haar measure has mass one. The upper bound is independent
of \(V\), hence also bounds its supremum over \(V\).
Equations (3)–(4), together with the original coarse normalization,
give every clause of W1's condition (K) on this finite lattice.

## 3. What this does not supply

The conditional law in Proposition P is weighted by the actual
\(\rho_k(U)f_k(U)\), then divided by its full coarse marginal.
Strict positivity of the kernel or body does not bound the
truncated correlations of this conditional law. In particular:

- The constants in (3)–(4) contain the entire coarse volume.
  They cannot be used as volume-independent correlation or
  normalized-source constants.
- W1's local/global distinction remains: its Gaussian smallness
  estimate uses the global monomial norm; replacing it by a
  rooted local norm without a connected expansion loses a
  factor of the fine volume.
- Admission of \(\rho_k f_k\) to the actual October representation,
  the Grassmann-valued conditional cluster expansion, output
  source radii, the physical critical mass trajectory, and final
  Berezin normalization remain separate obligations.

This is a source-level mathematical derivation from the pinned
kernel definitions. No Lean build, physical integral, or new
finite simulation was run for this note. It changes no milestone,
criterion, task ownership, or score.
