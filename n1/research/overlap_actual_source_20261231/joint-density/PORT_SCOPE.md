# Existing Schwartz kernel donor and cross-version probe

Source main checkpoint `81802336ff39a567901c59a19f42c37f84209a6f`,
`n1/research/schwartz_kernel_20261230/SchwartzKernel/Kernel.lean` git blob
`4bf1fd7f29a63c3d7ef93a761f1b1df3170438ab`; standalone manifest source commit
`3c4feb71da5bf2602d72e7b88a8bdaf0bd6319d8`, author Claude (Anthropic, Opus 5.6).
The original eleven general-analysis proof files were independently machine
checked in their original environment (PR #1833; see donor STANDALONE.md).
The donor manifest pins Lean **4.19.0**, mathlib project manifest git blob
`992fa4b3e9e3b4ee008c8173c3991546f34f9683`. The standalone wrapper itself says
its fresh full replay stopped earlier, and this packet does not claim another
complete donor replay.

The exact donor `SchwartzKernel.products_dense`, specialized to `Paper.Space`
(EuclideanSpace ℝ (Fin 4)), is the proposition `ProductDensity` here: for each
finite k the complex span of all genuine joint product functions with each
one-point Schwartz factor compactly supported is dense in joint Schwartz
space `Fin k → Paper.Space`. No half-support condition is in the donor, which
is why the new `HalfDensity` proof is needed. `SchwartzKernel.exists_kernel`
would construct a joint CLM from a complex multilinear source functional with
a uniform product-seminorm bound; it does not discharge such a physical bound.

Read-only feasibility probe against the cached owner Lean **4.32.0** project
(Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`): `Mathlib.olean`,
`Analysis/Distribution/SchwartzSpace/Fourier.olean`,
`Analysis/Fourier/FourierTransform.olean`, and `Analysis/Fourier/Inversion.olean`
were absent. The actual donor uses Fourier inversion and the Schwartz Fourier
CLM, so merely narrowing the umbrella import cannot compile the full graph.
We tested an exact donor Basic.lean copy locally with only its first import
narrowed to SchwartzSpace.Basic. It reached two concrete Lean-version API
errors: deprecated/changed `Seminorm.coeFnAddMonoidHom` (instance synthesis
failure), and renamed/changed `ContinuousMultilinearMap.compContinuousLinearMapL`
argument G. No donor proof module was built in 4.32.0, no heavy dependency
build was started (remaining disk 1.6 GB), and donor files are **not** part of
this packet. This confirms a port/rebuild step is needed, not that a full port
is impossible. The density statement is an explicit hypothesis, not an axiom
declaration, and the checked proofs only use it as a mathematical premise.
