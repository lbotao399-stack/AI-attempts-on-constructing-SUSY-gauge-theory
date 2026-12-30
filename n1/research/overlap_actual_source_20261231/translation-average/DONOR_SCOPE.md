# Read-only donor assessment: extending product tests to joint tests

At observed main `81802336ff39a567901c59a19f42c37f84209a6f`, the existing
`n1/research/schwartz_kernel_20261230/SchwartzKernel/Kernel.lean` is blob
`4bf1fd7f29a63c3d7ef93a761f1b1df3170438ab`. The standalone package at that same
commit declares source commit `3c4feb71da5bf2602d72e7b88a8bdaf0bd6319d8`, Lean
4.19.0, and a pinned Lake graph in `n1/research/mass_gap_formal_20261227`.
Its `products_dense` and `exists_kernel` have been reviewed and machine-checked
in the **donor's original pinned environment**, not this project's 4.32.0
assembly. The standalone wrapper explicitly says its own fresh full replay
was stopped, so this note does not claim another fresh replay.

`products_dense` states totality of products of compact one-point test functions
in joint Schwartz tests in finitely many positions. `exists_kernel` extends
a bounded multilinear map with a bound by a product of Schwartz seminorms to a
continuous linear map on joint tests. Existing `product_wordEval_translate`
proves our test-side identification with canonical `Hierarchy` on those product
tests. Therefore, IF the same corrected physical hierarchy is supplied as a
continuous linear map agreeing on those product tests, and genuine microscopic
or limiting covariance of that product map is available, density would give
covariance on arbitrary joint tests by uniqueness of continuous extensions.
If only product coefficients are supplied, `exists_kernel` additionally needs
actual multilinearity and product-seminorm bounds. The latter have not been
bound to the physical corrected source and its common cutoff/volume limit
here. This is a future precise interface, not an asserted proof of joint
covariance. Reuse/port the existing donor once those inputs are available; do
not rewrite the general-analysis proof or infer the physical inputs from its
abstract theorem.
