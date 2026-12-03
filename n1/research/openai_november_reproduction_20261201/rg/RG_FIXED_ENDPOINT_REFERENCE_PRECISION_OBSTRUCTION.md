# Polynomial absolute precision is not relative Ward precision at fixed negative mass

At the fixed endpoint \(m=-1/2592\), the native cofactor reference comparison in the draft (endpoint reference entropy) gives \(\log(Z_\ast/Z_{\rm abs})\ge A_N\), with \(A_N\ge cN^{4-3/2^{34}}\) in its stated regime. \(Z\) is the original signed Wilson–Majorana partition and \(Z_\ast\) the auxiliary regular reference, so \(|Z|\le Z_{\rm abs}\). In the same original time and source units the [adjoint-insertion comparison](RG_ADJOINT_WARD_FINITE_WINDOW_SCOPE.md) bounds \(|\mathcal P|=N^2\beta^2|P/Z^2|\) and \(|\mathcal D|=N\beta^2|\widehat\delta/Z^2|\). Consequently
\[
 \frac{|P|}{Z_\ast^2}\le \frac{C e^{-2A_N}}{N^2\beta^2},\qquad
 \frac{|\widehat\delta|}{Z_\ast^2}\le \frac{C e^{-2A_N}}{N\beta^2}.
\]
An independent estimate of \(|Z|/Z_{\rm abs}\) may make those upper scales smaller. Even the largest signal allowed by these bounds is exponentially below a polynomial **absolute** error guarantee in regular-reference units. This explains why that error guarantee cannot by itself certify the normalized sign or ratio. It is not a lower bound on actual variance or sample cost, nor a proof that those native signed signals are nonzero.

The center-law agreement on \(m\ge-b/\beta\) is a shrinking-angle-strip statement and cannot cover the fixed negative endpoint eventually. A physical Wronskian margin for ordinary currents cannot replace the cross-source determinant \(\det(c,\tau)\) without controlling their angle. An actual signed determinant floor or an error envelope relative to a genuinely physical contrast remains necessary, as in the [finite-budget test](RG_NATIVE_FINITE_BUDGET_SIGN_AND_RATIO_TEST.md). No parameter regime certifying the prescribed fixed endpoint is produced.
