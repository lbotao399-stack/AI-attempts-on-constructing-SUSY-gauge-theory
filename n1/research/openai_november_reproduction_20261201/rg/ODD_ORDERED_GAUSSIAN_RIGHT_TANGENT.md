# Right-relative derivative of an ordered coherent Gaussian word

For the actual elementary metric \(M=A^{-1/2}\) and pairing matrix \(C\), the normalized matrix \(\widetilde C=MCM^{\mathsf T}\) has tangent
\[
 d\widetilde C=(dM)CM^{\mathsf T}+M(dC)M^{\mathsf T}+MC(dM)^{\mathsf T}.
\]
The first metric margin at \(m=-1/2\) is the [native \(1/2\) bound](ODD_SPATIAL_METRIC_RELATIVE_GAUSSIAN_ASSEMBLY.md). Link variation gives finite-rank \(dA,dC\), but \(dM\) need not be finite rank. The resolvent formula nevertheless bounds its trace norm uniformly via that margin; the three pairing tangent terms are trace-class uniformly under bounded one-particle coefficients.

For an ordered finite product \(B=B_1\cdots B_q\), its exact right logarithmic tangent is
\[
(dB)B^{-1}=\sum_{j=1}^q
 \operatorname{Ad}_{B_1\cdots B_{j-1}}\big[(dB_j)B_j^{-1}\big].
\]
For \(B_j=\exp q(D_j)\) of canonical quadratic type, the local summand before prefixes is \(\int_0^1\operatorname{Ad}_{e^{s q(D_j)}} q(dD_j)\,ds\). Prefix conjugation acts on the Clifford generators by the ordered product of one-particle canonical maps. Their bounded norms and the trace norm ideal property pay it, not a volume-sized norm of the associated Fock matrices. Verified scalar determinant derivatives add their actual scalar terms. Thus an identified uniformly finite normalized Gaussian word under the native one-particle bounds is right-relatively analytic; no commuting factors or finite rank of metric square-root derivatives are needed. This is the appropriate condition for the [harmonic tail](ODD_ANALYTIC_PAIRED_FACTOR_HARMONIC_TAIL.md). The repository still does not identify all intervening normalized pairing factors and source contacts as that single uniformly bounded word, so no global AP collar claim follows.
