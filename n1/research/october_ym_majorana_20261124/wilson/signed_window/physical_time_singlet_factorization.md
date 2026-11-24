# Factorization of centered local Wilson sources at physical time separation

Human operator Li Botao. OpenAI Codex, Wilson-route researcher. Use the positive physical thermal transfer \(T\) of the original signed Wilson–Majorana integral on the cubic \(N^4\) torus. Take \(g_N^2=K/\log N\), fixed \(K>0\), and any real sequence of bare masses \(m_N\to0\). An insertion \(O\) is a fixed bounded-degree physical gluino singlet on one slice, with the original coherent map for all coincident rows and fixed finite original spatial paths. The same statement holds for a fixed canonical singlet covered by [the finite-offset transfer theorem](signed_multitime_gluino_singlets.md). Its transfer norm is bounded independently of \(N\). Write \(o\) for the expectation of this same insertion in the massless infinite free Wilson vacuum, including its original coincident contacts.

Let \(O_1,\ldots,O_j\) be any bounded physical transfer operators on the other marked slices. They may depend on \(N\), on all spatial links or on the entire canonical Fock space. Their product below denotes the original cyclic time-ordered insertion with all intervening transfer powers. If the two empty transfer gaps adjacent to \(O\) both have at least \(\epsilon N\) steps for fixed \(\epsilon>0\), then
$$
 \left|\left\langle (O-oI)\prod_t O_t\right\rangle_{m_N}\right|
       \le o(1)\prod_t\|O_t\|.                                     \tag{1}
$$
The error is uniform over these probes, their number, their locations subject to the gap condition, and spatial and temporal translations of \(O\). In particular every finite product of such microscopic singlets with distinct fixed physical insertion times tends to the product of their free one-point values. For one other bounded physical insertion, (1) holds whenever both intervening fine time lengths diverge, at any relative rate. Taking the supremum over a bounded function of all spatial links on that other slice gives the corresponding total-variation estimate for its source-weighted gauge marginal.

**Positive two-point input.** Let \(A=O-oI\), \(\rho=T^N/\operatorname{Tr}(T^N)\) and, for real \(0\le s\le N\), define
$$
 C_N(s)=\operatorname{Tr}\big(\rho^{1-s/N} A\rho^{s/N} A^*\big).
$$
Diagonalizing the positive trace-class thermal density expresses this scalar as a sum of positive exponentials in \(s\). Hölder's inequality for that sum implies log convexity, and \(C_N(s)\le\|A\|^2\). At a fixed integer \(r>0\), both \(C_N(r)\) and \(C_N(N-r)\) converge to the corresponding centered two-time free expectations by the two possible orderings in the finite-offset theorem. The adjoint of a coherent slice word is again a bounded physical word in that theorem: the canonical row powers are the same bounded real powers of the positive one-particle conjugation matrix, in reversed order. In the massless infinite Wilson vacuum both free expectations tend to zero as \(r\to\infty\). Indeed Wick-expand the two fixed finite products. Terms with no inter-slice contraction cancel by the precise centering. Each cross contraction is the pairing of square-summable free one-particle rows with the multiplier \(e^{-r E(p)}\) on the creating/annihilating subspaces. The energy \(E(p)\) of [the free Wilson transfer](three_gluino_transfer_spectrum.md) is positive except at the single momentum zero, which has zero Brillouin measure. Cauchy–Schwarz and dominated convergence give zero for each cross contraction. For a canonical singlet the same computation directly applies to its finite Wick polynomial.

For every \(s\in[r,N-r]\), log convexity therefore gives
$$
 0\le C_N(s)\le\max(C_N(r),C_N(N-r)).
$$
Take the upper limit at \(N\to\infty\) first and then \(r\to\infty\). Hence \(C_N(s_N)\to0\) for every sequence with \(\min(s_N,N-s_N)\to\infty\), including the exact thermal midpoint. This proof uses the signed physical normalization throughout via its positive thermal trace; it imposes no individual Pfaffian sign.

**An arbitrary remote word.** Let the two adjacent empty gaps have lengths \(a,b\), and let \(h=\min(a/N,b/N,1/4)\). The Schatten norm with exponent \(p\) is written \(\|\cdot\|_{S_p}\). Interpolating \(z\mapsto \rho^{z/4}A\rho^{z/4}\) between the operator norm on the imaginary line and the Hilbert–Schmidt norm on \(\operatorname{Re}z=1\) yields
$$
 \|\rho^h A\rho^h\|_{S_{1/(2h)}}\le
          \|A\|^{1-4h} C_N(N/2)^{2h}.                              \tag{2}
$$
At the far boundary the squared Hilbert–Schmidt norm equals \(\operatorname{Tr}(\rho^{1/2}A\rho^{1/2}A^*)\). Imaginary powers preserve these norms. Finite-rank spectral truncation followed by the Schatten limit justifies the interpolation also in the full gauge Hilbert space. The trivial case \(A=0\) is immediate. Each remaining empty stretch with fractional length \(v>0\) contributes \(\|\rho^v\|_{S_{1/v}}=1\). Their total fraction is \(1-2h\), making Schatten Hölder with (2) and the bounded external multipliers exact in its reciprocal exponents. If both gaps exceed \(\epsilon N\), the power \(2h\) is bounded away from zero. This proves (1). Successively subtracting each free mean in a fixed source family gives the product assertion, with the removed scalar insertions merging the neighboring empty gaps. No algebraic factorization of the original gauge measure occurs.

With just one other bounded physical operator \(B\), Hilbert–Schmidt Cauchy–Schwarz instead gives
$$
 \left|\operatorname{Tr}(\rho^{1-s/N}A\rho^{s/N}B)\right|
   \le C_N(s)^{1/2}\|B\|.
$$
Indeed the other squared factor is \(\operatorname{Tr}(\rho^{s/N}B\rho^{1-s/N}B^*)\le\|B\|^2\). This proves the divergent-gap claim even when \(s/N\) tends to an endpoint. Both estimates are uniform in spatial translations of the distinguished fixed word by translation invariance. They continue to hold for its sums over translates with uniformly bounded total absolute coefficients, by linearity.

The limit concerns the original bounded microscopic insertions separated by physical times. E.g. it applies to the complete original scalar or pseudoscalar singlet bilinear, retaining the full four-gluino exchange in a two-bilinear test. It also applies to the odd three-gluino invariant with \(o=0\). A cutoff-divergent multiplicative or additive renormalization of a local composite requires a rate and its counterterms; neither follows from (2). Thus this tested family does not exhaust D01 or D02.
