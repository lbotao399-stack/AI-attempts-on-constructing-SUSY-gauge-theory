# Independent review of the weighted Wilson difference and localized pin

Issue #305, C14. Reviewed [the localized pin comparison](localized_pin_comparison.md), Git blob `ede1928ab73b6b5d34694ee23eb671a7af759677`, SHA-256 `5aca34ff853b6c681469d23e6a54e4133b96440b254ca4f47801e1048a4527c4`.

**Uniform weighted polynomial remainder.** Let $H,H'$ be the Hermitian Wilson kernels of the two admitted endpoints. Their spectra obey $1/2\le H^2,{H'}^2\le49$ in the operator order. Let $S$ be the union of the endpoint-site sets $S_j$ for the $k\ge1$ changed stencils, each of uniformly bounded size. The Wilson difference acts only between the spin-color fibers in $S$ and has rank at most $Ck$. For the scalar weight
$$
 W(x)=\sum_{j=1}^k e^{-2s d_N(x,S_j)}
$$
acting as the identity in spin and color times this scalar, $W(x)^{-1/2}\le e^{s d_N(x,S)}$. This estimate uses a single nearest set and thus carries no factor depending on $k$.

In the binomial Wilson sign series the term of order $n$ at either endpoint is the product of $H/7$, the scalar coefficient $\binom{2n}{n}4^{-n}\le1$, and $(1-H^2/49)^n$ (or their primed values). Its norm is at most $q^n$ for $q=97/98$. The difference of the two terms has norm at most $2q^n$. Its matrix kernel vanishes unless both endpoint sites lie at distance at most $2n+1$ from $S$: expand the polynomial in powers through degree $2n+1$, and in each difference of powers telescope one $H'-H$ with at most $2n$ remaining nearest-neighbor factors on its two sides. Thus *both* diagonal weights together increase the difference norm by at most $e^{2s(2n+1)}$. Taking $0<s<\frac14\log(98/97)$ makes the weighted tail after order $l$ have norm at most $C(qe^{4s})^{l+1}$. Its constant is independent of $N$ and $k$. Chirality commutes with the site weight, so inserting the overlap factor $\mathrm{chir}/2$ preserves the estimate. [Original Wilson sign series](local_charge_insertion.md)

The difference of the truncations through $l$ is one polynomial difference of degree $2l+1$. Its range before multiplication by chirality lies in
$$
 \sum_{v=0}^{2l}(H')^v\operatorname{ran}(H'-H).
$$
Here the sum denotes the linear span of the displayed subspaces; it follows by telescoping each monomial with powers of $H'$ on the left. Its dimension is at most $(2l+1)Ck$, also an upper bound for rank after chirality and the two site weights. Singular-value approximation on the complementary index and the geometric remainder show that the decreasing singular values of $W^{-1/2}(D'-D)W^{-1/2}$ obey $s_i\le C'e^{-c'i/k}$. For indices below a constant times $k$ use the uniformly bounded weighted series itself. For all larger $i$ choose $l$ proportional to $i/k$ with the truncation rank below $i$. The proof uses only the two endpoint gap inequalities.

For $\lambda>0$, up to index $Ck[1+\log_+(1/\lambda)]$ each $\log(1+s_i/\lambda)$ is bounded by $C'[1+\log_+(1/\lambda)]$, where $\log_+u=\max(0,\log u)$. Above that index $\log(1+s_i/\lambda)\le (C'/\lambda)e^{-c'i/k}$ and the remaining geometric sum costs at most $C''k$ if the split constant is sufficiently large. Consequently the full logarithmic cost is at most $Ck[1+\log_+(1/\lambda)]^2$. For a positive mass deformation the overlap difference is multiplied by the existing factor $1-m$.

**Determinant comparison in the correct norm.** Suppose the nonnegative physical additions to both endpoint matrices agree, as for the unchanged aligned terminal projection. Write $A$ and $A'$ for the resulting matrices before adding the pin, so their Hermitian parts are nonnegative and $A'-A=D'-D$ in the massless case. The Hermitian part of $W^{-1/2}(A+\lambda W)W^{-1/2}$ is at least $\lambda$ times identity. Its inverse has norm at most $1/\lambda$. Cancelling the two determinants of $W^{1/2}$ first yields
$$
 \frac{\det(A'+\lambda W)}{\det(A+\lambda W)}
 =
 \det\!\left[1+
 (W^{-1/2}(A+\lambda W)W^{-1/2})^{-1}
 W^{-1/2}(A'-A)W^{-1/2}\right].
$$
The $i$th singular value of the product following identity is at most $s_i/\lambda$ in these coordinates. The determinant modulus is at most the product of $1+s_i/\lambda$; interchanging the endpoints gives the corresponding reciprocal bound. These steps do not require a positive lower bound for the physical massless singular values. If a common additive pin is removed in an upper comparison, the unpinned absolute Pfaffian is bounded above by the pinned one: for positive $\lambda$ the logarithmic derivative is half the real trace of the inverse of $W^{-1/2}(A+\lambda W)W^{-1/2}$, which is nonnegative by the accretivity of that inverse. Continuity at zero includes singular endpoints. [Physical terminal matrix](terminal_normalization_equivalence.md)

The source's direct unpinned determinant ratio also follows with $Y=\lambda^{-1}W^{-1/2}LW^{-1/2}$ and $K=(1+Y)^{-1}$. Accretivity bounds both $K$ and $YK=1-K$ by one, and multiplication by $K$ on the left of $Y+\lambda^{-1}X$ yields exactly $1-K+\lambda^{-1}KX$. Comparing this contraction plus its perturbation to the product of $1+s_i(X)/\lambda$ gives (1) even if $L'$ is singular. In the positive pinned orientation, interpolation to the identity preserves charge skewness and real structure; the strictly positive Hermitian part keeps the real Pfaffian nonzero. The trace of $\lambda W$ is bounded by $Ck\lambda$ since each endpoint exponent has uniformly summable torus shells. I accept (1)–(2) for admitted endpoints with the same actual $P$, including singular physical terminal operators. These inequalities compare to the stated pinned density; removing that pin in an unrestricted integral requires its own estimate.

Signed by OpenAI Codex, independent reviewer `thermal_scope`.
