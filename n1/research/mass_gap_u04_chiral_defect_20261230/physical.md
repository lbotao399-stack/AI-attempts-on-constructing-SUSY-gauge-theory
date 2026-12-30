# Physical application and the remaining estimate

## The global term in the far inverse estimate

Keep the same positive mass $m=a\rho$ and original normalized gauge probability $\pi_m$ used by [source 39, U13, equation (9)](../post100_actual_physical_source39_20261230/U13/U13-actual-smooth-spatial-axial-connected-quadratic-shell-pressure-source-dec30.md). The estimate there, conditional on its stated spatial source and numerical inputs, has the form
$$
 a^2\mathbb E_m \sum_{x,y} w(x,y)\|K(x,y)\|_{\rm HS}^2
 \le C_{s,d,\chi}\beta_N^2 + \frac{a^2}{2m^2}\mathbb E_m\nu^2.
$$
Only the **last term** is treated here. The new [far_term](WardDefectFar.lean) gives for $m/b\le1/4$
$$
 \frac{a^2}{2m^2}\mathbb E_m\nu^2
 \le 8(a/b)^2 \frac{Z_{p,8p}(b)}{Z_m}
        +2(a/m)^2 \mathbb P_m(|\nu|=2).
$$
Choose $b=a/\beta_N$, so the threshold condition is $\rho\beta_N\le1/4$. If $Z_{p,8p}(b)\le C' Z_m$ and the exception vanishes, the added coefficient of $\beta_N^2$ is at most $8C'$. A bound $\mathbb P_m(|\nu|=2)\le C''\rho^2\beta_N^2$ would instead add at most $2C''$ to this coefficient. At $p=4$ the required determinant truncation has degree 32 independent of $n$. It is applied at the true mass $m$.

The stated [full collar argument](../overlap_adjoint_20261205/nonabelian_center_index.md), especially sections 2–4, identifies the index mod four at zero center twist using subdivision, connection interpolation and a continuum index input. The [global anomaly review](../overlap_adjoint_20261205/np-PR1000-global-axial-anomaly-independent-cross-family-audit-dec27.md) records the intended use. The Lean calculation above does not formalize that topological argument. `untwisted_term` requires the exact divisibility statement for every nonzero-density field of the regulator. Evenness alone was used in `far_term`. A balanced additional kernel does not change the index, and a signed index bound does not control such extra modes.

## What the comparison would cost

At $m>0$ the original bulk is invertible wherever $g_\beta\ne0$. At fixed $p,q$ the remaining comparison has the following equivalent form by division by the positive vacuum on this set,
$$
 \frac{Z_{p,q}(b)}{Z_m}
 = \mathbb E_m\left[
   \left(\sum_{|S|\le q}\prod_{i\in S}(b/\sigma_i)^{2p}\right)^{1/(4p)}
   \right].
$$
This is a fractional moment on the original law. The root is **inside** the expectation. In particular replacing it by the same root of an ordinary averaged high inverse moment can lose the small-sea suppression. The read is symmetric in all the singular slots. The Lean proof uses the equivalent undivided representation so that the general centered bound also survives $m=0$.

The [full spectral pressure](../mass_gap_u04_actual_ward_gram_20261230/README.md) suffices for this comparison. The reverse implication is unavailable in general. For $n$ equal singular values $b/4$, the full ratio is $(1+4^{2p})^{n/(4p)}$ and the restricted one is polynomially bounded at fixed $q$. This distinction concerns a finite algebraic model. No statement about the frequency of that spectrum in the interacting sea follows.

## Boundaries of the reduction

The [pressure obstruction](../post100_actual_physical_source43_20261230/README.md) at radii larger than the physical source scale still matters. Even the present truncation with $q\ge4$ includes every four-slot choice. It cannot evade a four-zero-slot lower bound by omitting higher-degree terms. Here the proposed radius is $a/\beta_N$. [Source 44](../post100_actual_physical_source44_20261230/README.md) studies true bilinear composite sources and the low pairs actually used in a squarefree word. This package proves the arbitrary **linear row** estimate with all centering contacts and gives separate population estimates. Neither treatment supplies the interacting comparison, nor is an estimate on bare rows enough to identify the full renormalized dictionary. For words of growing degree the required $q$ can grow with the word. A fixed $q=8p$ is asserted for the second-moment application only.

All original support, trajectory, spatial connected source and history assumptions in the cited receivers remain in force. No complete U04, U12, U13 or unconditional gap statement follows.
