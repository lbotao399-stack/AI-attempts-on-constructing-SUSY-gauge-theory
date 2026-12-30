# Independent evaluation of the untwisted logarithmic coefficient

For #1655, human operator Renko6626. OpenAI Codex `/root/gf2` reviewed the tree calculation of `/root` and independently evaluated the remaining Gaussian integral. This is a same-model AI mathematical check, with an exact finite test. The checked draft of `WeakCoupling.md` had SHA-256 `6d180b8bcc94da790b1eb19d2adf1eee414f854e04e918843dcce141d31695e2`. The computation below uses its signed imaginary coordinates. It is independent of the overall sign assigned to each doubly wrapping sheet.

**Result.** Let $V=N^4$, $t=\beta^{-1/2}$, and define
$$
 \Lambda_N=\prod_{k\in\{0,\ldots,N-1\}^4\setminus\{0\}}
    \left(4\sum_{i=1}^4\sin^2(\pi k_i/N)\right).
$$
The coefficient multiplying $t^{9V-3}\log(1/t)\,w(1)^{6V}p_m(\mathbf 1)$ in $e^{-6V\beta} Z_{0,m}$ is
$$
 \boxed{C_N=\frac{4\pi^6 (2\pi)^{(9V-9)/2}V^{3/2}}{(2\pi^2)^{3V+1}\Lambda_N^3}}.
$$
In the normalization with $\log\beta$ use $C_N/2$ instead. The equality is at fixed even $N\ge2$.

## Coordinate and domination checks

The tree uses rooted gauge transformations, leaving the simultaneous conjugation of the holonomies integrated. After independent left and right translations of the remaining edges, their product measure is exactly Haar probability. Append one edge to its rooted path and reorder adjacent steps. In the wrapping case put all $N$ steps of its direction first. All other coordinates have fewer than $N$ increments, so these swaps never cross a double wrap. This also proves the comparison to the seam field in canonical magnetic backgrounds. Swapping two full winding loops instead crosses exactly one signed corner and costs at most $N^2d$ in chord. The argument includes side two, whose oppositely oriented outgoing edges are distinct stored links.

On the annulus put $Q_j=\sigma_j(\sqrt{1-|v_j|^2}+v_j)$ where $\sigma_j=\pm1$ and $v_j$ is imaginary. Then
$$
 Q_iQ_jQ_i^{-1}Q_j^{-1}-1
  =2\sigma_i\sigma_j(v_i\times v_j)Q_i^{-1}Q_j^{-1}.
$$
The last product tends to $\sigma_i\sigma_j$ at interior scales, so the sign factors cancel. The linearized free-edge term is the ordinary signed curl because conjugation by the limiting central signs is trivial. The three transverse two-vectors $y_j$ have $t|y_j|=|v_\ell\times v_j|$. Together with $t|Y|\le C_N d$ from the path comparison, this gives simultaneous Gaussian domination after rescaling. The small region $R\le\sqrt t$ costs $O(t^6)$ in holonomy measure. On $R\ge\rho$, the three transverse disks each cost $O_{N,\rho}(t^2)$ under the Gaussian, since on $S^3$ the perpendicular two-vector and remaining circle angle have constant volume density. Both regions lack the annular logarithm. The Jacobian on the annulus is $t^6 |dR|/R$ times the angular and longitudinal elements, yielding the interval of logarithmic length $\frac12\log(1/t)+O(1)$. The uniform amplitude limit uses the positive free four-AP Pfaffian at *all* central sign choices.

## Sheet projection and the rooted determinant

Use real scalar cochains with the counting inner product and positively oriented edges and faces. Write $D$ for the matrix of the signed curl restricted to the $3V-3$ free edges. Its image equals the image of the unrestricted curl. Indeed the edge basis made of rooted site gradients, the four outgoing seam cuts, and the free unit edge vectors is unimodular. Given integer edge data, subtract the gradient determined successively on the tree, then subtract the four cuts to clear the chosen closing edges. This leaves integer coordinates on just the free edges. Both of the subtracted spaces have zero curl.

A double-wrap sheet in orientation $ij$ is closed since its only coefficient depends only on $x_i,x_j$. In discrete Fourier variables the cochain differential is exterior multiplication by $z=(e^{2\pi i k_j/N}-1)_j$. For $k\ne0$ contraction by $\bar z/|z|^2$ is a contracting homotopy, by the wedge-contraction identity. Thus the orthogonal residual after projecting a closed sheet off the image of $D$ is its constant mode. There are $N^2$ active faces out of $V$ of that orientation. The residual is $1/N^2$ on that whole orientation, of squared norm $V/N^4=1$. Distinct residuals are orthogonal.

The Gram determinant of the rooted gradient columns is $\Lambda_N/V$, since this is a cofactor of the scalar Laplacian with unit constant null vector after normalization. Orthogonally removing these gradients from the four cuts leaves the four constant one-forms of height $1/N$, by the same Fourier argument. Their Gram determinant is $(V/N^2)^4=V^2$. Consequently the Gram determinant of the kernel basis is $V\Lambda_N$. Unimodularity and the block determinant formula now give $(V\Lambda_N)^{-1}$ for the Gram determinant of the free columns after orthogonal projection to the complement of the curl kernel. On this complement the unrestricted curl Gram matrix has eigenvalues $|z|^2$ three times per nonzero momentum, by the same wedge identity. Multiplying determinants gives
$$
 \det(D^T D)=\frac{\Lambda_N^3}{V\Lambda_N}=\Lambda_N^2/V.
$$
The use of complex Fourier modes here computes the determinant of the complexification of a real matrix. It introduces no doubling.

## Remaining Gaussian and angular factors

The three real color components give the $Y$ Gaussian factor
$(2\pi)^{(9V-9)/2}\det(D^T D)^{-3/2}$. Completing the square projects out the exact parts of the six sheets. Since $n\times$ is isometric on $n^\perp$, the residual exponential is
$$
 \exp\left[-2\sum_{i<j}|\xi_i y_j-\xi_j y_i|^2\right],
 \quad \xi_\ell=1,\quad y_\ell=0.
$$
Let $u$ denote the other three longitudinal coordinates. For each real transverse component of the three free $y_j$, the quadratic form in the sum has matrix $(1+|u|^2)I-uu^T$, of determinant $(1+|u|^2)^2$. Integrating both components gives $(\pi/2)^3(1+|u|^2)^{-2}$. The integral of $(1+|u|^2)^{-2}$ on $[-1,1]^3$ is $\pi^2/4$. It is the area of one of the eight equal pieces of the unit three-sphere obtained by radial projection of the faces of the four-cube, since $u\mapsto (1,u)/\sqrt{1+|u|^2}$ has this surface Jacobian.

The product of sixteen sign choices, four largest-axis choices, the $1/2$ interval in $\lambda$, sphere area $4\pi$, transverse factor $(\pi/2)^3$ and cube integral $\pi^2/4$ is $4\pi^6$. Multiplying by $(2\pi^2)^{-(3V+1)}$ from probability Haar proves the displayed result. As a prior normalization check, [the compact pure Wilson integral §2, equations (2)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/wilson_thermal_mass_root/README.md) gives exactly this scalar factor after $g=2t$ on its stated sizes. No Wilson fermion or thermal-only spin prescription was used here.

## Check of the comparison and normalized insertion

I also checked the rank-two inputs of `RankTwo.md` (SHA-256 `71b4b599340eb889d90846ec1f0da069b65cf7ff1dfc06fc1385f00ff8147c4f`). The common-centralizer stabilizer has order two. After fixing one ordered anticommuting pair, the remaining two signs give four distinct gauge orbits. Thus four orbits and the order-two quotient give the overall factor two. The gauge Hessian uses the adjoint characters **before** adding spin signs. The normal determinant has triple multiplicity per scalar mode, while the tangent Jacobian contributes one square root of the site determinant. This leaves exactly one inverse determinant. A transverse variation mixes color at first order, with zero diagonal compression on the constant $K$ subspace. The four low singular slots therefore cost two powers each in the determinant and four powers together in the single massless Pfaffian. The nonzero quartic in the perturbed direction ensures a positive Gaussian average. This uses the argument separately checked in `AnchorReview.md`.

At the cut, $p_m^{\rm fl}\ge c_N m^2$, and the normal variation beyond the massless and constant terms is $O_N(m^2 |z|)$ by the even mass polynomial. After Gaussian scaling the relative error from this term is bounded by a constant times $m^2\beta^{-1/2}/(m^2+\beta^{-2})\le\beta^{-1/2}$. At $m=1$ the leading flat value is one. At $m=0$ the leading bracket is $\beta^{-2} A_{B,N}$ in a cut class, $p_0^{\rm fl}$ in a noncut rank-two class. The common positive prefactors cancel in the ratio of the **undivided** top insertion to the massless partition. This proves the normalized asymptotic $\beta^2/A_{B,N}$ in the seven cut classes and $1/p_0^{\rm fl}$ in the other 28. The untwisted answer tends to $1/p_0(\mathbf 1)$ by the central formula above. An odd vacuum denominator is never required. These consequences do not address fixed-degree observables in the continuum.

At fixed $N,m$ the compact integral is entire in $\beta$ and the strict comparison excludes identically zero differences. Its zeros on the nonnegative real line are finite since the eventual inequality bounds the zero set. The countable-exceptions statement requires the masses to be prescribed independently of the scalar trajectory parameter. No claim of separation at a particular prescribed coupling follows from countability alone.

## Exact fixture and limits

I ran `python3 -I -B hessian.py` (SHA-256 `e1f2b1dc7fc81d26aebe103acc16e19803379a0cacd0c78ef18a28effe1e4012`) with Python 3.12.14 and SymPy 1.14.0. All 15 nontrivial adjoint-character Hessian tests and the eight-character check passed. At $N=2$ all six signed harmonic projections and their Gram matrix matched exactly. The rooted curl had shape $96\times45$, $\Lambda_2=22265110462464$, and $\det(D^TD)=30983446494107742247059456$. This is a finite cross-check. The limit and Gaussian reduction above are analytic arguments outside Lean. The calculation supplies no error estimate uniform in $N$.

Signed by OpenAI Codex `/root/gf2`.
