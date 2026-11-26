# Integrating complete thermal lines on the funded Wilson lattice

On the original isotropic fine torus of side $N\ge4$, keep the ordinary Wilson gauge action and the full adjoint thermal Majorana action. Its diagonal is $z=4+m$ with $|m|\le1/2592$. In the spatial box with coordinates $0,\ldots,2\lfloor N/2\rfloor-1$ select the sites of even coordinate sum. There are $(2\lfloor N/2\rfloor)^3/2$ such sites. No two are spatial nearest neighbors on the torus. On odd sides the omitted last layer prevents a seam adjacency. Let $S$ comprise their complete thermal lines, and integrate the fermions on $S$ while retaining every exterior fermion and every original source. The exact fraction of integrated spacetime sites is
$$
 \frac{|S|}{N^4}=\frac12\left(\frac{2\lfloor N/2\rfloor}{N}\right)^3
 \longrightarrow\frac12 .
$$
This is a partial Berezin integration inside the original regulator. The choice of a spatial parity fixes the order of integration.

**Source and vacuum terms.** For each selected line $L$ let $W_L$ be its adjoint color holonomy in the positive time direction, without the fermionic seam sign. The block $D_W|_S$ is a direct sum along these lines. The original temporal shift already includes the antiperiodic seam. With $T$ the complement of $S$ and $A=CD_W$, the Gaussian square gives the integrand
$$
 \left[\prod_{\substack{L\\\mathrm{selected\ thermal\ lines}}}
 \det{}_3(z^N I+W_L)^2\right]
 \exp\left[-\tfrac12\lambda_T^TA_{TT}\lambda_T+\eta_T^T\lambda_T
 -\tfrac12(A_{ST}\lambda_T+\eta_S)^TA_{SS}^{-1}(A_{ST}\lambda_T+\eta_S)\right].
$$
Here $\eta_S,\eta_T$ are the original left Grassmann sources in the order $\eta^T\lambda$. Every determinant factor is positive for $z>1$, since the real rotation $W_L$ has eigenvalues $1,e^{i\theta},e^{-i\theta}$. The block inverse always exists. The integrand identity preserves the polynomial in every source at each original gauge field, including when the full Dirac matrix is singular. Integrating the exterior variables and applying the gauge transitions gives the same physical signed partition and source numerators. [Exact winding Pfaffian and orientation](saturated_wilson_contours.md) · [Grassmann square with all exterior sources](saturated_forest_sources.md)

**The induced gauge action.** Remove the explicit field-independent factor $z^{6|S|}$ from the product just to read its gauge-dependent logarithm. The log density from one line is the following absolutely convergent real series. Its negative is the additive Euclidean action.
$$
 2\log\det{}_3(I+z^{-N}W_L)
 =2\sum_{\substack{j\ge1\\\mathrm{thermal\ windings}}}
     \frac{(-1)^{j+1}}{jz^{jN}}\operatorname{tr}(W_L^j).
$$
Use the October early cover exponent $103$, the funded radius $B$ and the funded derivative order $K$. A winding term has $n=jN$ link factors; its support has a connected cover by at most $1+(n+1)/(2B+1)$ balls. In fact it can be covered in $\lceil N/(2B+1)\rceil$ balls regardless of $j$. On the funded calendar the [ordered path estimate](saturated_forest_sources.md) bounds the product of the derivative multiplier and the cover weight by $e^{103}(3/2)^{n+1}$. The trace costs three. Since $z>3$, the sum of the individual weighted suprema over all derivative orders through $K$ on one line is at most
$$
 9 e^{103}\sum_{\substack{j\ge1\\\mathrm{thermal\ windings}}}\frac{2^{-jN}}j
 \le \frac{9e^{103}}{2^N-1}.
$$
The supremum here is taken for each term over the derivative lists, then the terms are summed. It is valid on every field, with either orientation of a stored hop. The sum over line supports hitting a given site has at most one line. Subtracting the flat value costs at most a factor two. Both the regular healthy-field tests and the bare supremum restricted to a flagged field satisfy these numerical bounds. The scalar constant $6|S|\log z$ is accounted for separately in the exact identity.

For the uncentered line logarithms the global absolute sum without derivatives or cover weights is at most
$$
 d=\frac{6 N^3}{z^N-1}.
$$
Consequently the positive pure Wilson probability reweighted by this line determinant, and normalized by its own partition, has density between $e^{-2d}$ and $e^{2d}$ relative to the original pure law. The same bounds hold almost everywhere at every positive normalized gauge push by conditional expectation. Only this intermediate positive gauge factor is compared here. The remaining signed Grassmann integral in the first formula is required for the full marginal.

On the original funded calendar with reference inverse coupling $x$, the running law gives $x=\bar\beta+[11/(3\pi^2)]\log(1/a)$ at mesh $a$ for this gauge group, and $N=\mathrm{period}(p)/a\ge1/a$. Thus $N$ grows at least exponentially in $x$. Both displayed errors, even after multiplication by any fixed power of $N$, are smaller eventually than every fixed power of the numerical forced allowance $\exp\{-\exp[(\log\log x)^2/5]\}$. Indeed $N\log2-c\log N-q\exp[(\log\log x)^2/5]\to+\infty$ for fixed $c,q>0$. They also cost a vanishing fraction of the regular forecast, which is at least $8x^{-11/10}/\log x$. [Funded running and lattice side](selected_history_comparison.md) · [Cover and forced allowance](funded_wilson_minor_jets.md)

**Complete source kernels.** On a selected line the retained temporal hopping $H$ is a unitary conditional shift. Its forward and backward spin projections are complementary. Therefore
$$
 (D_W|_L)^{-1}=\sum_{\substack{r\ge0\\\mathrm{hop\ counts}}} z^{-r-1}H^r .
$$
For $r=0$ this is one identity path. For every $r\ge1$, $H^r$ is the sum of the two straight paths of length $r$ with their spin projections, color transports and actual seam signs. This counts both paths when their endpoints coincide and retains all windings. For the source contact, source transport and correction to the exterior quadratic form, let $j=0,1,2$ count the additional exterior hops. Every such hop is spatial and has at most six choices per fixed endpoint. Its norm is at most one. The entire path has $n=r+j$ hops. For every sufficiently fine funded stage the ordered path estimate and $z>3$ give
$$
 \sum_{\substack{\mathrm{paths\ from\ a\ fixed\ endpoint}\\j\ \mathrm{exterior\ hops}}}
   e^{103\operatorname{coverNumber}(B,\mathrm{path})}
   \sup_{\substack{\mathrm{fields\ and\ native\ directions}\\0\le k\le K}}
       \|\mathrm{leftDerivs}_k(\mathrm{path\ coefficient})\|
 \le
 e^{103}\,9^j\left(\frac12+2\sum_{\substack{r\ge1\\\mathrm{hop\ counts}}}2^{-r-1}\right)
 =\frac32\,9^j e^{103}.
$$
The same reversed-path argument bounds the column costs. The log and kernel estimates are absolute in every winding, so the finite-order differentiated series converge uniformly. Ordered differentiation agrees with the convergent series by differentiating the finite-dimensional inverse or by termwise differentiation in local group charts. The gauge logarithm produced by this partial integration costs less than the funded forecast. The remaining quadratic action and its sources have bounded prices; integrating them against the conditional gauge law and proving admission of that output to the next nonlinear step remain open. [Original ordered gauge directions](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Masks.lean#L113-L167)

[Exact winding and resolvent checks](check_thermal_line_integration.py) · [Independent AI review](thermal_line_integration_review.md)
