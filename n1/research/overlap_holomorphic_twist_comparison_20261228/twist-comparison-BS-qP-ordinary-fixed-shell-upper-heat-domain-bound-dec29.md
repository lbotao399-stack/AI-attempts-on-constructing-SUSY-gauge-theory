# Ordinary qP: the upper heat-time domains cannot supply the remaining local UV coefficient at fixed shell

This is a bound on precisely the finite angular proper-time rows of the preceding type-II gauge and yu,uv spin derivative calculations. It removes one auxiliary cutoff ambiguity, not the actual external/IR proper-source matching. Keep the external radial shell profile fixed, with support in \(r\le R_0\) in the dimensionless ordinary computation, and retain the original compact local-current profile derivative.

At fixed \(R=r^2\) set \(v=R/\Lambda^2\). Use the same \(\lambda_1,\lambda_2,\theta\) as before. Write \(b=\theta\) for the summed gauge case, \(b=1-\theta\) for the summed spin case, and \(c=1-b\). The independent upper proper-time cutoff requires \(\lambda_1\ge v,\lambda_2\ge \max(b,c)v\). The true upper bound on the sum of the two differentiated inverse times also requires
\[
 v(1/\lambda_1+b/\lambda_2)\le1 .
\]
The upper-time domain difference is therefore an EXCLUDED strip of the independent-cut domain. It has the opposite inclusion sense from the UV strip. We only need its absolute bound.

Each ordinary angular monomial arising from the genuine two-line differentiated inverse graphs has outer power \(p\ge1\) and inner power \(j\ge0\); the polynomial coefficient in \(\theta\) is bounded (including the extra background Lorenz vertex), and its scale integral is dominated by
\[
 \lambda_1^p \lambda_2^{j-1}e^{-\lambda_1-\lambda_2}\,d\lambda_1d\lambda_2d\theta .
\]
For \(v\le\lambda_1<2v\), integrate over all allowed \(\lambda_2\ge v/2\); the angular factor is bounded, the contribution is \(O(v^{p+1}(1+|\log v|))\). This covers \(j=0\) without assuming an integrable uncut infrared row. For \(\lambda_1\ge2v\), exclusion requires
\[
 \max(b,c)v \le\lambda_2 < {b\,v\over1-v/\lambda_1} .
\]
If the interval is nonempty its endpoint ratio is at most \(1/(1-v/\lambda_1)\), so for \(j=0\) the integral in \(\lambda_2\) is bounded by \(2v/\lambda_1\), and for every fixed \(j>0\) by \(C_j v^{j+1}/\lambda_1\), since \(\lambda_2\le2v\). The remaining outer integral \(\int_{2v}^\infty \lambda_1^{p-1}e^{-\lambda_1}d\lambda_1\) is uniformly finite. Thus the upper domain change is \(O(v+v^{p+1}(1+|\log v|))\), uniformly in \(\theta\). Any additional UV cuts only decrease this absolute strip. The exact fixed-shell homogeneity leaves radial measure \(dr/r\), and these bounds integrate down to \(r=0\), giving \(O(R_0^2/\Lambda^2)\) up to smaller logarithmic factors. Fixed smooth profile derivative terms are harmless if kept on their actual shell. This bound does not replace their separate prior angular read.

The Dirac heat numerator at the upper boundary has the same delta representation as at the lower boundary, with \(v\) in place of \(u\). In the hard sequential yu,uv table after removal of both Dirac numerators all \(p\ge0,j\ge1\). Change variables \(\ell=\lambda_1+\lambda_2\), \(t=\lambda_1/\ell\); the boundary equation is \(\ell=v\,C(t,\theta)\) for \(C=1/t+b/(1-t)>0\). Integrating the delta \(\delta(C/\ell-1/v)\) against the scale measure gives
\[
 v \ell^{p+j+1}e^{-\ell}t^p(1-t)^{j-1}\,dt\,d\theta .
\]
The factor \(v\ell\) is the exact inverse Jacobian of the boundary equation. Since \(\sup_{\ell\ge0}\ell^{p+j+1}e^{-\ell}<\infty\) and \(p\ge0,j\ge1\), the absolute integral is \(O(v)\), irrespective of the additional independent upper/lower heat constraints on the gauge leg. Its radial shell integral is also \(O(R_0^2/\Lambda^2)\). No cancellation of contributing terms or sign of the upper boundary required.

Consequently these specifically identified summed-time upper domain and hard numerator boundary terms tend to zero in the fixed compact-shell local primitive limit, uniformly against the earlier UV cutoff. The distinct P-local endpoint IR integrations have an unbounded relative internal integration and can carry logarithmic finite constants; this note says nothing about an arbitrary external/IR completion or proper forest there. Likewise it does not establish the full covariant BRST regulator or the lattice high read. It cannot change the previously computed expanded local primitive subtotal by simply assigning a finite term to these upper domains.
