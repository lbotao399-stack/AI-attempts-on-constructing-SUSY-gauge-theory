# Native inputs for the relative arc-midpoint tail

Use the unmodified physical AP transfer \(T\), original \(Z_N=\operatorname{Tr}_{\rm phys}T^N\), complete coherent adjoints and the relative angular bound F in WARD_NATIVE_ARC_MIDPOINT_RELATIVE_TAIL.md. The following supplies checkable input routes, not measured physical values. Hold spatial period, \(m,\beta\), and all source routes fixed throughout.

## Same-circumference multipoint compression bound

For a physical slice effect \(0\preceq P\preceq1\), put \(Q=\mathbf 1_{T\ge\lambda_*}\), \(r=\lambda_*^N/Z_N>0\). For \(k\mid N\), define the original AP reading
\[
 V_k=\frac{\operatorname{Tr}_{\rm phys}(P T^{N/k})^k}{Z_N}.
\]
It is the native \(k\)-point reading of the same gauge-invariant mask at equally spaced physical slices. No modified transfer or auxiliary action appears. Then
\[
 \|QPQ\|\ \le\ (V_k/r)^{1/k}.
\]
Indeed \(P^{1/2}T^{N/k}P^{1/2}\succeq\lambda_*^{N/k}P^{1/2}QP^{1/2}\); its operator norm is at most its \(k\)-Schatten norm and \(\|P^{1/2}QP^{1/2}\|=\|QPQ\|\). The trace is positive even if \(P T^{N/k}\) itself is not selfadjoint. Minimize over available \(k\), capping at 1. The case \(k=1\) recovers \(\operatorname{Tr}(\rho P)/r\); \(k=3\) uses actual equally spaced sites for every \(3\mid N\), and \(k=2\) on even periods. Fractional powers are exact algebraically if \(k\nmid N\), but not native integer-site readings.

The improvement can be strict even for a hard projection. For \(N=48\), let the positive transfer have four eigenvectors \(e_i\) at \(1\) and four \(f_i\) at \(1/2\), let \(Q\) project onto the \(e_i\) only, and take \(P\) onto the four orthonormal combinations \(\sqrt{\epsilon}e_i+\sqrt{1-\epsilon}f_i\), with \(\epsilon=1/16\). For the cutoff selecting the top band, \(\lambda_*=1\), the bound is exactly \(4^{1/k}(\epsilon+(1-\epsilon)2^{-48/k})\). The \(k=1\) cap is just above \(1/4\); \(k=3\) is below \(1/10\); the true compression is \(1/16\). These are abstract operator comparisons, not gauge measure estimates.

## Longer raw AP arcs give a positive matrix absolute-energy tail

Let \(O_Y\) be the specified physical source span, \(X_Y=T^b O_Y T^a\), \(2a+2b=N\), or use the identical accounted source blocks from the native transfer chart. For any certified scalar \(L\ge\|T\|\), evaluate the raw Gram with \(j\) extra right-arc transfers:
\[
 (A_j)_{XY}=\frac{\operatorname{Tr}_{\rm phys}
       (X_X^\dagger X_Y T^j)}{Z_N L^j}.
\]
Use the original denominator \(Z_N\) in every reading. An input already normalized at its own thermal circumference \(N+j\) must be multiplied by \(Z_{N+j}/(Z_N L^j)\). Keep the same spatial lattice and prescribed bare parameters; the extra power lengthens only the thermal circumference, not the physical Wilson route. The matrix measure \(M\) obtained from the right spectral resolutions of \(T/L\) is positive, with support on \([0,1]\), and \(A_j=\int q^j\,dM(q)\), \(A_0=G\). For any \(q_*\in(0,1)\), the right-leg high-energy tail at absolute transfer threshold \(Lq_*\) is bounded by
\[
 \int_{[0,q_*)}dM(q)\ \preceq\
 \frac{\sum_{j=0}^k(-1)^j\binom{k}{j}A_j}{(1-q_*)^k}.
\]
The numerator integrates the nonnegative polynomial \((1-q)^k\), irrespective of \(k\)'s parity. Thus certified longer AP traces and numerator cancellation intervals can directly supply \(G_{\rm high}\preceq\eta G\), using the spectral support inverse of the existing full source Gram to read \(\eta\). No negative transfer power or changed statistical measure is needed. For sharper bounds at the same finite moment count, split unknown matrix moment lists into supports \([0,q_*]\) and \([q_*,1]\), impose their respective interval Hausdorff cones and equality on every measured sum \(A_j\), and optimize the lower-interval zeroth moment in the desired source direction. This is precisely the abstract closed relaxation; mass at the threshold may be charged to the omitted interval conservatively. It is not a Wilson realization assertion.

## Why the fixed-period offsets alone do not supply this tail

Take three even/odd parity pairs with \(T\) scalar \(\lambda_i\) on each pair; choose the same odd Hermitian \(O\) swapping within the first two pairs, zero on the third. Set \(\lambda_3=1\); compare \((\lambda_1^N,\lambda_2^N)=(3/4,1/4)\) and \((1/2,1/2)\). Both have \(Z_N=4,\|T\|=1\), and every original fixed-period unnormalized \(O\)-clock trace is \(2\) (all marked gaps are zero), hence every normalized clock is \(1/2\). Nevertheless at \(\lambda_*^N=3/8\) the relative absolute-leg omitted source tail is \(1/4\) in the first case and zero in the second. No moment identity involving only fixed-period clock offsets can repair this. The test is an abstract positive AP model, not a physical Wilson counterexample. Actual AP slice compression, longer-arc raw data and heavy Ward sign remain unverified.
