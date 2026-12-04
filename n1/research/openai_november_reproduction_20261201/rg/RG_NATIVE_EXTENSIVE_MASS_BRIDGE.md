# Same-history extensive mass bridges with bounded adjacent overlap

Input: draft #268 f5087e2068ea6a73d4b0487bfdaf19fe05a05583. Keep the original strict-strip retained-zero AP history, all terminal contacts, gauge flags, transports and complete scalar mass insertions of [the extensive signed profile theorem](RG_EXTENSIVE_NATIVE_SCALAR_HISTORY.md). Fix a deterministic real profile direction \(v\ne0\), an allowed interval \([s_0,s_1]\) of length \(\ell\), and write \(q_s=q_0+sv\). The positive reference is the original angular lift, not a flat or unsigned substitution for the target. Let \(f_s(U)=\log p(A_{q_s}(U))\) on that positive reference, \(\Phi(s)=\log Z_+(q_s)\), and \(\mu_s(dU)\propto e^{f_s(U)}\,dm_0(U)\); the common base \(m_0\) includes the actual history \(U\), contact, gauge and noise factors. Set \(M=C\|v\|_1\), \(K=C'[1+\log(1+\beta)+\beta^2/N^4]\|v\|_2^2\), using the original [scalar Hessian](RG_NATIVE_SCALAR_CONTACT_HESSIAN.md). Then \(|f_s'|\le M,\ |f_s''|\le K\) uniformly, and
\[
 |\Phi'|\le M,\quad
 \Phi''=\operatorname{Var}_{\mu_s}(f_s')+\mu_s(f_s''),\quad
 A(s)=\Phi'(s)+Ks,\quad A'\ge\operatorname{Var}_{\mu_s}(f_s')\ge0 .
\]
All derivatives are along this single real mass path. The notation \(A(s)\) here is a scalar cumulative curvature bound, not the fermion precision.

## Independent-refresh one-sided estimate

On a uniform mesh spacing \(h=\ell/k\), let \(\chi_i^2=\mu_{s_{i-1}}[(d\mu_{s_i}/d\mu_{s_{i-1}})^2]-1\). At nonfinal steps, \(2f_{s_i}-f_{s_{i-1}}\le f_{s_{i+1}}+K h^2\) pointwise by the curvature bound. The normalized-density identity yields
\[
 \log(1+\chi_i^2)\le
 \Phi(s_{i+1})-2\Phi(s_i)+\Phi(s_{i-1})+Kh^2 .
\]
The final step does not need a point outside the allowed strip: the adjacent normalized likelihood is bounded above by \(e^{2Mh}\) deterministically. Telescoping the pressure differences and bounding the two endpoints by \(Mh\) each gives
\[
 \sum_{i=1}^k\log(1+\chi_i^2)\le h(4M+K\ell).
\]
Hence \(k\ge \ell(4M+K\ell)\) suffices for product second moment at most \(e\) under independent exact refresh. As in [native annealing](../ward_mass/WARD_NATIVE_ANNEALED_OVERLAP.md), a quantitatively verified stationary centered \(L^2\) contraction would also suffice for incomplete refresh: the proof needs only the exact adjacent ratios \(e^{-2Mh}\le d\mu_i/d\mu_{i-1}\le e^{2Mh}\) and the summed \(\chi_i^2\) bound obtained from this display. This is a bound for an extensive fermion mass path, not a new native Markov mixing estimate.

## Fewer overlapping stages via a two-sided bridge

For an interval \([s,t]\), write \(\Delta=t-s\) and \(\Delta A=A(t)-A(s)\). Differentiating the square-root densities in the common base yields \(\|\partial_s\sqrt{\mu_s}\|_2=\sqrt{\operatorname{Var}_{\mu_s}(f_s')}/2\). Hence
\[
 d_{\rm TV}(\mu_s,\mu_t)\le \|\sqrt{\mu_t}-\sqrt{\mu_s}\|_2
 \le \tfrac12\sqrt{\Delta\,\Delta A}.
\]
Also \(|\Phi''|\le A'+K\), so
\[
 |\log[Z_+(q_t)/Z_+(q_s)]-\Delta\Phi'(s)|\le \Delta(\Delta A+K\Delta).
\]
Fix \(k=\max\{1,\lceil4\sqrt{\ell(2M+2K\ell)}\rceil\}\). Superpose \(k\) equal intervals in \(s\) and the inverse breakpoints of \(k\) equal levels of the monotone \(A(s)\) (when its variation is zero the second grid is absent). Duplicates or flat-level endpoints can be dropped. Each resulting interval has \(\Delta\le\ell/k,\ \Delta A\le(2M+K\ell)/k\). There are at most \(2k\) stages. Their adjacent total variation is at most \(1/8\) and the proposed log ratio \(\Delta\Phi'(s)\) is within \(1/16\) of the true log ratio. These statements use the actual averaged native scalar score; implementing this adaptive grid requires its bounds, not only a formal value of an effective mass.

For exact densities at endpoints, choose \(\lambda>0\) approximating \(\gamma=Z_+(q_t)/Z_+(q_s)\) to within a factor two; the previous tangent provides one such choice and can tolerate a bounded log estimation error. Define the bounded statistics
\[
 F_s(U)=\frac{p(A_{q_t}(U))}{p(A_{q_t}(U))+\lambda p(A_{q_s}(U))},\quad
 F_t(U)=\frac{\lambda p(A_{q_s}(U))}{p(A_{q_t}(U))+\lambda p(A_{q_s}(U))}.
\]
Then exactly \(\gamma=\lambda\,\mu_s(F_s)/\mu_t(F_t)\). Both averaged statistics are at least \((1-d_{\rm TV}(\mu_s,\mu_t))/4\): express them in terms of the normalized positive densities \(a,b\), write \(c=\lambda/\gamma\in[1/2,2]\), and use \(ab/(b+ca)\ge ab/[2(a+b)]\), \(cab/(b+ca)\ge ab/[2(a+b)]\), and \(ab/(a+b)\ge\min(a,b)/2\). Thus neither statistic suffers cancellation at the scale of the extensive normalizer ratio. With independent correct draws and fixed pilot-evaluated mesh/tilts, ordinary bounded-variable concentration and a union bound certify all ratios. For example \(O(k^2\epsilon^{-2}\log(k/\eta))\) draws per endpoint per step suffice for total log error \(O(\epsilon)\) with failure at most \(\eta\), since both means stay above an absolute constant. This is a proof conditional on access to correct independent draws and grid information, not a proof of their efficient construction.

For a width-\(O(\beta^{-1})\) uniform block perturbation on \(M_{\rm sites}\) sites, the number of two-sided stages is \(O(1+\sqrt{M_{\rm sites}/\beta})\), compared with \(O(1+M_{\rm sites}/\beta)\) for the one-sided uniform second-moment bound. More generally the pressure increment \(A(s_1)-A(s_0)\) itself can be used in place of \(2M+K\ell\).

## Original signed units and limits

At the endpoints, \(Z(q_s)/Z_+(q_s)=1+O(e^{-c\beta^2})\) by actual signed restoration. Therefore the product of ratios estimates the original signed ratio with one endpoint error \(O(e^{-c\beta^2})\), not an accumulation of unknown signed weights across intermediate steps. For a common bounded multiplicative history observable \(Y\), the original signed normalized expectation shift is at most \(2\|Y\|_\infty[d_{\rm TV}(\mu_s,\mu_t)+O(e^{-c\beta^2})]\), by the absolute weight discrepancy theorem. Handle explicit \(q\)-dependence of \(Y\) separately; a cofactor of a signed weight is not a configurationwise Pfaffian quotient. Finite original marked derivatives and their contacts can instead use the marked restoration at the two actual masses, with separate propagated relative accuracy. This provides an extensive same-history normalization transport, not a Ward-mass or near-pole root, bounded odd propagated variance, or a canonical score increase.

[Exact finite overlap and balanced-ratio replay](check_rg_native_extensive_mass_bridge.mjs).
