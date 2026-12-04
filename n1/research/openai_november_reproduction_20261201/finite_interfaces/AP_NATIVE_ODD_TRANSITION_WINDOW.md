# Macroscopic native odd packets: strict-subpole transition-window exclusion

Use the original signed AP vacuum, positive physical transfer \(T\), and \(\beta=4\log N\) of [the native contact estimate](AP_NATIVE_ODD_CONTACT_DISSIPATION.md), in a fixed strict strip \(0<b<b_{\rm pole}\), \(-b/\beta\le m\le0\). Write \(x\) for a magnetic clover root. For each spatial site \(y\) choose an in-slice path from \(x\) to \(y\), and let \(V_y\) be its adjoint parallel transporter. For any deterministic real profile \(h\) with \(\sum_y |h(y)|^2=1\), set
\[
f_h(y)=h(y)V_yF_{12}(x)\otimes u,\quad
f_{h,s}=e^{-sL_{\rm sp}} f_h,\quad
O_{h,s}=a(f_{h,s})+a(f_{h,s})^\dagger ,
\]
where \(u\) is one unit spin row. This is a gauge-singlet odd operator built from a native clover and native coherent slice maps; it need not be local in the spatial directions. The wave packet can have macroscopic spatial radius. The temporal support is exactly one slice in the transfer sense. Paths stay in that slice, regardless of their lengths. No relations among the path holonomies and no cancellation of the vacuum are assumed.

For every snapshot \(\|f_h\|^2=|F_{12}(x)|^2\) by adjoint unitarity and profile normalization, and \(0\preceq L_{\rm sp}\preceq12I\). The exact scalar contact functional for \(O_{h,s}^2\) is \(f_{h,s}^{\dagger}((1+m)I+W_{\rm sp})^{-1}f_{h,s}\). Importantly the exact equal-time *marginal on spatial gauge configurations* is a positive functional: any nonnegative bounded gauge multiplication operator \(A\) obeys \(\operatorname{Tr}_{\rm phys}(T^N A)\ge0\), since it preserves the gauge-invariant subspace. Thus deterministic pointwise inequalities of **slice** scalars can be integrated directly in this positive functional, although the whole signed path measure cannot be used that way. Apply the strict-strip native clover floor from the contact estimate to get, uniformly in \(h\) and \(s\ge0\),
\[
 C_{h,s}(0)=Z_N^{-1}\operatorname{Tr}_{\rm phys}(T^N O_{h,s}^2)
 \ge c \beta^{-1}e^{-24s},\qquad C_{h,s}(0)\le C.
\]
The upper bound uses the bare cap, bounded clover, contractive heat and the same positive marginal. In particular the polynomial contact floor for macroscopic support at \(s=0\) is an actual gauge-integrated statement. Even at very long heat times this bound remains valid; it is not a useful polynomial floor at \(s\asymp N^2\).

At \(t=\lfloor N/3\rfloor\), spatial paths and heat transport never shorten the temporal distance between the two marks. The initial sum over coordinate-wise coefficient suprema is at most \(C\sum_y |h(y)|\le CN^{3/2}\), since clover and adjoint entries are uniformly bounded. Covariant heat is bounded entrywise in color block norm by scalar stochastic heat, whose row and column sums are one. Thus the sum bound and separation remain uniform for all \(s\). The original separated coherent source rule, with its degree-two Pfaffian cofactors, and the fixed-margin all-period matching bound give constants \(q,C,\kappa>0\), independent of \(h,s\), such that
\[
0\le C_{h,s}(t)
=Z_N^{-1}\operatorname{Tr}_{\rm phys}(T^{N-t}O_{h,s}T^tO_{h,s})
\le C N^q e^{-\kappa t/\beta}.
\]
Changing the \(O(1)\) endpoint offsets in the source rule only changes \(C\). This uses the same physical spin seam, Pfaffian and mass as the contact trace.

## Thermal gap measure and its two-way test

For fixed \(N,h,s\), pair unordered eigenvalue pairs of \(T\). For \(a\ge b>0\), write \(g=-\log(b/a)\), and assign the weight \((a^N+b^N)|O_{ij}|^2/Z_N\) to an off-diagonal pair; diagonal terms at \(g=0\) carry \(a^N |O_{ii}|^2/Z_N\). If \(a>0=b\), assign the same weight at \(g=+\infty\); both-zero pairs carry zero. This defines a positive measure \(\mu_{h,s}\) of mass \(C_{h,s}(0)\). For \(0<t<N\),
\[
 C_{h,s}(t)=\int
 K_{N,t}(g)\,d\mu_{h,s}(g),\qquad
 K_{N,t}(g)=\frac{e^{-tg}+e^{-(N-t)g}}{1+e^{-Ng}},\qquad K_{N,t}(+\infty)=0.
\]
All weights use the native \(T^N\) trace. For \(t\le N/2\), \(e^{-tg}\le K_{N,t}(g)\le\min(1,2e^{-tg})\): with \(r=e^{-g}\), the lower correction is \(r^{N-t}(1-r^{2t})/(1+r^N)\), and the unit ceiling follows from \(1+r^N-r^t-r^{N-t}=(1-r^t)(1-r^{N-t})\). Hence for every finite \(G\ge0\),
\[
 e^{-tG}\mu_{h,s}([0,G])\le C_{h,s}(t)
 \le \mu_{h,s}([0,G])+2e^{-tG}C_{h,s}(0).
\]
The low gap is a **transition** window, not a claim that individual energies measured from the vacuum are high. Zero transfer eigenvalues contribute to contact but not to the strictly interior clocks.

Combining the first inequality with matching yields the strict-strip exclusion
\[
 \mu_{h,s}([0,a/\beta])\le C N^q e^{-(\kappa-a)t/\beta},\qquad
 \frac{\mu_{h,s}([0,a/\beta])}{C_{h,s}(0)}
 \le C\beta N^q e^{24s-(\kappa-a)t/\beta}
 \quad(0<a<\kappa).
\]
This is a uniform depletion of the entire slow transition window, not just a mean commutator loss. It holds relatively even for non-polynomial contact floors up to \(s\le(\kappa-a)t/(48\beta)\); it holds absolutely for every \(s\). A bounded polynomial reweighting of the gap measure cannot amplify this window to polynomial size. For any orthonormal real profiles \(h_1,\dots,h_d\), the corresponding positive low-window and contact Gram forms obey the same relative Loewner upper bound by applying the result to every normalized real linear combination. It applies to any subspace of the \(N^3\) deterministic profiles, not just finitely many prechosen detectors.

On a prospective trajectory where \(T\) and the original coherent source are defined, the two-way inequality itself is independent of the strip. For \(t/N\to\delta\in(0,1/2)\), a fixed positive fraction of the contact measure below \(G=A/N\) is sufficient for a positive normalized separated read. Conversely, if \(C(t)\ge\eta C(0)\) with fixed \(\eta>0\), then at least fraction \(\eta-2e^{-tA/N}\) lies below \(A/N\); choose \(A\) large enough. If only \(C(t)\ge cN^{-p}\) is proved and \(C(0)\le C\), choosing \(G=(p+1)\log N/t\) guarantees \(\mu([0,G])\ge (c/2)N^{-p}\) eventually. The gap-window exclusion rules out both alternatives uniformly on any fixed strict strip. This identifies a quantitative native test for an actually tuned history, not a proof that such a history exists. The constants deteriorate as the strict subpole margin closes. No negative-endpoint Ward sign or formal score change is claimed.

[Exact finite replay](check_ap_native_odd_transition_window.mjs).
