# The running coefficient and signed comparison on the October history

The [kernel-checked running calculation](PureRunning.lean) uses the October calendar's actual reference inverse coupling $\bar\beta$, its mesh $a_m$ and its measured inverse coupling $\beta_{N,p,m}$ at depth $m$ on the selected history. Here $N\ge m$ is the finest depth and $p$ the volume label. In the [submitted definitions](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean), the reference at depth $m$ is $\bar\beta+[11C_A/(24\pi^2)]\log(1/a_m)$. The relative error in this affine running is eventually at most any prescribed $\epsilon>0$, uniformly for all $N\ge m$ and $p$, after division by $\log(1/a_m)$. The [compiled color calculation](su2_dimension_and_trace.md) gives $C_A=8$. For any choices $N(m)\ge m$ and $p(m)$ one obtains
$$
 \lim_{m\to\infty}\frac{\beta_{N(m),p(m),m}-\bar\beta}{\log(1/a_m)}
      =\frac{11}{3\pi^2},\qquad
 \lim_{m\to\infty}\left[
 \frac{\beta_{N(m),p(m),m}-\bar\beta}{\log(1/a_m)}-\frac{3}{\pi^2}\right]
      =\frac{2}{3\pi^2}.
$$
The first equality holds for the bare finest-depth coupling of every SU(2) continuum witness of the submitted type `Spec.Final`, using its own `F.room.cutoff.wilson`. The subtracted $3/\pi^2$ is the [Wilson–Majorana one-loop coefficient](reconstruction.md) in the same gauge action. The second identity proves a mismatch if that coefficient is proposed as the slope of the unchanged pure calendar.

**Exact transport of signed densities.** The [kernel-checked comparison](SignedKernel.lean) takes the submitted gauge kernel `StepData.density` and the normalized Haar prior literally. For integrable densities $F,B$ in a fixed normed real coefficient space, let $K F$ denote the original push. Positivity and unit mass in the outgoing variable imply
$$
 \int \|K F-K B\|\,dH_{\rm coarse}
 \le\iint K(U,V)\|F(U)-B(U)\|\,dH_{\rm fine}(U)dH_{\rm coarse}(V)
 =\int\|F-B\|\,dH_{\rm fine}.
$$
The second Lean theorem iterates this bound for the actual depth-dependent kernels, arbitrary terminal depth and one fixed fiber of original source components. The two input densities can use different signed normalizations. Integrability at every stage follows from the submission's own push-integrability lemma. Neither input needs a positive density.

For example, on any fixed thermal Wilson lattice take the Euclidean Haar probability times the pure Wilson density, and choose one fiber for all the original gluino coefficients in the nonwrapping tree frame. Normalize its physical coefficient by the physical vacuum partition. Compare with the same pure law multiplied by the corresponding constant free thermal tensor. The [fixed-volume estimate](physical_measure_comparison.md) supplies a finest-level integrated difference bounded by $C_V/\log(1/g)$ for all coefficients together; finitely many tensor degrees may be summed. Applying both densities to the very same sequence of probability kernels preserves this bound at every terminal depth. This assertion also applies to the SUSY repository's actual Haar-normalized gauge transitions when the original fine sources are carried as insertions and the outgoing gluinos are integrated. The October transfer and the SUSY gauge blocking can each be used in this comparison with its own kernels and scale parameters.

**Conditional sources on a typical entire history.** Start the positive reference chain with the normalized fine pure Wilson law $\mu$. For the vacuum write $Y_0=P_m/\mathbb E_\mu P_m$; for degree $2k$ write $Y_k=P_{m,2k}/\mathbb E_\mu P_m$. Their constant references are $y_0=1$ and $y_k=P_{m,2k}(I)/P_m(I)$ in the tree frames. Give the finite tuple a norm, for example the maximum over its alternating tensor norms, and put $e=\mathbb E_\mu\|Y-y\|$. Include the vacuum with weight one. Let $U_j$ be the gauge field at depth $j$, ordered from the coarsest $j=0$ to the finest $j=N$. Under the original direction of the gauge transition the fine field generates the coarse fields. Conditional on $U_j$, all subsequent coarser transitions therefore convey no further information about $Y$. If $M_j=\mathbb E_\mu[Y-y\mid U_j,\ldots,U_0]$, then $M_j=\mathbb E_\mu[Y-y\mid U_j]$. The conditional vectors form a martingale in this increasing filtration. For $0<\eta<1$,
$$
 \mathbb P_\mu\{\max_{0\le j\le N}\|M_j\|>\eta\}\le e/\eta .
$$
Indeed stop at the first crossing, or at $N$ if none occurs. On the crossing event the stopped conditional norm is bounded by the conditional mean of $\|Y-y\|$. Integrating on this event proves the displayed bound with no factor counting the depths. Off the event the physical vacuum relative to the pure marginal is at least $1-\eta$ at every visited field. Dividing the other components by that very vacuum gives, when their component norms have unit weight,
$$
 \left\|\frac{\mathbb E_\mu[Y_k\mid U_j]}{\mathbb E_\mu[Y_0\mid U_j]}-y_k\right\|
     \le\frac{\eta(1+\|y_k\|)}{1-\eta}
     \quad\text{for all visited depths}.
$$
The positive chain and its exceptional probability refer to the underlying pure law. These are relative densities and conditional expectations almost everywhere on the visited history. They give no pointwise bound at an arbitrary prescribed exceptional gauge field.

On the [explicit simultaneous Ward sequence](../wilson/mass_root/simultaneous_free_hierarchy.md), for physically weighted source rows of bounded total weight in the units specified there, one can take $e\le \exp(CN_{\rm side}^4\log N_{\rm side})/\log(1/g)$ times the stated coefficient-radius factor; $N_{\rm side}$ here is the fine side length. For gauge-dependent test rows carry both the physical and the free contraction in the same fine state. Their conditional difference is the martingale above, while the reference contraction itself has its conditional expectation at each depth. The free physical-row bounds control that expectation. The critical interacting sequence at physical logarithmic running still requires the corresponding finest-level signed comparison or estimates for the new running measure.
