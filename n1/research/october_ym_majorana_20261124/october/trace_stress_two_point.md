# Measuring the three trace-product channels with the empty word and two single traces

In the unselected pure $SU(2)$ Wilson limit take the source's selected centered trace $\Theta=g^{ab}T_{ab}-e\mathbf1$, where $e$ is the selected expectation of the uncentered trace. Write $u=\langle\Theta\rangle$ in the unselected table. For $r>0$ and a unit Euclidean direction $n^a$, let $K(r)=\langle\Theta(rn)\Theta(0)\rangle-u^2$. The [common spectator law](trace_with_spectators.md) gives
$$
 \lim_{r\downarrow0}r^8\log^2(1/r)K(r)=\frac9{\pi^4}.
$$
The connected two-point function of the actual Ward-normalized stress and the trace satisfies
$$
 \lim_{r\downarrow0} r^8\log^2(1/r)
   \langle T_{ab}(rn)\Theta(0)\rangle_{\rm conn}
 =\frac9{\pi^4}\left(\frac5{12}g_{ab}-\frac23 n_a n_b\right).       \tag{1}
$$
Here connection of the expectation means subtraction of the product of its one-point functions, and the Euclidean metric lowers the direction index. The same formula holds in the selected table with $u=0$.

**Derivation.** Euclidean rotations fixing $n$ leave its orthogonal three-space invariant. A symmetric invariant rank-two tensor there is a multiple of its metric, and there is no invariant mixed longitudinal-transverse vector. Consequently the connected tensor on the left, before scaling, has the form $J(r)g_{ab}+H(r)n_a n_b$. Its trace is $4J+H=K$. The functions are differentiable away from the origin by smoothness of the separated kernels. Applying the physical field derivative law to the divergence of the conserved tensor gives
$$
 (J+H)' + 3H/r=0,\qquad [r^4(J+H)]'=r^3K(r).
$$
Use any fixed separated reference radius $r_0$ and integrate from $r$ to $r_0$. The constant $r_0^4(J+H)(r_0)$ vanishes after multiplying the solution by $r^8\log^2(1/r)$. With $A=9/\pi^4$, l'Hôpital's rule gives
$$
 \lim_{r\downarrow0}
 \frac{\int_r^{r_0}s^3K(s)\,ds}{r^{-4}\log^{-2}(1/r)}
 =\lim_{r\downarrow0}
 \frac{r^8\log^2(1/r)K(r)}{4-2/\log(1/r)}
 =A/4.
$$
Thus $J+H$ has scaled limit $-A/4$. Solving the trace and longitudinal equations gives the respective limits $5A/12$ for $J$ and $-2A/3$ for $H$. This proves (1) at separated points without a choice of distributional contact term. [Conserved tensor and derivative law](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Stress.lean#L59-L67) · [Physical quotient derivatives](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Differential.lean#L60-L64)

**Explicit reference words.** Let $n$ now be the time axis and $v$ any unit spatial axis. At separation $\rho>0$ select the empty word and the single exterior insertions $\Theta(\rho n)$, $\Theta(\rho v)$. Their measurement matrix on the three fields $\mathbf1,\Theta,T(n)$ in the [trace-pair packet](trace_stress_channels.md) is exactly
$$
 \begin{pmatrix}
  1&u&0\\
  u&u^2+K(\rho)&3H(\rho)/4\\
  u&u^2+K(\rho)&-H(\rho)/4
 \end{pmatrix}.                                                       \tag{2}
$$
Rotation invariance makes the traceless one-point function zero. The tensor projected with $n^a n^b-g^{ab}/4$ gives $3H/4$ parallel to $n$ and $-H/4$ transverse to it. Translation and exchange agree on these bosonic separated two-point functions. The determinant is $-K(\rho)H(\rho)$, and therefore
$$
 \lim_{\rho\downarrow0}\rho^{16}\log^4(1/\rho)\det(2)
           =\frac23\left(\frac9{\pi^4}\right)^2=\frac{54}{\pi^8}.
$$
In particular **every sufficiently small fixed** $\rho>0$ works. Keep this radius fixed and then let the trace-pair separation $r$ tend to zero. The axial three scalar coefficient functions are recovered, up to $O_\rho(r^{-3-\epsilon})$, by applying the fixed inverse matrix to the raw two-trace correlation and the two indicated raw three-trace correlations. An arbitrary phase, orientation and exterior word use these same three radial measurements with their target row of single-field expectations. After subtraction the error is absolutely integrable near an isolated trace-pair collision whenever $0<\epsilon<1$. All unselected entries in (2) and all three reference kernels are given by the original ordered smeared Wilson lattice limits. For the angular average the empty word and either single trace alone already give an invertible two-channel matrix of determinant $K(\rho)$.

In the selected table the connected projection onto the time axis in (1) has coefficient $-9/(4\pi^4)$, while each transverse diagonal component has coefficient $15/(4\pi^4)$. The difference between these axial and transverse correlators therefore measures the nonzero traceless part of the physical stress directly.
