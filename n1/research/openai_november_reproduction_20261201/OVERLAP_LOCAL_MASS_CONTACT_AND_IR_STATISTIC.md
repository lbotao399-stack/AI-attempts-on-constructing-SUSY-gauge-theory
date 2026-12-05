# Exact scalar contact in the local overlap mass response

This supplements the finite-rank positive-mass comparison. It separates the universal GW contact from an actual positive infrared spectral statistic under the original normalized measure, rather than bounding the whole local derivative by \(m^{-1}\). It does not estimate that statistic on the interacting critical history.

For the original normal overlap \(D\), \(\Re D=D^\dagger D\). At \(0<m<1\), \(D_m=(1-m)D+mI\) obeys the exact identity
\[
 \Re D_m^{-1}=\frac{I+m(D_m^\dagger D_m)^{-1}}{1+m}.
\]
Indeed at a circle eigenvalue \(\lambda\) its denominator is \(m^2+(1-m^2)|\lambda|^2\) and its real numerator is \(m+(1-m)|\lambda|^2\). For the actual source-local orthogonal \(P\), compatible with charge and reality as needed for an oriented real local mass, the exact partition response at \(\delta=0\) is
\[
 \left.\partial_\delta\log Z_{m,\delta P}\right|_0
 =\frac{E_{\nu_m}[\operatorname{rank}P]}{2(1+m)}
 +\frac{m}{2(1+m)}
   E_{\nu_m}\operatorname{Tr}\!\left[P(D_m^\dagger D_m)^{-1}P\right].
\]
Here \(\nu_m\) is the true positive normalized original Pfaffian law at mass \(m\); the factor \(1/2\) is the Majorana Pfaffian derivative. \(P\) may depend on the original gauge field if it is kept fixed when differentiating \(\delta\). This is a full source-location spectral statistic, not the trace at a neutral or unweighted gauge law. The first term is a finite rank trace contact. The second is nonnegative and retains the real normalization and exactly the low modes sampled by the physical source support. In particular no estimate on the unweighted Wilson action can stand in for it.

On a gauge field with \(D\) invertible at \(m=0\), assume additionally \([P,\gamma_5]=0\) and write \(P D^{-1}P=I_B+K\) on \(B\). One has \(K^\dagger=-K\) and \(\gamma_5K\gamma_5=-K\), so its eigenvalues occur as \(i\kappa,-i\kappa\), with zero eigenspaces harmless. The exact positive oriented local-vacuum ratio satisfies
\[
 \log\frac{p_{0,\delta P}}{p_0}
 =\frac{\dim B}{2}\log(1+\delta)
  +\frac14\operatorname{Tr}_B
       \log\!\left[I+\left(\frac{\delta}{1+\delta}\right)^2 K^\dagger K\right].
\]
Consequently after subtracting the universal scalar contact, the remainder is nonnegative and at most \(\delta^2\|K\|_{\rm HS}^2/[4(1+\delta)^2]\). This is a pointwise **relative** formula on invertible configurations only. On topological or accidental zero fields one must use the undivided Pfaffian minors and the \(m\downarrow0\) limit of the raw comparison; a massless vacuum-probability expectation can miss sectors with vanishing \(p_0\) but nonzero saturated source. In particular the displayed formula does not integrate through \(Z_0=0\) on a fixed twisted sector. It describes why a coarse finite-rank source moment and separately retained saturation are the relevant tests, and removes a spurious linear infrared divergence away from zeros; C14 remains open.

Separate exact rational circle/source replay, 360 assertions.