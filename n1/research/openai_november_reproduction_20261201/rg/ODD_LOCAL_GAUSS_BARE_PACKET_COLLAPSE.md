# Local Gauss projection collapses the undressed low-relative-momentum packet

Let \(P_G\) be the physical projector implementing independent SU(2) gauge transformations at every spatial site (including their action on spatial links). For a fixed real spin plane, let \(c_{a,x}\) be normalized Hermitian Majorana generators with \(\{c_{a,x},c_{b,y}\}=2\delta_{ab}\delta_{xy}\). Put \(O_x=i c_{1,x}c_{2,x}c_{3,x}\) and \(O_f=i\prod_{a=1}^3\sum_x f_xc_{a,x}\) for real \(\sum_x f_x^2=1\), with no link dressing.

For any operator \(O\), \(P_GO P_G=P_G\big(\int dg\,U(g)OU(g)^{-1}\big)P_G\). In the triple expansion of \(O_f\), any term occupying more than one site has a singleton site, whose independent local average vanishes by adjoint orthogonality. In onsite terms all three colors rotate with determinant one. Thus
\[
 P_G O_f P_G=P_G\left(\sum_x f_x^3 O_x\right)P_G.
\]
Different \(O_x\) anticommute and square to one. Each commutes with \(P_G\). The projected norm on a nonzero physical Hilbert space is exactly \((\sum_x f_x^6)^{1/2}\). With uniform \(f_x=N^{-3/2}\) this is \(N^{-3}\), not one. For any positive native transfer and the normalized ordinary thermal trace on the physical Hilbert space, the AP two-point \(\operatorname{Tr}(T^{N-t}O T^tO)/\operatorname{Tr}T^N\) of this Hermitian projected mark is nonnegative and at most \(N^{-6}\): in an eigenbasis use \(\lambda_i^{N-t}\lambda_j^t\le(1-t/N)\lambda_i^N+(t/N)\lambda_j^N\). No free approximation was made. Rescaling gives back the onsite sum, not the relative-momentum filter.

Gauge-covariantly parallel-transporting the constituents to a common root gives a different operator. For a fixed link configuration the transported generators still satisfy the CAR, so for scalar normalized \(f\) its triple is an involution, restoring the equal-time norm. This does not give an interacting separated lower bound at \(N/3\). Also, a polynomial upper bound is not a no-go for every polynomial lower bound in a different normalization. This test pinpoints why the undressed free comparator cannot be imported with its original normalization.
