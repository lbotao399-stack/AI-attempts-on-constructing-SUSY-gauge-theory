# An external mixture with unchanged joint scalar pressure

Algebraic stress test for C15/C17, not a pair of native SU(2) Wilson gauge histories. Each matrix obeys the overlap circle, chiral Hermiticity, Kramers symmetry and charge skewness, with no radical and zero index. The two histories have the same full singular spectrum, bare Pfaffian magnitude and total retained scalar pressure at every common activity. Yet a selected same-chirality count has variance quadratic in its size under the mixture.

Use one opposite-chirality channel, each chirality with complex multiplicity two. Write \(J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\), \(C=\operatorname{diag}(J,-J)\) and \(\Gamma=\operatorname{diag}(I_2,-I_2)\). In an active channel let \(T=\left(\begin{smallmatrix}0&I_2\\-I_2&0\end{smallmatrix}\right)\), \(D=(I+T)^{-1}\); in an inert channel take \(T=0,D=I\). Since \(T^*=-T=\Gamma T\Gamma\), one has \(D^*=\Gamma D\Gamma\) and \(\Re D=D^*D\). Also \(CD\) is skew and the commuting antiunitary \((I\otimes J)K\) squares to \(-1\). All blocks are invertible. Active singular values are \(1/\sqrt2\) and their vacuum Pfaffian magnitude is \(1/2\); inert ones have singular values and Pfaffian magnitude 1.

For \(Z=\operatorname{diag}(z_+I_2,z_-I_2)\), the oriented Pfaffian of \(C[I+Z^{1/2}TZ^{1/2}]\), relative to \(C\), is \(1+z_+z_-\) on active channels and 1 on inert channels. At equal activity \(\alpha\), an active plus/minus charge pair is occupied jointly with Bernoulli probability \(p=\alpha^2/(1+\alpha^2)\).

Take \(2n\) retained channels, split into disjoint left and right collections. History A activates exactly left, B exactly right. Start with equal external weights. The bare Pfaffian magnitude \(2^{-n}\) and extra scalar pressure \((1+\alpha^2)^n\) are identical, so the histories remain equiprobable on this scalar tilt. For the count \(K\) of plus occupancies in the left collection, A gives \(\operatorname{Bin}(n,p)\), B identically zero. Hence at distinct sites the covariance is \(p^2/4\) and
\[
\operatorname{Var}(K)=\tfrac n2p(1-p)+\tfrac{n^2}4p^2.
\]
The fixed-history intrinsic concentration and equality of total pressure, index and complete spectrum do not give selected-dictionary concentration in an arbitrary mixture. This construction does not assert native gauge realizability or any specific Wilson–collar probability; an actual conditional gauge estimate remains necessary.

Replay the accompanying JavaScript with Node: 100 exact integer Pfaffians and 32 rational binomial-mixture moment checks. No milestone credit.
