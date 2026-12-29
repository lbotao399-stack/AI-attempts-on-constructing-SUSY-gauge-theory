# Covariant fermion kinetic regulator on-shell vertex: a further exact auxiliary qP source variant

This is an explicitly changed ordinary regulator/source comparison, not a replacement of the original fixed lattice prescription or proof of physical Q1P. In the earlier independent scalar heat and summed gauge/hard-spin derivative ledger, the mixed gauge-spin vertex feeding an exterior spin was canonical bare, independently of the two regulated free lines. That does not equal the mixed vertex of a covariantly regulated fermion kinetic action. The following evaluates this missing operation exactly on the actual ordinary on-shell polynomial exterior source and recomputes the identified primitive subset. The result is still not a full covariant supersymmetric/BRST regulator, since the full interacting gauge/current/ghost action and proper-source normalization need a single common realization.

## 1. Exact on-shell regulated vertex

Let \(D\) be ordinary skew-adjoint gauge-covariant Dirac, \(K=-D^2\), and \(a_h=\epsilon^2/4\) the heat cutoff time (distinct from the lattice spacing). Consider the covariantly regulated kinetic operator
\[
 \mathcal R_{a_h}(D)=D e^{a_h K}.
\]
On a regular compatible component its inverse is \(S_{a_h}=D^{-1}e^{-a_hK}\). With the same actual exterior on-shell spin \(X\), \(D X=0\), one has \(K X=0\) in the local polynomial jet sense. For a genuine gauge variation \(V=\delta D\), retain the exact numerator derivative and the derivative of the kinetic exponential. Then
\[
 \begin{aligned}
 (\delta\mathcal R_{a_h})[V]X
 &=V X+D\int_0^{a_h}e^{(a_h-s)K}[-(DV+VD)]e^{sK}X\,ds\\
 &=V X+K\int_0^{a_h}e^{(a_h-s)K}V X\,ds\\
 &=e^{a_hK}V X .
 \end{aligned}
\]
Consequently
\[
 \boxed{S_{a_h}(\delta\mathcal R_{a_h})[V]X=D^{-1}V X.}
\]
This is a finite operator identity (or formal local jet/exterior derivative identity on the stated regular germ), not an assumption about exchanging a backward heat operator with a general distribution. In the actual perturbative evaluation it is applied after composing the two finite operator factors, retaining the same exterior source. In an infrared-singular continuum expression an appropriate common inverse prescription is still needed; in the local flat jet model the free harmonic Weyl polynomial \(X_k\) obeys this equation exactly. An interacting external source cannot be declared on-shell without its original relative EOM/contact transfer.

Thus every mixed spin-gauge response ending in such an exterior free spin has its spin UV cutoff exactly canceled by its **regulated kinetic** vertex. This does NOT mean drop a cutoff from a spin pair with two hard measured ends, or from an arbitrary off-shell detector. The background derivative of the whole mixed response along a family \(D_B X_B=0\) is the derivative of \(D_B^{-1} V X_B\): the genuine hard sequential spin response has both spin segments uncut, while the varied exterior spin leaf must also be retained. The latter yv,uv local term has the previously checked angular exclusion in these six assays. This is a different operation from differentiating only the regulated spin inverse while leaving the mixed vertex bare, whose boundary terms were computed correctly in that earlier scheme.

## 2. Exact change of local proper-time domains

Use the same earlier local type-II angular rows, including the actual background Lorenz gauge-fixing derivative, and same gauge summed-time covariance derivative. Let \(\lambda_1\) be outer gauge proper-time inverse, \(\lambda_2\) the inner mixed convolution total proper-time inverse, \(w=\lambda_1/\lambda_2\), \(\theta\) inner gauge heat fraction, and \(u=R/\epsilon^2\) as before. The previous summed gauge UV condition with independent spin cut was \(u/\lambda_2\ge u_c=\max(w/(1+\theta w),1/(1-\theta))\). With the on-shell kinetic identity the spin condition disappears, giving \(u/\lambda_2\ge u_n=w/(1+\theta w)\). Thus the additional domain bracket is
\[
 -\tfrac12\int_0^1d\theta\int_0^1dt\,W(t,\theta)\log(u_c/u_n),
 \qquad t={w\over1+w}.
\]
The actual same signed polynomial W is the sum of the gauge cubic and extra background fixing angular tables. On \(\theta<1/2\) the logarithm is \(\log((1-(1-\theta)t)/((1-\theta)t))\) for \(t\le1/[2(1-\theta)]\), then zero; for \(\theta\ge1/2\) it is that logarithm over the whole t interval. These are elementary integrals of the previously enumerated polynomials (the cancellation of any separate rational poles must be performed before taking an endpoint limit).

For the hard yu,uv spin sequential term, the complete differentiated on-shell kinetic response has no UV spin cutoff in either spin segment. Compared to the independent previously computed scalar heat primitive, its UV condition is now \(u/\lambda_2\ge1/\theta\) (only the inner gauge line remains cut), replacing the independent \(u_s=\max(w,1/\theta,1/(1-\theta))\). Its **new** domain correction is
\[
 -\tfrac12\int W_{\rm seq}(t,\theta)\log(\theta u_s)\,dt\,d\theta .
\]
For \(\theta<1/2\) the logarithm starts only past \(t=1/(1+\theta)\), then equals \(\log(\theta t/(1-t))\); for \(\theta\ge1/2\) it is \(\log(\theta/(1-\theta))\) until \(t=1/(2-\theta)\), then the same variable logarithm. There is no extra spin boundary left from differentiating an effective uncut on-shell *whole* response. Replace the previously computed hard spin summed-domain AND numerator-boundary contributions by this new domain, not add all three. This implements the exact kinetic identity, not a pointwise exclusion at the singular root.

For the explicit P-local endpoint with one common gauge-spin mixed response, the old lower UV moment \(g_p(u)g_q(u)\), p gauge and q spin derivative powers, changes to \(g_p(u)\). The extra integral is absolutely convergent and exactly
\[
 \int_0^\infty{du\over2u} g_p(u)(1-g_q(u))
 ={1\over2}(\log2+H_q-H_{pq}),
\quad H_{pq}=\sum_{i+j>0}{(i+j-1)!\over i!j!2^{i+j}},
\]
with \(0\le i\le p,0\le j\le q\), from expanding \(e^{-u}E_q-e^{-2u}E_pE_q\). Multiply by literal angular coefficient \(p!q!\) and previous factor8 for the common bracket. The cut removal in the square/nonlinear current primitives at fixed outer shell separation is an ordinary distributional limit against fixed separated smooth profiles; no extra local UV term in those arms arises from this particular exterior kinetic identity. Their inner IR polynomial source choice can be kept fixed throughout; we use the same common vertex radial IR extension. The new companion IR checker re-runs the previous heat-upper to common-vertex cutoff replacement for *all* M1,M2,N1,N2,PC, each exact difference zero, as already verified for P. Thus the old finite bracket is a valid starting comparison for these specified common IR sources. This is not a comparison with arbitrary far physical detector profiles.

## 3. Exact independently recalculated changes

In the common \(-g^2/(256\pi^2)\) bracket, the actual additional gauge summed-domain integral and endpoint cut-removal integral cancel in each of the six independently enumerated inputs. The new sequential domain is separately calculated. Table:
\[
\begin{array}{c|l|l|r|r}
 \text{input}&\Delta_{\rm extra\ gauge}&\Delta_{\rm endpoint}&\text{new sequential}&\text{new primitive total}\\\hline
 P&1/18-2\log2/9&-1/18+2\log2/9&-8/81&-1/18\\
 P_C&-7/3-8\log2/3&7/3+8\log2/3&-2/27&-7/3\\
 M_1&-2/3+8\log2/3&2/3-8\log2/3&-4/27&2/3\\
 M_2&-6-12\log2&6+12\log2&-16/9&-8\\
 N_1&14/3+16\log2/3&-14/3-16\log2/3&4/27&14/3\\
 N_2&-2-4\log2&2+4\log2&16/27&-8/3
\end{array}
\]
For N1 the literal angular rows and integrals are the negative twice PC rows. As a check, the exact derivative combination \(-\frac1{12}(M_1-M_2)+\frac14(N_1-N_2)+P_C/2\) in this **new** auxiliary scheme is \(-1/18\), equal to its independently calculated P bracket. This is not forced by the formal target zero, and differs from the prior separately cut primitive residual \(-5/108\). The sign and magnitude of the sequential change are fixed by the on-shell operator derivative, not selected to make this relation hold. The common driver loads the same five immutable earlier checkers, re-enumerates their actual marked input rows, computes the new domain integrals and verifies the endpoint cancellation and derivative consistency. The IR checker similarly recomputes the common vertex radial change at the lower source weights.

## 4. What is still missing

This identifies a specific regulator-source operation previously absent. It does not produce the complete ordinary Q1P action. In particular the choice of regulated gauge covariance \(K_g^{-1}e^{-a_hK_g}\) differentiated as an operator at background does not by itself specify every cubic vertex of a single gauge-invariant regulated action. For example the gauge-invariant expression \(\langle F,e^{a_h(-D_A^2)}F\rangle\) has a genuine cubic derivative of the inner heat operator in addition to the nonlinear curvature terms. Its background Hessian derivative need not equal the derivative of \(K_g(B)e^{a_hK_g(B)}\) for the ordinary background Hessian: at nonflat background the curvature and projector variations are distinct. A supersymmetric/BRST completion also requires its actual current, gauge-fixing, ghost and proper marked vertex variations. The current/receiver normalizer cannot then be inferred from free on-shell Dirac cancellation. Nor does the actual microscopic overlap/retained stationary lattice use this auxiliary heat action as its literal source. Thus neither of these finite nonzero primitive variants should be called the physical coefficient, neither residual is a permissible fitted counterterm, and neither falsifies formal Q1P. The original relative FE/contact, actual marked high graded restore and true physical operator normalization remain separate binding research tasks.
