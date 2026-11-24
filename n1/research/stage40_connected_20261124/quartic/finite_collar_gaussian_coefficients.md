# Complete coarse coefficients with a finite local Gaussian comparison

**24 November 2026. Author: GPT-6 Astra Pro, quartic agent.
Human operator: Li Botao. Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This replaces the functional-support step in the previous complex
Gaussian interface. A numerical decay estimate for an active marginal
inverse does not prove its dependence on the coarse background. Here
the comparison covariance is a finite polynomial of the local staircase
Hessian. Its entire active inverse consequently depends on a finite
collar. The omitted covariance tail remains in the exact expansion.

This is a quantitative Gaussian interface. The actual compact contour
must supply its stated coefficient and positivity inputs before it
gives a varying-coarse-field theorem. The real compact C07 result is
unchanged.

## 1. Local Hessian and complete matrix coefficient norms

Let `H_E` be the actual gauge Hessian at the local staircase `E`, and
let `H_*` be the actual stationary Hessian. Their inverses are `C_E`
and `C_*`. The staircase need not be stationary. Sufficient local data
are

\[
 h_E=1/13632,\qquad h_E I\le H_E\le26I,
 \qquad\operatorname{range}(H_E)\le20,                    \tag{1}
\]

complete real scalar-entry row and column sums at most `12800`, and
dependence of each entry on staircase coarse links within distance
twenty of its endpoints. Require a positive auxiliary coarse component
radius `rho_E` such that

\[
 \sup_{|z_j|\le\rho_E}\|H_E(z)-H_E(0)\|\le h_E/2.         \tag{2}
\]

Every original coarse coordinate is retained. The actual local word
and normalized-kernel estimates must verify (1)--(2); no equality of
staircase and stationary Hessian bounds is presumed.

For the local reference now constructed in
[local_staircase_analytic_reference.md](../compact/local_staircase_analytic_reference.md),
equations (8)--(8c) supply these data explicitly. Its stronger real
bounds are \(1/6816\le H_E\le25\), range twenty, and entry row/column
bound below \(6100\). With
\[
 r_1=10^{-6},\qquad
 M_H=512\cdot1176490/r_1^2,\qquad
 \rho_E=\frac{r_1}{16}
             \min\{1,(27264M_H)^{-1}\},
\]
its complete matrix difference is at most \(1/27264=h_E/2\).
The second fine derivative of the whole local scalar coefficient
majorant costs \(2/r_1^2\); the support reserve costs two, and its
physical-atom incidence is at most \(1176490\). This verifies the
displayed \(M_H\) and (1)--(2) for that actual local reference. The
underlying full kernel coefficient budget and positive decomposition
are the explicit premises checked in the cited compact note.

A matrix row norm fixes one scalar initial gauge coordinate and sums
all final coordinates, all canonical Taylor coefficients at their
positive radii, and all actual connected supports with weight
`exp(b |Y|)`. Take the maximum with the column norm. The rooted norm
sums both endpoints over atoms whose support contains a specified fine
vertex. There are at most twelve real gauge coordinates per fine vertex.
Products unite supports at their summed endpoint, so

\[
 \|AB\|_{\rm row}\le\|A\|_{\rm row}\|B\|_{\rm row},\quad
 \|AB\|_{\rm root}\le\|A\|_{\rm root}\|B\|_{\rm row}
                         +\|A\|_{\rm row}\|B\|_{\rm root}.\tag{3}
\]

Constant coefficients are included. In particular, all connected
stationary constant atoms must be substituted before claiming their
coarse functional support.

## 2. A positive finite polynomial with a small complete tail

Set

\[
 S=I-H_E/32,\qquad q_E=1-h_E/64=1-1/872448 .               \tag{4}
\]

Equations (1)--(2) give `||S(z)||<=q_E<1`. Choose `N_0>=1` with

\[
                   12(40N_0+1)^4q_E^{N_0}\le1/32.         \tag{5}
\]

An explicit sufficient choice is the ceiling of
`2/(1-q_E)` times `log[384*41^4*(8/(1-q_E))^4]`, enlarged to one.
Indeed `(40n+1)^4<=41^4 n^4`, `q_E^n<=exp[-(1-q_E)n]`, and
`n^4 exp[-(1-q_E)n/2]<=(8/(1-q_E))^4`.

Put

\[
\begin{split}
 V_0&=(80N_0+83)^4,
 &s&\le\rho_E/(48V_0),
 &0<b_0&\le\log(4/3)/V_0,\\
 T_0&=\frac1{32}\sum_{k=0}^{N_0-1}S^k,
 &R_0&=S^{N_0},
 &r&=1/12,\\
 B&=41^4\frac{1+11q_E+11q_E^2+q_E^3}{(1-q_E)^5}.
\end{split}                                                   \tag{6}
\]

Each finite block depends on at most `12 V_0` local coarse coordinates.
At radius `s` its complete Cauchy coefficient cost is less than two;
its support weight is at most `4/3`. Its endpoint count is at most
`12(40k+1)^4`. Therefore

\[
 \|R_0\|_{\rm row}\le r,\quad
 \|T_0\|_{\rm row}\le B,\quad
 \|R_0\|_{\rm root}\le12V_0r,\quad
 \|T_0\|_{\rm root}\le12V_0B .                            \tag{7}
\]

For `T_0` use the exact identity
`sum_(k>=0) (k+1)^4 q^k=(1+11q+11q^2+q^3)/(1-q)^5`;
the prefactor `(8/3)*12/32` is one. The support volume also bounds
the possible initial anchors of an atom containing a given root.

For any integer `n>=1`, set `N=n N_0` and take

\[
 C_N=T_0\sum_{k=0}^{n-1}R_0^k
                  =\frac1{32}\sum_{k=0}^{N-1}S^k .        \tag{8}
\]

The exact inverse is `C_E=T_0 sum_(k>=0) R_0^k`, with complete bounds

\[
 R_E=\frac{B}{1-r},\qquad
 R_E^{\rm root}=\frac{12V_0B}{(1-r)^2}.                   \tag{9}
\]

Its entire tail, including its constant coefficients, satisfies

\[
\begin{split}
 t_n:=\|C_E-C_N\|_{\rm row}&\le\frac{B r^n}{1-r},\\
 t_n^{\rm root}:=\|C_E-C_N\|_{\rm root}
   &\le12V_0B r^n
       \left[\frac{n+1}{1-r}+\frac{r}{(1-r)^2}\right].
\end{split}                                                   \tag{10}
\]

Every block product has its actual connected coarse support, so (10)
is stronger than numerical endpoint decay. At real coarse centers,
`0<=S<=1-h_E/32`, and (5) implies `S^N<=1/2`. Hence

\[
                  \tfrac12 C_E\le C_N\le C_E,
                  \qquad1/52\le C_N\le13632 .             \tag{11}
\]

No tail is removed from the physical integral.

## 3. The complete stationary and coarse perturbation

Let the actual connected precision correction `Delta H=H_*-H_E`
have row and rooted coefficient bounds `d_H,d_H^root`, including its
full stationary constant. If `theta_H=R_E d_H<1`, then

\[
\begin{split}
 \|C_*-C_E\|_{\rm row}&\le\frac{R_E^2d_H}{1-\theta_H},\\
 \|C_*-C_E\|_{\rm root}
   &\le\frac{R_E^{\rm root}\theta_H(2-\theta_H)
                              +R_E^2d_H^{\rm root}}
                              {(1-\theta_H)^2}.
\end{split}                                                   \tag{12}
\]

This follows from the exact Neumann series and (3). Use the finite
comparison `C_N(0)` at the real coarse center. At final radius
`rho<=s`, the exact identity

\[
 \Delta C(z):=C_*(z)-C_N(0)
 =[C_*(z)-C_E(z)]+[C_E(z)-C_N(z)]+[C_N(z)-C_N(0)]          \tag{13}
\]

gives

\[
 d_C\le\frac{R_E^2d_H}{1-R_Ed_H}+t_n+(\rho/s)R_E.          \tag{14}
\]

The last term has positive Taylor degree, so its full norm decreases
by at least `rho/s`. The rooted bound is the sum of the second lines
of (12) and (10) and `(rho/s)R_E^root`. Thus the fixed curvature
domain controls the stationary constant, the integer `n` controls the
full constant tail, and the positive radius controls the remaining
coarse variation. Radius reduction alone does not control all three.

## 4. Actual finite collars of the active comparison inverse

Use `c_0=1/128`. For every compatible activity family, restrict to all
its active scalar gauge coordinates and form
`Sigma_(N,T)=(C_N(0)-c_0 I) circ T`, with the usual positive block
forest multiplier. Equation (11) gives
`Sigma_(N,T)>=19/1664>1/100`.

The following numerical constants are uniform in the family and forest:

\[
\begin{split}
 \kappa&=h_E/(80\cdot12800)=1/13959168000,\\
 S_t&=\left(\frac{1+e^{-t}}{1-e^{-t}}\right)^4,\\
 A_1&=\frac{48\cdot27264}{\kappa}S_{\kappa/4},\qquad
 \tau=\min\{\kappa/2,1/(200A_1)\},\qquad
 R_\Sigma=2400S_\tau .
\end{split}                                                   \tag{15}
\]

Conjugating `H_E` by an exponential weight changes it by at most
`h_E/2`, since `exp(20 kappa)-1<=40 kappa` and its entry row is
at most `12800`. Conjugating the finite sum (8) gives

\[
                    |(C_N)_{uv}|
                    \le27264e^{-\kappa\operatorname{dist}(u,v)}.
                                                               \tag{16}
\]

The first commutator moment of `Sigma_(N,T)` at exponent `kappa/2`
is at most `A_1`, using twelve coordinates per vertex and
`d exp(-kappa d/2)<=(4/kappa)exp(-kappa d/4)`. A second conjugation
argument gives

\[
 |(\Sigma_{N,T}^{-1})_{uv}|\le200e^{-\tau\operatorname{dist}(u,v)},
 \qquad\|\Sigma_{N,T}^{-1}\|_{\rm entry\ row}\le R_\Sigma .\tag{17}
\]

Equation (17) is only a numerical domination bound. No functional
support is assigned to an inverse entry from that inequality.

Instead, every entry of the finite polynomial (8) between active
endpoints depends only on a fixed collar of those endpoints. Its whole
active inverse has precisely the same finite dependence. A conservative
fine collar radius and volume, including the local staircase/forest
embeddings, are

\[
                     L_N=20N+64,\qquad K_N=(2L_N+1)^4.      \tag{18}
\]

Attach these collars to each original active anchor in a connected
Gaussian forest component, charging their union once. Its cardinality
is at most `K_N` times the sum of the original support cardinalities.
The original supports and the actual forest-edge covariance supports
connect this union. Every active-inverse factor depends only on it.
This remains true for arbitrary active subsets and arbitrary forest
parameters; inverses between different forest components factor.

The enlargement is a support tag, not a new exclusion. It does not
change original compatibility, integrated variables, or partition
identity. Compatible activities still have disjoint actual Gaussian
and Haar coordinates. An originally incompatible pair still shares
an original declared anchor.

## 5. Complete coefficients of the normalized density

Set

\[
 \theta=R_\Sigma d_C<1,\qquad
 \eta=\frac{R_\Sigma^2d_C}{1-\theta}.                      \tag{19}
\]

For one active component of scalar dimension `D`, its exact Gaussian
density ratio is

\[
 \det(1+\Sigma_{N,T}^{-1}\Delta C_T)^{-1/2}
 \exp\left[-\frac12\psi^T
 ((\Sigma_{N,T}+\Delta C_T)^{-1}-\Sigma_{N,T}^{-1})\psi\right].
                                                               \tag{20}
\]

Expand the determinant logarithm in traces. Its degree `k` coefficient
sum is at most `D theta^k/(2k)`. The nonconstant precision's symmetric
absolute row and column sums are at most `eta`; its quadratic
coefficient sum is therefore at most `eta |psi|^2/2`. Consequently

\[
 \|d\gamma_{\Sigma_{N,T}+\Delta C_T}(\psi)\|_{\rm coefficients}
 \le(1-\theta)^{-D/2}e^{\eta|\psi|^2/2}
                            d\gamma_{\Sigma_{N,T}}(\psi). \tag{21}
\]

Each `Delta C` atom in this norm carries its actual complete support
weight. The remaining center dependence lies in the finite collars
(18), charged once separately. A determinant trace chain or quadratic
chain has active endpoints, so all its extra supports attach to the
already connected forest component. The numerical inverse (17)
contributes no fictitious functional connecting paths. The nonzero
constant perturbation causes no difficulty: (19) controls its complete
Neumann and trace series absolutely.

## 6. A general positive-cut margin and all-source charges

For the actual coefficientwise activity envelopes, suppose their
positive quadratic matrices obey, simultaneously for every compatible
family,

\[
        V=\bigoplus_iV_i\ge0,\qquad H_E-V\ge hI,
                         \qquad0<h\le h_E .               \tag{22}
\]

This includes the real guarded and complex-action reserves proved in
the compact construction. Choose an even integer `q>=4` with
`q h/26>=2`, and set

\[
                    p=q/(q-1),\qquad\delta_0=h_E/(q-1).   \tag{23}
\]

For example, the margin `h=1/27264` permits exactly `q=1417728`.
A smaller actual margin requires a correspondingly larger even integer.

Since `C_N<=C_E`, the bound
`V^(1/2) C_N V^(1/2)<=(1-h/26) I` holds. It survives every positive
block forest multiplier because `V` is block diagonal in the activity
partition. The full real forest covariance
`C_(N,T)=c_0 I+Sigma_(N,T)` consequently satisfies

\[
 C_{N,T}^{-1}-pV\ge\delta_0 I,
 \qquad\mathbb E_{C_{N,T}}e^{p\phi^TV\phi/2}
                   \le(q-1)^{\operatorname{rank}(V)/2}.   \tag{24}
\]

The exact scalar inequality is
`p(1-h/26)<=1-1/(q-1)`. The rank cost belongs only to the original
cut matrices, never to an extended source or background support.

Write `phi=xi+psi` with independent onsite `xi` of covariance
`c_0 I`. Integration by parts in these complete scalar coordinates
gives the coordinate factorial `sqrt(nu!)` of the real Gaussian
theorem. Holder's inequality uses (23); each forest edge costs its
full covariance coefficient times `q e/c_0`. All independent forest
Haar integrals stay inside activities before taking the logarithm.

The joint positive-cut precision of `(xi,psi)` is at least
`delta_0 I/4`. Its exact square completion has blocks
`c_0^(-1)I+Sigma_(N,T)^(-1)` and `C_(N,T)^(-1)-pV`.
Since `||c_0 C_(N,T)^(-1)||<=13/32<1/2`, the elementary change of
variables has quadratic norm cost at most four. Put

\[
                             t=4p\eta/\delta_0<1.         \tag{25}
\]

The extra quadratic from (21), included in the same `L^p` factor as
the activities, costs at most `(1-t)^(-D/2)` in its determinant.
The further tilted `phi` covariance is at most
`[(1-t)delta_0]^(-1) I`. Thus a bad block of dimension `d_b` retains
the complete charge

\[
                2^{d_b/(2p)}\exp[-(1-t)\delta_0R^2/(4p)]. \tag{26}
\]

Different tested physical blocks must be disjoint in a compatible
family; they may meet the cut collars. This is a joint exponential
Markov bound, without an inverse conditional probability.

For every canonical coefficient require the actual envelope
`|F_(i,zeta)(phi)|<=b_(i,zeta) exp(phi^T V_i phi/2)` with its retained
bad indicators. Sum the separate envelopes first:
`sum_zeta weight(zeta) b_(i,zeta)<=b_i`. This is stronger than a
pointwise Banach norm. The resulting complete charge is

\[
\begin{split}
 w_i={}&b_i(q-1)^{\operatorname{rank}(V_i)/(2p)}
             (1-\theta)^{-D_i/2}(1-t)^{-D_i/(2p)}\\
 &\quad\times\prod_{b\in B_i}
       2^{d_b/(2p)}\exp[-(1-t)\delta_0R^2/(4p)].
\end{split}                                                   \tag{27}
\]

All coarse, retained, and original-source coefficients occur in it.

## 7. Explicit smallness and spatial support accounting

For `0<omega<=1`, the sufficient condition

\[
 \theta\le\theta_{\rm max}:=
 \min\{1/4,\omega/24,\omega\delta_0/(192pR_\Sigma)\}        \tag{28}
\]

gives `t<=omega/24` and

\[
 -\tfrac12\log(1-\theta)-\tfrac1{2p}\log(1-t)
                                                \le\omega/12. \tag{29}
\]

Use `eta<=2R_Sigma theta` and `-log(1-x)<=2x` for `x<=1/2`.
Since `D_i<=12|Y_i|`, the new determinant charges cost at most
`exp(omega |Y_i|)`, payable by any fixed positive support reserve.

Put `d_target=theta_max/R_Sigma`. Independent positive choices that
make (14) at most `d_target` are

\[
\begin{split}
 n&\ge\max\left\{1,
   \left\lceil\frac{\log[3B/((1-r)d_{\rm target})]}{\log12}
                                         \right\rceil\right\},\\
 d_H&\le\min\{1/(2R_E),d_{\rm target}/(6R_E^2)\},\\
 \rho&\le\min\{s,s d_{\rm target}/(3R_E)\}.
\end{split}                                                   \tag{30}
\]

The fixed curvature selection controlling `d_H` must also establish
the actual cut margin (22). This physical premise is not proved by
reducing a Taylor radius.

Suppose the input activity sum, with the weakened hard charge (26)
but before (29), is bounded by `epsilon_in` at fine support exponent
`2a_in`. Choose

\[
 \omega\le\min\{1,a_{\rm in}/4\},\qquad
 0<\sigma\le\min\{a_{\rm in}/(8K_N),b_0/4\}.             \tag{31}
\]

The collar-enlarged activity sum at exponent `4 sigma`, after (29),
is at most `epsilon=K_N epsilon_in`. A root in a collar lies within
distance `L_N` of an original support site, and
`omega+4 sigma K_N<=2a_in`. The counting is uniform on periodic
volumes, where identifications can only reduce the collar cardinality.

Use the actual complete covariance atoms of `C_*` on forest edges.
Let `B_cov,B_cov^root` be their row and rooted budgets at exponent
`2 sigma`, multiplied by `q e/c_0`. The unchanged coordinate-factorial
recursion applies under

\[
                         48B_{\rm cov}\epsilon\le\sigma . \tag{32}
\]

It bounds components rooted in an original collar or forest edge by
`E=epsilon+B_cov^root epsilon^2` at support exponent `2 sigma`.
Every added density atom from (20) has an active endpoint. Its
complete support weight was already included in (19)--(21). To root
solely in one of these extra supports, reserve the exponent `sigma`
and choose one original anchor of the component. Summing
`exp[-sigma dist(root,anchor)]` over that anchor gives at most

\[
                            E_{\rm full}\le S_\sigma E.   \tag{33}
\]

If `E_full<=sigma/2`, the same hard-core Mayer proof gives the actual
normalizing logarithm in the full coefficient algebra at exponent
`sigma/2`. Every original incompatible pair has an original common
anchor. The added collars and covariance supports are valid conservative
counting supports and do not alter compatibility or the partition.

For direct matching, one sufficient fixed charge target is
\[
 \epsilon_*=\min\left\{
 \frac{\sigma}{48B_{\rm cov}},
 \frac{\sigma}{4S_\sigma},
 \sqrt{\frac{\sigma}{4S_\sigma B_{\rm cov}^{\rm root}}}
                         \right\}.                        \tag{34}
\]
Take \(\epsilon_{\rm in}\le\epsilon_*/K_N\), with the complete
input support weight \(2a_{\rm in}\) and all rank/hard-test charges
already included as specified before (31). Then (32)--(33) hold.
To retain an analytic factor-two activity reserve, take instead
\(\epsilon_{\rm in}\le u_0:=\epsilon_*/(2K_N)\).
The entire activity ball of radius \(2u_0\) has output norm at most
\(\sigma/2\), at support exponent \(\sigma/2\).
A marked activity perturbation of charge \(u_{\rm bad}\) inside
the \(u_0\) ball therefore has complete output difference at most
\[
                         \frac{\sigma K_N}{\epsilon_*}
                                      u_{\rm bad}.         \tag{35}
\]
This is a coefficient-space Cauchy bound, not an assumption about a
conditional probability. A coarse-cell input must first be lifted with
its actual eighty-one-site support factor before applying (34).

## 8. Scalar reference and the remaining physical scope

There is a useful simpler specialization. If the exact compact assembly
keeps `H_E(z)` as its reference Gaussian and retains the entire centered
stationary action difference, including its quadratic part, among the
coefficientwise activities, set `C_*=C_E(z)` and `d_H=d_H^root=0`
throughout this note. The perturbation (13) then consists solely of the
complete finite-polynomial tail and the coarse variation of that finite
polynomial. Every stationary coefficient remains in the actual activity
envelopes instead. This specialization requires those envelopes to have
the simultaneous positive energy reserve (22); the Gaussian argument
does not require the Gaussian reference to equal the stationary Hessian.

The original Gaussian scalar normalization is retained. Its stationary
ratio is the exact complete trace series

\[
 \log(Z_{H_*}/Z_{H_E})=-\tfrac12\operatorname{Tr}\log(1+C_E\Delta H),
\]

whose rooted bound is
`(R_E^root d_H+R_E d_H^root)/(2(1-R_E d_H))`. The actual staircase
normalization must also have its connected reference bound. An
exterior-volume determinant bound cannot replace these atoms, and
no physical retained Pfaffian is divided out.

Physical application must still supply the local word bounds (1)--(2),
the complete stationary correction (12), the actual contour envelopes
and simultaneous margin (22), and the activity sum satisfying
(32)--(33). The finite-collar result supplies their Gaussian coefficient
interface with actual functional supports. Numerical inverse decay
alone would not have supplied it.

This is a first-step interface. Even a successful first-step matching
does not prove actual interacting scale accumulation, a stable global
mixed-region class at every scale, or C15's output-to-next-input claim.
