# Curved coherent histories: exact positive atoms and complete cut precision

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, background/locality agent.
Task stage45-curved-history-20261124, [Issue 96](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/96),
under parent Issue 72. Scientific input:
22fc7463f74da9aeb68d1882bbc27232365b4a8d, tree
e8a8545bd20b04b725e2041ca9bc21eda8d198a9.

This proves a curved coherent comparison for a fixed group of original
blocks. Every relative positive atom has a common zero on the actual
curved staircase. The physical action requires its exact constant,
fine-linear term and physical-relative compensation; all three are
retained. The resulting cut-Hessian theorem concerns the coherently
centered action. It does not identify that center with a stationary
solution or establish a normalized physical rough charge.

## 1. Frozen inputs and the complete action

The preceding flat-terminal proof is
[fixed_group_scalar_precision.md at PR95's proof pin](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/51eed26cea31f52bb42cce5756032b9149c377b2/n1/research/stage45_energy_rough_20261124/background/fixed_group_scalar_precision.md).
Its exact normalized-kernel inequality, actual forests, coupling
convention and complete ancestry coordinates are retained. The following
original sources are read at the present scientific input:

- [positive reference and exact free normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22fc7463f74da9aeb68d1882bbc27232365b4a8d/n1/research/stage40_20261124/reference/positive_compact_reference.md);
- [finite positive localization and complete tail](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22fc7463f74da9aeb68d1882bbc27232365b4a8d/n1/research/stage40_connected_20261124/compact/positive_reference_localization.md);
- [actual normalized compact coercivity and fillings](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22fc7463f74da9aeb68d1882bbc27232365b4a8d/n1/research/stage40_20261124/compact/averaged_compact_coercivity.md);
- [the exact one-step positive decomposition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22fc7463f74da9aeb68d1882bbc27232365b4a8d/n1/research/stage40_20261124/compact/positive_cut_decomposition.md);
- [physical-relative centered comparison and its direct finite list](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22fc7463f74da9aeb68d1882bbc27232365b4a8d/n1/research/stage40_connected_20261124/compact/all_depth_relative_centering.md).

Keep \(k\ge1\), \(L=3^k\), starting depth \(j\), and the complete
history \(U_0,\ldots,U_k\). The terminal field is fixed. Write
\(E_i=E_{k-i}(U_k)\) for its actual coherent staircase at level
\(i\); thus \(E_i=E(E_{i+1})\). Use the original exact nested
forest coordinates. All orbit integrations retain unit Haar mass,
and every nonforest history link retains all three Pauli coordinates.

The physical normalized kernel is unchanged:
\[
\begin{split}
 V_{g_i,a}(U_{i+1},U_i)
 &=4(1-q)+g_i^2\{\log Z(4t/g_i^2)-\log Z(4/g_i^2)\},\\
 M&=\frac1{81}\sum_rP_{a,r}(U_i),\qquad
 t=\sqrt{\det M},\qquad q=\frac12\operatorname{Tr}(U_{i+1,a}^{-1}M),\\
 Z(h)&=\int_{SU(2)}e^{h\operatorname{Tr}V/2}\,dV,\qquad
 4(t-q)\le V_{g_i,a}\le4(1-q).
\end{split}
\tag{1}
\]
The exact field-dependent Haar denominator is present, also when
\(M=0\). At a coherent history every one of the 81 paths equals
\(E_{i+1,a}\), so every kernel potential is zero, with zero
derivative in all its fine and intermediate-coarse variables.

Let \(g_{\max}\) and \(g_{\min}\) be the maximum and minimum of
the actual kernel widths and the starting reference coupling
\(g_0\). The dimensionless physical scalar action is exactly
\[
 \frac{g_{\max}^2}{g_0^2}S_j^+(U_0)
       +\sum_{i=0}^{k-1}\frac{g_{\max}^2}{g_i^2}
                                  \sum_aV_{g_i,a}(U_{i+1},U_i).
\tag{2}
\]
Its exponential uses the factor \(g_{\max}^{-2}\). The complete
normalization multiplying it remains
\[
 \prod_{i=0}^{k-1}
       \left[\frac{e^{4/g_i^2}}{Z(4/g_i^2)}\right]^{4V_{i+1}}.
\tag{3}
\]
The complete Majorana polynomial, every physical source and
contact, the opposite fermionic reference term, and the incoming
interaction multiply this exact identity unchanged.

## 2. Relative plaquettes and the actual nine-face connector

At every level use the complete based relative plaquette
\[
       R_{i,p}=E_{i,p}^{-1}U_{i,p},\qquad
       S_W^{\rm rel}(E_i;U_i)=2\sum_p\|1-R_{i,p}\|^2.
\tag{4}
\]
Construct \(S_j^{+,{\rm rel}}(E_0;U_0)\) by replacing every
plaquette matrix by \(R_{0,p}\) in the original positive reference,
while retaining every connecting transport \(P_{x,z}(U_0)\).
Its exact local positive decomposition retains
\[
          \gamma S_W^{\rm rel}(E_0;U_0),\qquad
          \gamma=c/2,\qquad c=(2/\pi)^{12}/722.
\tag{5}
\]
Every relative positive atom vanishes at \(U_0=E_0\).
The same statements hold for its existing finite positive
localization. Its entire opposite tail remains in the
physical interaction with the original minus sign.

Consider one coarse plaquette in directions \(\mu<\nu\),
and its actual side-three fine loop \(T_p\).
The nine-face product orders the transverse rows as \(0,1,2\)
and the horizontal positions in each row as \(2,1,0\).
Each face is conjugated by the path first along the left
boundary to its row and then horizontally to its starting
corner. Adjacent cancellation gives the complete side-three
boundary without commuting any factors.

In this tile, all eight reference faces other than \((2,2)\)
are identity. The remaining reference face is precisely
\(E_{i+1,p}\), in the same retained root frame. The reference
transport to every corner is identity. The actual transport
to \((2,2)\), however, need not be identity: its transverse-first
path differs from the increasing-coordinate forest path.
Their loop is a \(2\)-by-\(2\) internal rectangle with four
faces, all having reference identity. Its exact ordered
filling and unitary telescoping give
\[
 \|P_{\rm corner}-1\|
 \le\sum_{\text{four internal faces}}
                              \|U_{i,f}-E_{i,f}\|.
\tag{6}
\]
No independent root rotation is removed in (6).

Replace the nine face matrices, one at a time, by their
reference values while keeping their actual conjugators.
The product that remains is
\(P_{\rm corner}E_{i+1,p}P_{\rm corner}^{-1}\). For
\(\delta_p=\|E_{i+1,p}-1\|\le2\),
\[
 \|P_{\rm corner}E_{i+1,p}P_{\rm corner}^{-1}-E_{i+1,p}\|
       \le2\delta_p\|P_{\rm corner}-1\|.
\tag{7}
\]
Thus the four internal faces in (6) receive coefficient
\(1+2\delta_p\), and the other five receive coefficient one.
The exact squared Cauchy bound is
\[
\begin{split}
 \|T_p-E_{i+1,p}\|^2
 &\le[4(1+2\delta_p)^2+5]
                   \sum_{\text{nine faces}}\|U_{i,f}-E_{i,f}\|^2\\
 &\le105\sum_{\text{nine faces}}\|U_{i,f}-E_{i,f}\|^2.
\end{split}
\tag{8}
\]
This uses the full noncommuting connector. Replacing it by its
reference value would omit (7).

The aligned nine-face tiles have column multiplicity at most
one on the cover, in each orientation. Periodic identification
retains all occurrences. In particular (6)--(8) include a
period-one terminal torus, where the reference upper-right
face can be the full coarse commutator.

## 3. Exact relative transfer and positive local atoms

All plaquettes in the original residual and averaged-path
fillings have reference identity: they cross at most one
boundary of a current three-cell. Therefore their same
noncommuting fillings hold with the relative distances (4).
With the source's actual \(T_a,P_{a,r},t_a,d_{ar},\ell_{ar}\)
and multiplicities \(m_{ar,f}\), this gives
\[
\begin{split}
 t_a^2&=\|T_a-U_{i+1,a}\|^2
       \le\frac4{81}\sum_rd_{ar}^2+V_{g_i,a},\\
 \sum_a t_a^2
       &\le28S_W^{\rm rel}(E_i;U_i)+\sum_aV_{g_i,a},\\
 \sum_{a,r}\ell_{ar}m_{ar,f}&\le1134.
\end{split}
\tag{9}
\]
The four-edge plaquette comparison retains the actual
coarse reference matrix:
\[
 \|U_{i+1,p}-E_{i+1,p}\|^2
 \le2\|T_p-E_{i+1,p}\|^2
                         +8\sum_{a\in\partial p}t_a^2.
\tag{10}
\]
Six plaquette occurrences per coarse edge and (8)--(10)
prove the exact transfer
\[
 S_W^{\rm rel}(E_{i+1};U_{i+1})
 \le2898S_W^{\rm rel}(E_i;U_i)+96\sum_aV_{g_i,a},
 \quad 2898=4(105/2)+96\cdot28 .
\tag{11}
\]

There is a complete local positive identity for the difference
in (11), not merely a summed estimate. Take the five lines of
equation (12) in the frozen fixed-group proof, with these exact
replacements:

- every fine plaquette distance is \(\|U_{i,f}-E_{i,f}\|^2\);
- every coarse plaquette distance is
  \(\|U_{i+1,p}-E_{i+1,p}\|^2\);
- every thin plaquette distance is \(\|T_p-E_{i+1,p}\|^2\);
- the nine-face bracket is
  \(105\sum_{\text{tile}}\|U_{i,f}-E_{i,f}\|^2
            -\|T_p-E_{i+1,p}\|^2\);
- its coefficient is four, and the final fine-plaquette
  coefficient is
\[
 5796-420\,\text{tile multiplicity}(f)
       -\frac{384}{81}\sum_{a,r}\ell_{ar}m_{ar,f}\ge0.
\tag{12}
\]
Indeed \(420+(384/81)1134=5796\). The four bracket coefficients
are \(2,4,96,384/81\), respectively. Expanding the brackets
cancels all thin-path and path-difference quantities and leaves
exactly the difference in (11). Each complete bracket is
nonnegative on the entire compact history and zero at the
curved coherent history.

Use the exact history allocation (14) of the frozen proof
with \(S_W\) replaced by \(S_W^{\rm rel}\),
\(2706\) replaced by \(2898\), and \(5412\) by \(5796\).
The remaining kernel coefficient is at least
\[
                 1-\frac12-\frac{96}{5796}
                            =\frac{467}{966}>0 .
\tag{13}
\]
At the terminal level \(R_{k,p}=1\), so its terminal relative
Wilson term is exactly zero. The one-step relative filling
decomposition, valid because its filling plaquettes have
reference identity, retains
\[
 \sum_{i=0}^{k-1}\frac{\gamma}{3408\,5796^i}
       \sum_{e\ {\rm nonforest}}
                   \|U_{i,e}-E(U_{i+1})_e\|^2 .
\tag{14}
\]
All coarse variables in (14) with \(i+1<k\) are still
integrated variables.

The original matrix ancestry telescopes exactly to
\(U_{i,e}-E_i{}_e\). Its length is at most \(k\); a relative
difference has at most \(\sum_{r=0}^{k-1}27^r\) descendants.
Use the same individual positive ancestry brackets and exact
leftover coefficients as in equations (17)--(22) of the frozen
proof. Their new common reserve is
\[
 2h_L^{\rm rel}\sum_{i,e}\|U_{i,e}-E_i{}_e\|^2,\qquad
 h_L^{\rm rel}=
 \frac{\gamma}{6816\,k^2\,156492^{\,k-1}}
 =\frac{(2/\pi)^{12}}{9842304\,k^2\,156492^{\,k-1}} .
\tag{15}
\]
Here \(156492=5796\cdot27\).
Every step is an exact redistribution into local nonnegative
atoms. Every excess coupling weight in (2) stays as a positive
relative reference or kernel atom. Consequently the complete
relative action has the reserve (15), uniformly in the
starting depth and volume, on every real terminal background.

## 4. The actual physical constant, linear term and compensation

Use the complete principal variables
\[
 U_{i,e}=E_i{}_e\exp(iv_{i,e}^a\sigma^a/2),
                       \qquad |v_{i,e}|\le2\pi .
\tag{16}
\]
The relative action is zero with zero first derivative at
\(v=0\). The physical action (2) instead has exact value
\((g_{\max}^2/g_0^2)S_j^+(E_0)\) and a generally nonzero
homogeneous fine-linear term. The kernels contribute neither
to this value nor to that force.

Subtract those two terms only in the auxiliary centered action.
They remain in the physical density as
\[
 \exp\!\left[-\frac{S_j^+(E_0)}{g_0^2}
             -\frac{(\nabla_{v_0}S_j^+)(E_0)\cdot v_0}{g_0^2}\right].
\tag{17}
\]
All fine-linear coefficients and all coarse coefficients of
(17) are retained. No smallness or stationary cancellation
is asserted for this factor.

The exact centered physical-relative errors occur only in
the starting reference. Use its direct finite positive word
list and \(C_{\rm fin}\) from equation (9) of the cited
all-depth relative centering theorem:
\[
 C_{\rm fin}=96(c+M^2)+144
       +12A^2T_3(e^{-\sigma_+})
       +3M^2V_N(4N+8)^2,\qquad V_N=(2N+3)^4 .
\tag{18}
\]
The constants \(A,M,N,\sigma_+\) and the exact length moment
\(T_3\) are the original finite-localization constants.
The companion [physical_coefficient_energy.md](physical_coefficient_energy.md)
states the full word list, actual supports and coarse Taylor
envelopes. On a real terminal field of plaquette chord at most
\(\delta\), each error has a proved coefficient times the
squared angles on its actual starting word, with the total
coefficient at any starting link at most
\[
                 \frac{g_{\max}^2}{g_0^2}C_{\rm fin}\delta .
\tag{19}
\]

Assume the explicit nonempty real domain
\[
 0\le\delta\le
 \min\left\{2,\,
       \frac{h_L^{\rm rel}g_0^2}
            {\pi^2g_{\max}^2C_{\rm fin}}\right\}.
\tag{20}
\]
Add each proved quadratic bound to its signed centered error,
and subtract exactly the same quadratic from half of (15).
The error plus its bound is nonnegative. The subtracted
on-site bracket is nonnegative because
\(\|1-e^{iv^a\sigma^a/2}\|^2\ge|v|^2/\pi^2\)
and (19)--(20) hold. At all other history levels the
subtraction is zero.

Expansion cancels these opposite quadratic terms exactly.
The centered physical action therefore has a finite local
nonnegative decomposition retaining
\[
                 h_L^{\rm rel}
                  \sum_{i,e}\|1-e^{iv_{i,e}^a\sigma^a/2}\|^2.
\tag{21}
\]
All its individual atoms have zero value and first derivative
at the coherent curved history. The complete fine-linear
factor (17) has not been absorbed into this assertion.

## 5. Curved upper precision and every allowed cut

The following sharper upper bound was contributed in independent
AI review by the scope-review agent and separately checked by
the coordinating GPT-6 Astra Pro agent. It does not use a
flat Fourier comparison.

At the coherent zero the relative curvature \(f_p\) vanishes.
Derivatives of every connecting transport multiply that zero.
With the source norm \(\|f\|_2^2=\operatorname{Tr}(f^2)/4\),
the derivative of \(f=-i(R-R^{-1})\) satisfies
\[
 \|f'_p\|_2^2
   =\frac12\left|\sum_{\text{four occurrences}}
                     \text{unitarily transported }v_e\right|^2
   \le2\sum_{e\in\partial p}|v_e|^2 .
\tag{22}
\]
Every complete edge has six plaquette occurrences. The transported
convolution with coefficients \(a_z\) has norm at most the
original absolute sum bound \(M\): each individual translated
unitary transport is an isometry on the full real field.
The Hessian of the square supplies factor two. Consequently
\[
           0\le H_{{\rm rel},{\rm start}}
                             \le24(c+M^2)I .
\tag{23}
\]
The relative quartic has zero Hessian. The finite positive
localization obeys the same upper bound because its omitted
relative atoms have positive Hessians at this common zero.

The physical-minus-relative centered remainder (19) changes
the complete Hessian by at most \(2C_{\rm fin}\delta\) before
the displayed starting coupling weight. This follows by
applying its homogeneous quadratic estimate to every full
real tangent vector and differentiating twice at zero.
For the kernels, (1) at its coherent zero gives exactly the
same upper quadratic estimate as in the frozen proof:
one level costs \(2\|A_{i+1}\|^2+(2/9)\|A_i\|^2\).
All three adjoint coordinates and all paths are present,
and \(A_k=0\). Their complete history sum costs \(20/9\).

Thus the actual coherent physical Hessian and every positive
cut from the compensated decomposition (21) satisfy
\[
 \frac{h_L^{\rm rel}}2 I
       \le H_{\rm history}^{\rm cut}
       \le H_{\rm history}
       \le B_L^{\rm curved}I,\qquad
 B_L^{\rm curved}
 =\frac{g_{\max}^2}{g_{\min}^2}
       \left[24(c+M^2)+2C_{\rm fin}\delta+\frac{20}{9}\right].
\tag{24}
\]
The cut is extended by the retained on-site Hessian on
removed coordinates when matrices of different sizes are
compared. Affine subtraction in section 4 does not change
this Hessian. The physical unrescaled gap is
\(h_L^{\rm rel}/(2g_{\max}^2)\).

For unequal running couplings, the domain (20) retains the
ratio \(g_{\max}^2/g_0^2\), and the upper bound retains
\(g_{\max}^2/g_{\min}^2\). A domain uniform over such
ratios is not asserted without a bound on them. With equal
widths the constants are uniform in the starting depth.

## 6. Original supports, ranks and forest costs

For finite collars use the actual finite initial positive
localization, including its complete core. All centered
compensation words keep their actual supports. The exactly
retained long tail stays outside the finite cut. The global
uncut assertions also hold for the full reference: use
the same direct positive core and complete pair list,
whose infinite tail is absolutely summable and is still
dominated by \(C_{\rm fin}\). This does not turn its
unbounded supports into a finite collar.

Every newly deleted positive atom keeps its complete original
fine and intermediate-history footprint. Let \(J\) consist
of the terminal \(L\)-cells covering those footprints.
Each such cell has exactly \(732(81^k-1)/80\) real
nonforest coordinates across the complete history. Hence
\[
       \operatorname{rank}V
           \le \frac{732(81^k-1)}{80}|J|.
\tag{25}
\]
This is the rank of the actual removed positive Hessian
sum. Later covariance, fermionic or source supports cannot
enlarge it.

Group touching original removed-atom footprints into their
connected overlap components before forming the Gaussian
forest blocks. On these disjoint blocks \(V\) is block
diagonal. Put
\[
 p=1+\frac{h_L^{\rm rel}}{4B_L^{\rm curved}}.
\tag{26}
\]
The full and cut bounds (24) give
\(H-pV\ge h_L^{\rm rel}I/4\).
The block-diagonal comparison and positive covariance
block multiplication used in the frozen proof then give,
for every such forest interpolation,
\[
 \boxed{C_T^{-1}-pV\ge\frac{h_L^{\rm rel}}4 I,}
 \qquad
 \mathbb E_{C_T}e^{p\phi^TV\phi/2}
 \le
       \left(\frac{4B_L^{\rm curved}}{h_L^{\rm rel}}\right)^{
                                            \operatorname{rank}V/2}.
\tag{27}
\]
The common Gaussian variable is scaled by \(g_{\max}\).
No exterior-volume factor or later source-support factor
enters (27).

## 7. Proven scope and remaining physical obligations

Equations (8)--(15) prove the full relative positive
decomposition on every real compact terminal field.
Equations (17)--(24) prove the physical coherently
centered positive cuts on the explicit intrinsic curvature
domain (20), with every physical affine term kept.
Equations (25)--(27) are complete cut-precision and
Gaussian forest bounds on the original history variables.

An actual stationary-centered compact theorem additionally
requires the full coupled stationary solution, its common
analytic radius and connected support norm, and the exact
multiplicative displacement and its global compensation.
The coherent force in (17) is generally nonzero. These
obligations are not supplied by a one-step stationary
theorem, a flat intermediate tube, or a pointwise real
coarse estimate.

The actual generated scalar output must still satisfy the
next admitted input conditions with its complete vacuum
value and source hierarchy. The companion proves coefficient
energy bounds for the specified physical-relative reference
errors only. No C15, C16 or score change follows from this
bounded result.
