# Complete signed trial interference and the clover integrability obstruction

30 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension.
Input PR #239, dd7e11c123c06a6d04a54d472648f33054741565;
tree 5c256ff2f6a82e277b54bfe3851b45d70871029d.
Original Wilson–Majorana B08.3, Issue 149, task cliff40-15.

The quadratic transfer direction cancels the common coincident-contact
trace before the thermal centered difference. Its remaining signed
interference is an exact four-separation integral of the complete
original electric–magnetic source polynomial. A center pairing keeps
the full Wilson sinh factor; it does not give the integral a sign.

A separate exact source calculation excludes a scalar-potential
commutator reduction of the magnetic source, even after its full
Clifford rotation. The complete flat-field mixed-derivative defect,
summed over all spatial sites, directions and colors, has squared
tensor norm \(9N^3\). Its full Fourier value at an admitted character
has squared tensor norm \(81/4\). These are tangent tensor norms of
the original clover, not physical thermal derivative norms.

The author derived the contact cancellation, full Haar reduction
and scalar-potential obstruction. The coordinator /root independently
checked the four-leaf phases, proposed reporting the whole contracted
defect and checked its all-momentum sum. Distinct review is recorded
separately. No positive variational margin is claimed.

## 1. Complete source and trial conventions

Keep
\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,\quad
\beta_N=4\log N,\quad J=\lceil64\log N\rceil-2.
\tag{1}
\]
All transfer powers below use this same \(T,\beta_N,m\) and the
original \(Z_N\). Extra powers belong to the auxiliary trial; no
different-period regulator or partition replaces the original one.

Use the inherited full middle notation
\[
\begin{aligned}
\widehat{\chi^E}_a
&=\frac1{\beta_N}\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
(F_m^{\mathrm{can}})^{-1/2}
\{D_i^j,F_m^{\mathrm{can}}[\lambda_b^j(x)]\}
(F_m^{\mathrm{can}})^{-1/2},\\
\widehat{\chi^B}_a
&=(F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}\!\left[\sum_x\chi^B(x)\right]_a
(F_m^{\mathrm{can}})^{-1/2},\\
T_{\chi^E_a}&=T\widehat{\chi^E}_aT,\qquad
T_{\chi^B_a}=T\widehat{\chi^B}_aT,\qquad
D_i^j=L^j_{(x,i)}+R^j_{(x-e_i,i)} .
\end{aligned}
\tag{2}
\]
These are the [original temporal-clover mark](inputs/complete_temporal_clover_commutator.md)
and [full canonical source map](inputs/source_transfer_theorem.md).
Both electric orders, every source/density derivative and every
cubic contact remain. The magnetic source contains all four leaves
and all original spatial/color/spinor sums.

The requested polynomial trial direction is
\[
H_a-T_{\chi^E_a}=e^{-80N^3}[T,[T,T_{\chi^E_a}]].
\tag{3}
\]
The two explicit trials are
\(T_{\chi^E_a}\mathbin{\pm}e^{-80N^3}[T,[T,T_{\chi^E_a}]]\),
with their displayed signs; \(H_a\) denotes the plus choice.
The subscript \(D\) denotes the inherited complete two-arc centered
derivative Gram on entire two-step mark columns, with denominator
\(N^3Z_N\). The signed term required by the variational trial is
\(\operatorname{Re}\langle H-T_{\chi^E},T_{\chi^B}\rangle_D\).
The companion trial component gives its complete norm and upper
estimates. This note keeps its signed source contraction.

## 2. Exact sewn difference and earlier contact cancellation

Expanding the three terms in (3), and using cyclicity without moving
a source through a transfer, gives the ordinary mixed pairing as the
following three terms with coefficients \(1,-2,1\):
\[
\begin{aligned}
\frac{e^{-80N^3}}{N^3Z_N}\operatorname{Re}
\sum_a\operatorname{Tr}_{\mathrm{physical}}\Big[
&T^{N-t}T_{\chi^E_a}^\dagger T^{t-2}T_{\chi^B_a}\\
&-2T^{N-t-1}T_{\chi^E_a}^\dagger T^{t-1}T_{\chi^B_a}\\
&+T^{N-t-2}T_{\chi^E_a}^\dagger T^tT_{\chi^B_a}
\Big].
\end{aligned}
\tag{4}
\]
There are exactly \(N+2\) original transfer factors after opening the
two complete marks. For any one of the three separations \(s=t,t+1,t+2\),
the full real pairing satisfies
\[
\begin{aligned}
&2\operatorname{Re}\sum_a
\operatorname{Tr}_{\mathrm{physical}}\!
[T^{N+2-s}\widehat{\chi^E}_a^\dagger
 T^s\widehat{\chi^B}_a]\\
={}&\operatorname{Tr}_{\mathrm{physical}}\!
\left[T^{N+2}\sum_a
(\widehat{\chi^E}_a^\dagger\widehat{\chi^B}_a+
 \widehat{\chi^B}_a^\dagger\widehat{\chi^E}_a)\right]\\
&+\sum_a\operatorname{Tr}_{\mathrm{physical}}\!
\left[T^{N+2-s}
\left(\widehat{\chi^E}_a^\dagger[T^s,\widehat{\chi^B}_a]
+\widehat{\chi^B}_a^\dagger[T^s,\widehat{\chi^E}_a]\right)\right].
\end{aligned}
\tag{5}
\]
The first trace contains precisely the entire quadratic contact of
the [complete contact theorem](inputs/complete_electric_magnetic_contact.md).
Its density/source orders and scalar canonical contact are unchanged.
Its coefficient in (4) is \(1-2+1=0\). Thus it cancels already in the
filtered ordinary pairing. For the unfiltered pairing it cancels
only after the thermal centered difference, as in the inherited
theorem. Both surviving ordered commutators in (5) remain.

Applying the centered derivative to (4) gives exactly
\[
\boxed{\begin{aligned}
\operatorname{Re}\langle H-T_{\chi^E},T_{\chi^B}\rangle_D
={}&\frac{e^{-80N^3}}{N^3Z_N}
\operatorname{Re}\sum_a\operatorname{Tr}_{\mathrm{physical}}\Big[
 \tfrac12T^{N-t+1}T_{\chi^E_a}^\dagger T^{t-3}T_{\chi^B_a}\\
&\quad-T^{N-t}T_{\chi^E_a}^\dagger T^{t-2}T_{\chi^B_a}\\
&\quad+T^{N-t-2}T_{\chi^E_a}^\dagger T^tT_{\chi^B_a}\\
&\quad-\tfrac12T^{N-t-3}T_{\chi^E_a}^\dagger T^{t+1}T_{\chi^B_a}
\Big].
\end{aligned}}
\tag{6}
\]
The four separations are \(t-1,t,t+2,t+3\), with coefficients
\(1/2,-1,1,-1/2\). Every power is positive in the prescribed family.
In each term, twice its real part is the sum of that displayed order
and the order with \(T_{\chi^E_a}^\dagger,T_{\chi^B_a}\) replaced by
\(T_{\chi^B_a}^\dagger,T_{\chi^E_a}\), at exactly the same two powers.
Equation (6) therefore includes both ordered real products.
The entire ordered kernels remain those of the
[full propagated-commutator theorem](inputs/full_density_propagated_commutators.md);
no coefficient bound there is substituted for their signed pairing.

Equations (5)–(6) do not replace the complete signed mixed trace by
the norm of either commutator. Every equal-momentum sector of the
physical transfer remains, and products of these quantities retain
independent physical histories and momenta.

## 3. Complete Haar integration by parts and Wilson pairing

At the electric middle slice, let \(W,U,V\) be the consecutive
complete original spatial gauge arguments. Haar skew-adjointness
gives the following matrix-valued identity before contraction with
the entire remaining magnetic arc:
\[
\begin{aligned}
&\int dU\,K(W,U)
\{D_i^j,v(U)F_m^{\mathrm{can}}[\lambda_b^j(x)](U)\}K(U,V)\\
={}&\int dU\,K(W,U)\,
v(U)F_m^{\mathrm{can}}[\lambda_b^j(x)](U)\,K(U,V)\\
&\hspace{38pt}\times
\left[D_{i,U}^j\log K(U,V)-D_{i,U}^j\log K(W,U)\right].
\end{aligned}
\tag{7}
\]
To check every coefficient, expand the anticommutator as the
derivative of its whole coefficient plus twice that coefficient
times the subsequent derivative. Integrating the first derivative
by parts leaves one derivative on the right kernel and minus one
on the left kernel. No derivative of the density or source has been
discarded; both were included before that exact integration.

For \(e=(x,i)\), \(b=(x-e_i,i)\), the bracket in (7), divided by
\(\beta_N\), is the full original temporal-clover coefficient
\[
-\frac12\operatorname{tr}_{\mathbf2}\!
\left[T_j\left(
V_eU_e^{-1}+U_eW_e^{-1}
+U_b^{-1}V_b+W_b^{-1}U_b\right)\right].
\tag{8}
\]
All four oriented terms occur. This calculation fixes the relative
minus sign of the two kernel derivatives; treating them as a sum
would change the electric insertion. All original canonical source
orders in (7) remain.

The four terms of (6) now share one complete history with \(N+2\)
copies of the original transfer. At fixed \(\beta_N,m\), their
finite Berezin coefficient contains exactly
\[
\operatorname{Re}\sum_{x,y,a}
(\chi^E_a(x,0))^\Theta
\left[
\tfrac12\chi^B_a(y,t-1)-\chi^B_a(y,t)
+\chi^B_a(y,t+2)-\tfrac12\chi^B_a(y,t+3)
\right],
\tag{9}
\]
inside the full original Majorana Gaussian integral for those
transfer copies. The superscript \(\Theta\) is the original coherent
reflection/adjoint from the source theorem. The spatial sums and
every spinor output are explicit. The full finite Berezin integral
is a Pfaffian source polynomial, including singular charts; no
background fermion inverse is introduced. The original temporal
holonomy integration is retained. The overall factor is
\(e^{-80N^3}/(N^3Z_N)\), never division by a partition with
\(N+2\) in its subscript.

A center change gives an exact common-weight reduction of this
signed interference. Multiply every spatial link on slices \(1\)
and \(N+1\) of the auxiliary history by \(-I_2\). Every temporal
link and temporal spin-structure sign is unchanged. Exactly the
temporal plaquettes across starts \(N,N+1,0,1\) change sign:
there are \(12N^3\) such plaquettes. Every spatial plaquette and
every adjoint transport remain unchanged. All four electric leaves
at slice zero reverse; all magnetic clovers in (9) remain unchanged.
Consequently the entire real Berezin coefficient in (9) is odd.

Haar averaging with this original link change therefore replaces
the Wilson factor, inside the complete interference integral, by
\[
\boxed{
\left[\prod_{\substack{p\ \mathrm{outside}\\
\mathrm{temporal}(N,N+1),\ \mathrm{temporal}(N+1,0),\\
\mathrm{temporal}(0,1),\ \mathrm{temporal}(1,2)}}
e^{-\beta_N(1-x_p)}\right]
e^{-12\beta_NN^3}
\sinh\!\left(
\beta_N
\sum_{\substack{p\ \mathrm{in\ those}\\
\mathrm{four\ complete\ temporal\ slabs}}}x_p\right).
}
\tag{10}
\]
Here \(x_p=\operatorname{tr}_{\mathbf2}(U_p)/2\), as in the original
Wilson action. All omitted-from-the-sinh plaquettes are present in
the product displayed before it. Equation (10) is an identity only
under the full odd-source integral; it is not a pointwise equality
of positive weights.

This is the same full center-pairing mechanism as the
[inherited actual-source identity](inputs/complete_electric_center_pairing.md),
now applied jointly to all four auxiliary separations. It preserves
the whole adjoint Majorana matrix and every Pfaffian coefficient.
The source coefficient and the Wilson sinh remain signed. Their
correlation has not been evaluated. The vanishing unweighted Haar
integral of that odd coefficient does not determine (6).

## 4. A concrete scalar-potential reduction is impossible

Consider a real twice differentiable scalar gauge multiplication
\(f\), tested only as a possible commutator representation. It is
not a replacement physical source. Since it commutes with every
canonical coefficient, the full expression (2) gives exactly
\[
[\widehat{\chi^E}_a,f]
=\frac2{\beta_N}\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\widehat{\lambda_b^j(x)}\,D_i^jf .
\tag{11}
\]
Every multiplication/contact term in (2) commutes with \(f\);
both derivative orders supply the factor two. The density and
its cubic contacts have not been dropped from the original mark.

The full original Clifford product satisfies, with
\(\epsilon_{123}=1\),
\[
(\gamma_0\gamma_1\gamma_2\gamma_3)\gamma_k\gamma_l
=-\sum_{i=1}^3\epsilon_{ikl}\gamma_0\gamma_i
\qquad(k<l).
\tag{12}
\]
Thus a scalar-potential identity
\[
[\widehat{\chi^E}_a,f]
=-(\gamma_0\gamma_1\gamma_2\gamma_3)_{ab}\widehat{\chi^B}_b
\tag{13}
\]
would require, for all original sites, directions and colors,
\[
D_i^cf=\frac{\beta_N}{2}\sum_{k<l}\epsilon_{ikl}F_{kl}^{\,c}(x).
\tag{14}
\]
This coefficient implication uses the exact
[complete-source coercivity](inputs/exact_full_density_electric_car.md):
the four-spinor square of a complete real electric coefficient array
is \(2\sum_i h_i^TB_m^{-1}h_i I\), bounded below by
\(2\sum_i\|h_i\|^2/(m+7)\).
All spatial/color coefficients and both canonical orders occur.
Hence a zero full source has zero full coefficient array; no
selection of its components is being assumed.

For distinct spatial directions the two endpoint derivatives commute,
even at different sites, because they act on different link directions.
The necessary mixed-derivative equality following from (14) fails.
The complete four-leaf curvature from the
[original current convention](inputs/current_and_ward.md), linearized
at the identity link field, gives for every original spatial character
\(p_i=2\pi n_i/N\):
\[
\begin{aligned}
\sum_y e^{ip\cdot(y-x)}
D_{j,y}^{\,d}F_{kl}^{\,c}(x)\big|_{U=I}
=i\delta_{cd}\big[
\delta_{jl}(1+\cos p_l)\sin p_k
-\delta_{jk}(1+\cos p_k)\sin p_l\big].
\end{aligned}
\tag{15}
\]
This includes the outgoing and incoming endpoint phases and every
clover leaf. In particular the outgoing/incoming factor
\(1+e^{ip_j}\) multiplies the leaf factor \(1+e^{-ip_j}\);
neither phase can be dropped.

Taking the first derivative of the right side of (14) and subtracting
the exchanged derivative gives, before the common factor \(\beta_N/2\),
the full spatial/color Fourier tensor
\[
\boxed{
i\delta_{cd}\sum_{k=1}^3
\epsilon_{ikj}(\cos p_j-\cos p_i)\sin p_k .
}
\tag{16}
\]
The transpose exchange includes \(p\mapsto-p\). Formula (16) is
the resulting full tensor, not a selected physical momentum state.

At the admitted character \(p=(2\pi/3,0,2\pi/3)\) its complete
spatial matrix is
\[
\frac{3i\sqrt3}{4}
\begin{pmatrix}
0&-1&0\\
-1&0&1\\
0&1&0
\end{pmatrix},
\tag{17}
\]
tensored with the full three-color identity. Its full squared
matrix norm is
\[
3\cdot4\cdot\frac{27}{16}=\frac{81}{4}.
\tag{18}
\]
More strongly, summing the squared tensor over every original
momentum, direction and color gives exactly
\[
\boxed{
\sum_{p}\sum_{i,j,c,d}
\left|
i\delta_{cd}\sum_k
\epsilon_{ikj}(\cos p_j-\cos p_i)\sin p_k
\right|^2
=9N^3 .
}
\tag{19}
\]
Indeed each of the six ordered distinct direction pairs contributes
the product of the complete character averages
\(\langle(\cos p_j-\cos p_i)^2\rangle=1\) and
\(\langle\sin^2p_k\rangle=1/2\); the full color contraction is three.
All nonconstant Laurent frequencies have magnitude at most two,
so no frequency aliases to zero at any original \(N\ge36\).
The real-space sum over all two site labels has the same value
by the complete Fourier character identity.

Equations (16)–(19) contradict the necessary commuting derivatives
of a \(C^2\) scalar potential already in a neighborhood of the
identity field. The contradiction holds for every original mass
and \(\beta_N>0\), with the same full source map. It excludes
(13), and also its negative, as an exact scalar-potential route.
The flat field is an evaluation point for a necessary operator
identity, not a replacement gauge law or a thermal witness.

## 5. Remaining signed comparison

The contact cancellation in (5), exact Haar form (7)–(10), and
scalar-potential obstruction do not prove that the variational
trial fails. They leave precisely the signed physical interference
(6), with both surviving ordered commutators, to be controlled.
The obstruction excludes only the specified scalar multiplication
commutator identity; it does not exclude other operator identities
or a direct integrated positive estimate.

No positive variational excess, physical signed endpoint bracket,
determinant margin or original small-ratio family is established.
The actual \(N^3Z_Nc_2(t)\), all Pfaffian polynomials and singular
charts, all electric/magnetic source coefficients, source/density/
Wilson/cubic contacts, both arcs and independent histories are
unchanged. Ward and ledger remain unchanged. Reviewed score:
\(1011/25=40.44\). New completion credit: zero.

## Exact verification

One primary exact algebra group verifies the three sewn products,
all four centered-difference coefficients, both noncommuting
contact remainders and the full Haar product rule. It independently
enumerates every edge in all four original clover leaves, includes
both endpoint phases, constructs the whole spatial/color tensor,
and verifies (18)–(19), with periodic real-space checks at \(N=36,39\).
It also verifies the complete Clifford identity and the four-slab
center geometry for every filtered source location.

These finite checks establish their exact algebraic statements;
they evaluate no interacting physical center. All inherited full
inputs are byte matched to the fresh PR #239 tree. The default
verifier recomputes and exactly checks its frozen receipt.

Signed: ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension.

