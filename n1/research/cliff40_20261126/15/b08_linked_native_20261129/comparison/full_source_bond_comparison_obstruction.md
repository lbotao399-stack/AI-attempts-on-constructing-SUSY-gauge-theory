# Complete-source obstruction to a conditional electric-bond comparison

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/linked_comparison.
Task cliff40-15, original Wilson--Majorana B08.3.
Input PR 212, commit aadf154f3f196d5ba04925707a48645b90bbc83a,
tree f6f28c28b150fcd827329b49a84d26d7659775fb.

**New diagnostic.** For every original admitted N and m and every
beta at least four, an explicit admissible conditioning of the other
links makes the paired outgoing and incoming electric contribution
of one original bond vanish after complete selected-bond integration,
while its paired native remainder is nonzero. The complete density,
all original modes and both coherent orders remain. Every proposed
finite uniform conditional norm comparison fails on an open set
of conditioning links, of positive product Haar measure.

This concerns a local comparison. It neither establishes nor
disproves the signed bound at the full physical denominator
N^3 Z_N c_2(t). The already proved source matching and degree-thirteen
integration are inputs and are not repeated. PR 211 is not imported.

## 1. Both contributions of the same original bond

Keep 3|N, N>=36, t=N/3, |m|<=1/2592 and beta>=4.
Fix the positive central bond e=(x,i). In the original spatial sum
it occurs as outgoing at x and incoming at x+e_i.
The original source spinor b remains unchanged.

The paired native integrand from [1, equation (8)], before its
unchanged original Clifford contraction, is
\[
\begin{aligned}
&\frac12\sum_j\operatorname{tr}_{\mathbf2}\!\left[
T_j\left\{V_eU_e^{-1}-\frac{I_2(\beta)}{I_1(\beta)}
(W_eU_e^{-1}+V_eW_e^{-1})\right\}\right]
F_m^{\mathrm{can}}[\lambda_b^j(x)](W)\\
&+\frac12\sum_j\operatorname{tr}_{\mathbf2}\!\left[
T_j\left\{U_e^{-1}V_e-\frac{I_2(\beta)}{I_1(\beta)}
(U_e^{-1}W_e+W_e^{-1}V_e)\right\}\right]
F_m^{\mathrm{can}}[\lambda_b^j(x+e_i)](W).
\end{aligned}\tag{1}
\]
The paired electric integrand from [1, equation (10)] is
\[
\begin{aligned}
&-\frac12\sum_j\operatorname{tr}_{\mathbf2}
[T_j(W_eU_e^{-1}+V_eW_e^{-1})]\,
F_m^{\mathrm{can}}[\lambda_b^j(x)](W)\\
&-\frac12\sum_j\operatorname{tr}_{\mathbf2}
[T_j(U_e^{-1}W_e+W_e^{-1}V_e)]\,
F_m^{\mathrm{can}}[\lambda_b^j(x+e_i)](W).
\end{aligned}\tag{2}
\]
Both are integrated with the two temporal Wilson factors and the
four spatial plaquette factors containing e. All remaining scalar
factors are independent of W_e and stay as common strictly positive
factors. The original endpoint densities are retained.

## 2. Explicit zero total staple with nonzero long curvature

Choose
\[
U_e=I,\qquad V_e=i\sigma_3,
\qquad\text{four spatial staples:}\quad
-I,\ -i\sigma_3,\ I,\ -I .
\tag{3}
\]
Their sum is exactly -I-i sigma_3 = -U_e-V_e.

This is an original-lattice assignment. For the two distinct spatial
directions j,k different from i, set the transverse links in all four
staple paths to I and set
\[
W_{x+e_j,i}=-I,\quad W_{x-e_j,i}=-i\sigma_3,\quad
W_{x+e_k,i}=I,\quad W_{x-e_k,i}=-I .
\tag{4}
\]
The forward and backward original staples are
\[
W_{x,j}W_{x+e_j,i}W_{x+e_i,j}^{-1},
\qquad
W_{x-e_j,j}^{-1}W_{x-e_j,i}W_{x-e_j+e_i,j}.
\]
They realize (3) for each direction. All four parallel links are
distinct from each other and from e at every admitted N, including
periodic seams and odd N. All unmentioned central links may be I.
Earlier and later spatial configurations independently admit (3).

The complete six-factor identity already proved in [2, equations
(7)--(8)] gives, for every W_e,
\[
\begin{aligned}
&e^{-\beta(1-\operatorname{tr}(U_e^{-1}W_e)/2)}
 e^{-\beta(1-\operatorname{tr}(W_e^{-1}V_e)/2)}
 \prod_{\substack{p\ {\mathrm{spatial}}\\p\ni e}}
 e^{-\beta(1-\operatorname{tr}W_p/2)}
=e^{-6\beta}.
\end{aligned}\tag{5}
\]
There is no limit in beta. In particular (5) holds at beta_N=4 log N.
Both long curvatures are nonzero:
\[
V_eU_e^{-1}=U_e^{-1}V_e=i\sigma_3,\qquad
\operatorname{tr}_{\mathbf2}(T_j i\sigma_3)=\delta_{j3}.
\tag{6}
\]
This evaluates the original full color sum; it does not remove modes.

## 3. Center parity of the entire source, in both orders

The full Wilson spatial hopping uses the adjoint link, so
\[
\operatorname{Ad}(-W_e)=\operatorname{Ad}(W_e).
\tag{7}
\]
Every entry of the complete B_m and A_can is unchanged. Therefore
\[
\begin{aligned}
F_m^{\mathrm{can}}(-W_e)&=F_m^{\mathrm{can}}(W_e),\\
c_b^j(x)F_m^{\mathrm{can}}(-W_e)&=
c_b^j(x)F_m^{\mathrm{can}}(W_e),\\
F_m^{\mathrm{can}}(-W_e)c_b^{j\dagger}(x)&=
F_m^{\mathrm{can}}(W_e)c_b^{j\dagger}(x).
\end{aligned}\tag{8}
\]
The same holds at x+e_i. Here b in the canonical row labels either of
the two original canonical spinor positions; the original four-row
Majorana dictionary is retained. Its gauge-independent permutation
and signs [3, equation (18); 4, equations (4)--(8)] make every complete
Majorana source in (1)--(2) center-even. The density is not frozen.

Each adjacent coefficient in (2) is center-odd because both W_e
and W_e^{-1} change sign. Haar measure is center-invariant.
Consequently
\[
\begin{aligned}
&\int dW_e\,\sum_j\operatorname{tr}_{\mathbf2}
[T_j(W_eU_e^{-1}+V_eW_e^{-1})]\,
F_m^{\mathrm{can}}[\lambda_b^j(x)](W)=0,\\
&\int dW_e\,\sum_j\operatorname{tr}_{\mathbf2}
[T_j(U_e^{-1}W_e+W_e^{-1}V_e)]\,
F_m^{\mathrm{can}}[\lambda_b^j(x+e_i)](W)=0.
\end{aligned}\tag{9}
\]
Together with (5), these are exact zeros of the complete paired
electric-bond integral, in both coherent orders. This is parity of
the full source, not isolated constant-source centering.

## 4. The paired native source is nonzero on the complete Fock space

Equations (6) and (9) turn the selected integral of (1) into
\[
\frac{e^{-6\beta}}2\int dW_e\,
F_m^{\mathrm{can}}[\lambda_b^3(x)+\lambda_b^3(x+e_i)](W).
\tag{10}
\]
For either original canonical spinor position, its two coherent
orders are exactly
\[
\begin{aligned}
&\frac{e^{-6\beta}}2
(c_b^3(x)+c_b^3(x+e_i))
\int dW_e\,F_m^{\mathrm{can}}(W),\\
&\frac{e^{-6\beta}}2
\left(\int dW_e\,F_m^{\mathrm{can}}(W)\right)
(c_b^{3\dagger}(x)+c_b^{3\dagger}(x+e_i)).
\end{aligned}\tag{11}
\]
All 2^(6N^3) original Fock occupations remain. The complete original
density bound [5, equation (5)] gives
\[
\int dW_e\,F_m^{\mathrm{can}}(W)\ge e^{-24N^3}I.
\tag{12}
\]
The full canonical anticommutation relations at distinct endpoints give
\[
\begin{aligned}
&(c_b^3(x)+c_b^3(x+e_i))^2=0,\\
&\{c_b^3(x)+c_b^3(x+e_i),
c_b^{3\dagger}(x)+c_b^{3\dagger}(x+e_i)\}=2I,\\
&\|c_b^3(x)+c_b^3(x+e_i)\|=\sqrt2.
\end{aligned}\tag{13}
\]
The bounded inverse of the finite positive matrix in (12), or its
least singular value, therefore gives for each row in (11)
\[
\|\text{complete row in (11)}\|
\ge\frac{e^{-6\beta}}2\,e^{-24N^3}\sqrt2
=\frac{e^{-6\beta-24N^3}}{\sqrt2}>0.
\tag{14}
\]
No inverse thermal transfer or original Dirac matrix occurs. Both
canonical spinor positions and both orders stay in the invertible
original Majorana dictionary. Its original unitary gamma_0 gamma_i
contraction preserves nonzero complete columns. Restoring the common
positive scalar factors and both invertible endpoint densities
preserves the zero electric mark and nonzero native mark.

## 5. Open-set failure, with the physical boundary explicit

For fixed N,m,beta, the two conditional matrix-valued integrals are
continuous in every conditioning link: the full Fock density is
continuous and the integrated group is compact. At (3)--(4) the
electric norm is zero and the native norm is strictly positive.
For any proposed finite nonnegative comparison constant, continuity
therefore provides an open neighborhood where the native norm exceeds
that constant times the electric norm. Every nonempty open set in the
finite original product of compact link groups has positive product
Haar measure. Failure is not confined to a zero-measure staple locus.

Either the complete four-row operator norm or the complete finite-Fock
Hilbert--Schmidt norm has this property. It rules out uniform
pointwise conditional domination by this paired electric bond mark,
including a claimed domination based only on finite source degree.

It does not rule out a nonlocal operator comparison, cancellation
with other bonds, or signed control after the remaining original
gauge integrations. The complete magnetic current and other bond
terms are not deleted from the physical problem. Its denominator is
still exactly
\[
N^3Z_Nc_2(t)=\sum_a
\left\|T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2.
\tag{15}
\]
No vanishing, negativity or unboundedness is claimed for (15) or
for the actual signed native pairing divided by (15).
Positive product Haar measure of the conditioning neighborhood is
not a positive contribution to the signed physical functional.
Both original arcs, source orders, complete Pfaffian/source terms
and electric/magnetic interference remain obligations of that
physical comparison.

## 6. Checks and immutable sources

Three exact groups check center parity of the complete adjoint
hopping and both curvature orders; explicit original staples at
admitted even/odd periods and periodic seams; and the full twelve-mode
endpoint CAR algebra on all 4096 occupations, both orders and all
six spin/color rows. No interacting physical integral is executed.
Arbitrary admitted-period validity is proved above. No scored leaf
or new completion credit is claimed.

Sources are pinned to the input commit in source_registry.json.
Paths below are relative to n1/research/cliff40_20261126/15 except
the explicitly full repository path.

1. b08_connected_ward_20261129/haar/native_ordered_kernel_pairing.md,
   equations (8), (10), (12).
2. b08_native_transport_20261129/kernel/native_full_source_one_link_reduction.md,
   equations (7)--(8).
3. n1/research/intrinsic_covariance_20261125/local_mass_sources.md,
   equation (18).
4. b08_ordered_current_20261129/thermal/inputs/source_transfer_theorem.md,
   equations (4)--(8).
5. b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md,
   equation (5).

Signed: ChatGPT, GPT-6 Astra Pro, /root/linked_comparison.

