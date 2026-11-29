# Exact one-link elimination of the native full-source electric remainder

29 November 2026, UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, /root/native_kernel_transport. The coordinating /root
agent independently co-derived the sharper full Wilson-hop rank bound
in section 2. Task cliff40-15,
Issue 149, Wilson--Majorana B08.3. Input PR 210, commit
3d430b5561cab427eca7bbcd63b22c6b84837241, tree
acd59d515a3094dd208c9153ff016c16d85e080f.
Output scope: b08_native_transport_20261129/kernel.
This packet does not edit the mass-response lane, the ledger or acceptance.

**Proved reduction.** In each outgoing and incoming summand of the
actual native electric remainder, its complete intermediate one-link
integral is a finite matrix differential expression of order at most
13 applied to the entire function in (5). The evaluation point contains
both temporal endpoint links and all four spatial staples. The complete
canonical fermion density and both coherent source orders are retained.
The identity may be inserted at the original thermal cut without changing
either arc or the full electric/magnetic current in the other argument.

There is no new signed relative estimate. The remaining integral and
its actual complete-current denominator still require comparison.

## 1. Fixed input, normalization and source dictionary

Keep the original domain
\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta\ge4.
\]
The input native remainder is exactly equation (8) of [1], including its
positive factor one half, both bond orientations and the adjacent
subtraction coefficient \(I_2(\beta)/I_1(\beta)\). Its endpoint densities
are \((vF_m^{\mathrm{can}})(U)^{1/2}\) and
\((vF_m^{\mathrm{can}})(V)^{1/2}\). The original intermediate source is
\(v(W)F_m^{\mathrm{can}}[\lambda_b^j(x)](W)\). The original source spinor
index \(b\) is distinct from the incoming bond label \(b=(x-e_i,i)\).

The complete canonical density, on all \(6N^3\) complex modes, is [2,
equation (1); 3, equations (1), (7)]
\[
\begin{aligned}
B_m&=(m+4)I-\frac12\sum_{i=1}^{3}(T_i+T_i^\dagger),\\
A_{\mathrm{can}}&=\frac{i}{2}\sum_{i=1}^{3}
                     (\epsilon\sigma_i)(T_i-T_i^\dagger),\\
F_m^{\mathrm{can}}
&=e^{-c^TA_{\mathrm{can}}c/2}\,
  \det B_m\,\Gamma(B_m^{-1})\,
  e^{-c^\dagger A_{\mathrm{can}}^\dagger(c^\dagger)^T/2}.
\end{aligned}                                                    \tag{1}
\]
Here \(\Gamma\) is the original exterior second quantization: its block
on occupation number \(r\) is the \(r\)-fold exterior power. Every such
block is retained. The source dictionary [2, equation (18)] sends a
linear original field, with the original spinor dictionary and signs,
to a fixed linear combination of \(c^jF_m^{\mathrm{can}}\) and
\(F_m^{\mathrm{can}}c^{j\dagger}\). The annihilators and creators are
fixed canonical operators. There is no \(B_m^{-1/2}\) in this primitive
source dictionary and no \(B_m^{-1}\) in \(A_{\mathrm{can}}\).
Inverse half powers arise in the separately normalized source
estimates, not in (1). They cannot be inserted into (1) when counting
its exact polynomial dependence.

## 2. Full one-link polynomial degree, with all fermion modes

Fix all intermediate links except one original positive spatial link
\(W_e\), \(e=(x,i)\). Each site has two canonical spinor positions and
three adjoint colors. Its distinct endpoints therefore contain exactly
\[
2\ {\rm endpoints}\times2\ {\rm spinor\ positions}
\times3\ {\rm colors}=12                                      \tag{2}
\]
canonical modes, equivalently twenty-four original Majorana Grassmann
variables. Endpoints are distinct for every admitted \(N\), including
odd \(N\). No checkerboard decomposition is used.

Put \(y=x+e_i\) only in the following full hopping formula. The two
directed contributions of the original Wilson action [6, equation (2)]
combine exactly as
\[
\begin{aligned}
&-\frac14\lambda_x^T C(1-\gamma_i)
                 \operatorname{Ad}(W_e)\lambda_y
-\frac14\lambda_y^T C(1+\gamma_i)
                 \operatorname{Ad}(W_e)^T\lambda_x\\
&\qquad=-\frac12\lambda_x^T C(1-\gamma_i)
                 \operatorname{Ad}(W_e)\lambda_y.
\end{aligned}                                                    \tag{2a}
\]
Indeed \([C(1+\gamma_i)]^T=-C(1-\gamma_i)\), and transposing the
Grassmann bilinear contributes one more minus sign. All four original
spinor positions and all three colors are retained.

Since \(\gamma_i^2=I\), \(\operatorname{tr}_{\rm spin}\gamma_i=0\)
and \(C\) is invertible, the original four-by-four matrix
\(C(1-\gamma_i)\) has rank two. Its full spin-color product with
\(\operatorname{Ad}(W_e)\) has rank six. The complete antisymmetric
matrix of the bilinear (2a) on all twenty-four endpoint Grassmann
variables therefore has rank twelve. Every seventh exterior power
of this quadratic is zero: its coefficients are seventh minors of
the rank-six off-diagonal block. This is an identity of the entire
original polynomial algebra, with no removal of physical modes.

The rest of the original slice action is independent of \(W_e\) and
is even in the Grassmann variables, so it commutes with (2a).
Consequently its link-dependent exponential is exactly the sum of
powers zero through six of minus the action contribution (2a), with
the original factorial coefficients. The source map [7, equation
(4)] integrates this exponential, the original source, and the
complete coherent outer product. That outer product and the original
source \(\lambda_b^j(x)\) are independent of \(W_e\). Its canonical
normalization is also independent of \(W_e\). The linear Berezin
integration therefore proves the sharper bound
\[
\begin{aligned}
\deg_{\operatorname{Ad}W_e}F_m^{\mathrm{can}}(W)&\le6,\\
\deg_{\operatorname{Ad}W_e}
       F_m^{\mathrm{can}}[\lambda_b^j(x)](W)&\le6 .
\end{aligned}                                                    \tag{3}
\]
The source can lie outside the six-dimensional row range of that
particular hopping block, so no degree-five improvement is inferred.
Both coherent source orders and every Fock matrix coefficient remain.

There is an independent, less sharp cross-check directly in (1).
The only varying blocks of \(B_m\) are the two endpoint hopping blocks,
linear in \(\operatorname{Ad}W_e\) and its transpose. Thus at most twelve
rows of any complementary minor vary. The complementary-minor identity
gives, for every occupation block of
\(\det B_m\,\Gamma(B_m^{-1})\), a fixed signed matrix of complementary
minors of \(B_m\). Each such minor has degree at most twelve in the
entries of \(\operatorname{Ad}W_e\), by multilinearity in its varying
rows. This eliminates the displayed inverse before any polynomial
calculation. All entries, including the vacuum and completely filled
occupation blocks, are retained.

Split \(A_{\mathrm{can}}\) into the link contribution and the remaining
terms. The corresponding annihilation quadratics commute, since both
have even degree and contain only annihilation operators. The link
quadratic uses only the twelve modes in (2). Its seventh power is zero,
because every monomial in that power has fourteen annihilators from
twelve modes. Its exponential is therefore exactly the sum of powers
zero through six. The creation exponential has the same bound.
The remaining exponential factors keep all other original modes and
are independent of \(W_e\).

This factorized argument gives the conservative adjoint-degree bound
\(6+12+6=24\). Equation (3) uses the full Wilson-hop identity and its
exact cancellations to improve that bound to six. Neither argument
discards coefficients or changes the canonical source.

For the finite integration calculation only, write the integration link
as a unit quaternion
\(W_e=q_0I+i\sum_{k=1}^3q_k\sigma_k\),
where \(q_0^2+\sum_{k=1}^3q_k^2=1\).
These four real coordinates are auxiliary gauge integration variables;
the physical spinor indices remain unchanged. The original adjoint
matrix has its quadratic extension
\[
(\operatorname{Ad}W_e)^{jk}
=-2\operatorname{tr}_{\mathbf2}(T_jW_eT_kW_e^\dagger).
\]
Equation (3) gives degree at most 12 in these four coordinates. The
long curvature is independent of \(W_e\); each adjacent curvature is
linear in them. The **whole ordered product**
\[
\frac12\operatorname{tr}_{\mathbf2}
 \left[T_j\left(
 V_eU_e^{-1}
 -\frac{I_2(\beta)}{I_1(\beta)}
       (W_eU_e^{-1}+V_eW_e^{-1})
 \right)\right]\,
 F_m^{\mathrm{can}}[\lambda_b^j(x)](W)                            \tag{4}
\]
has degree at most 13. The incoming product has the same bound, with
the order \(U_b^{-1}V_b\), \(U_b^{-1}W_b+W_b^{-1}V_b\).
Both products include the complete source, not its value at a selected
link or a source-independent average.

## 3. Entire scalar generator and exact matrix substitution

Introduce the temporary real quaternion matrix
\(H=h_0I+i\sum_{k=1}^3h_k\sigma_k\).
It is an auxiliary scalar integration parameter, not an additional
physical field or source. Normalized Haar measure on SU(2) gives
\[
\begin{aligned}
\int_{\mathrm{SU}(2)}dW\,
    e^{\frac12\operatorname{tr}_{\mathbf2}(H^\dagger W)}
&=\frac{2I_1(\sqrt{\det H})}{\sqrt{\det H}}\\
&=\sum_{n=0}^\infty
       \frac{(\det H)^n}{4^n n!(n+1)!},\qquad
\det H=h_0^2+\sum_{k=1}^3h_k^2 .
\end{aligned}                                                    \tag{5}
\]
The value at \(H=0\) is one, as defined by the displayed entire series.

For completeness, rotation invariance of normalized measure on the
unit three-sphere reduces the exponential integral to its first
coordinate. Its odd moments vanish and
\[
\int q_0^{2n}\,dW
=\frac{(2n)!}{4^n n!(n+1)!}.
\]
Termwise integration of the exponential gives exactly (5); uniform
convergence on compact sets permits any finite number of derivatives.
There is no large-coupling expansion.

The notation \(\left[\ \cdot\ \right]_{W_e\mapsto\partial_H}\) below
means the following precise linear operation on the **whole** matrix
polynomial inside the brackets. Express its link dependence in the four
coordinates above, then replace each \(q_k\) by
\(\partial/\partial h_k\). Equivalently replace \(W_e\) by
\[
I\frac{\partial}{\partial h_0}
+i\sum_{k=1}^3\sigma_k\frac{\partial}{\partial h_k},
\]
and \(W_e^{-1}\) by the same expression with the minus sign in front of
\(i\), using the polynomial extension already fixed in section 2.
All Fock matrix coefficients retain their original multiplication
order. The derivatives act only on (5); they do not differentiate any
other intermediate link or the eventual evaluation point.

For every finite matrix polynomial, this substitution integrates it
exactly against the exponential in (5). This follows directly from
\(\partial_{h_k}e^{h\cdot q}=q_ke^{h\cdot q}\), entry by entry on the
complete finite Fock space. Different polynomial extensions agreeing
on the unit sphere give the same answer: a difference divisible by
\(\sum q_k^2-1\) is annihilated because
\[
\left(\sum_{k=0}^3\partial_{h_k}^2-1\right)
\int dW\,e^{h\cdot q}=0.
\]
The substitution therefore introduces no off-group physical data.

## 4. Full spatial staples and both ordered native integrals

For the outgoing link \(e=(x,i)\), the four spatial staples, all
independent of \(W_e\), are the two paths for each spatial \(j\ne i\):
\[
W_{x,j}W_{x+e_j,i}W_{x+e_i,j}^{-1},
\qquad
W_{x-e_j,j}^{-1}W_{x-e_j,i}W_{x-e_j+e_i,j}.
                                                               \tag{6}
\]
Each path runs from \(x\) to \(x+e_i\).
Cyclicity of the trace and
\(\operatorname{tr}_{\mathbf2}A^{-1}=\operatorname{tr}_{\mathbf2}A\)
for SU(2) show that the corresponding original plaquette trace equals
\(\operatorname{tr}_{\mathbf2}(W_e\,{\rm staple}^\dagger)\).
Thus the two temporal one-link factors and all four spatial plaquette
factors containing \(e\) combine into exactly
\(e^{-6\beta}\) times the exponential in (5), evaluated at
\[
H=\beta\left[
U_e+V_e+
\sum_{\substack{j=1\\j\ne i}}^3
\left(
W_{x,j}W_{x+e_j,i}W_{x+e_i,j}^{-1}
+W_{x-e_j,j}^{-1}W_{x-e_j,i}W_{x-e_j+e_i,j}
\right)\right].
\]
No spatial Wilson factor is omitted.

In the following identity, the scalar plaquette product contains
exactly those four original spatial plaquettes. With every other
intermediate link fixed, the outgoing native one-link integral is
\[
\begin{aligned}
&\int dW_e\,
 e^{-\beta(1-\operatorname{tr}_{\mathbf2}(U_e^{-1}W_e)/2)}
 e^{-\beta(1-\operatorname{tr}_{\mathbf2}(W_e^{-1}V_e)/2)}
 \prod_{\substack{p\ {\rm spatial}\\p\ni e}}
 e^{-\beta(1-\operatorname{tr}_{\mathbf2}W_p/2)}
\\[-1mm]
&\quad\times
 \frac12\operatorname{tr}_{\mathbf2}
 \left[T_j\left(
 V_eU_e^{-1}
 -\frac{I_2(\beta)}{I_1(\beta)}
       (W_eU_e^{-1}+V_eW_e^{-1})
 \right)\right]\,
 F_m^{\mathrm{can}}[\lambda_b^j(x)](W)
\\
&=e^{-6\beta}
 \left[
 \frac12\operatorname{tr}_{\mathbf2}
 \left[T_j\left(
 V_eU_e^{-1}
 -\frac{I_2(\beta)}{I_1(\beta)}
       (W_eU_e^{-1}+V_eW_e^{-1})
 \right)\right]\,
 F_m^{\mathrm{can}}[\lambda_b^j(x)](W)
 \right]_{W_e\mapsto\partial_H}
 \left.
 \left(\sum_{n=0}^\infty
       \frac{(\det H)^n}{4^n n!(n+1)!}\right)
 \right|_{\displaystyle
 H=\beta\left[
 U_e+V_e+\sum_{\substack{k=1\\k\ne i}}^3
 \left(W_{x,k}W_{x+e_k,i}W_{x+e_i,k}^{-1}
 +W_{x-e_k,k}^{-1}W_{x-e_k,i}W_{x-e_k+e_i,k}\right)\right]} .
\end{aligned}                                                    \tag{7}
\]
The free color \(j\) on the source and generator is preserved.
The spatial direction summed in the evaluation point is named \(k\)
to avoid collision with that color.

The incoming link \(b=(x-e_i,i)\) is a different original positive
link. Its complete ordered identity is
\[
\begin{aligned}
&\int dW_b\,
 e^{-\beta(1-\operatorname{tr}_{\mathbf2}(U_b^{-1}W_b)/2)}
 e^{-\beta(1-\operatorname{tr}_{\mathbf2}(W_b^{-1}V_b)/2)}
 \prod_{\substack{p\ {\rm spatial}\\p\ni b}}
 e^{-\beta(1-\operatorname{tr}_{\mathbf2}W_p/2)}
\\[-1mm]
&\quad\times
 \frac12\operatorname{tr}_{\mathbf2}
 \left[T_j\left(
 U_b^{-1}V_b
 -\frac{I_2(\beta)}{I_1(\beta)}
       (U_b^{-1}W_b+W_b^{-1}V_b)
 \right)\right]\,
 F_m^{\mathrm{can}}[\lambda_b^j(x)](W)
\\
&=e^{-6\beta}
 \left[
 \frac12\operatorname{tr}_{\mathbf2}
 \left[T_j\left(
 U_b^{-1}V_b
 -\frac{I_2(\beta)}{I_1(\beta)}
       (U_b^{-1}W_b+W_b^{-1}V_b)
 \right)\right]\,
 F_m^{\mathrm{can}}[\lambda_b^j(x)](W)
 \right]_{W_b\mapsto\partial_H}
 \left.
 \left(\sum_{n=0}^\infty
       \frac{(\det H)^n}{4^n n!(n+1)!}\right)
 \right|_{\displaystyle
 H=\beta\left[
 U_b+V_b+\sum_{\substack{k=1\\k\ne i}}^3
 \left(W_{x-e_i,k}W_{x-e_i+e_k,i}W_{x,k}^{-1}
 +W_{x-e_i-e_k,k}^{-1}W_{x-e_i-e_k,i}W_{x-e_k,k}\right)\right]} .
\end{aligned}                                                    \tag{8}
\]
The outgoing and incoming expressions are integrated as separate
summands; their possibly shared spatial plaquettes are each present
once in that summand's original measure. There is no duplication of
a Wilson factor within a summand.

Multiply (7), respectively (8), by every original temporal kernel
factor on the other links and every original spatial plaquette factor
not containing the integrated link. Integrate all remaining \(W\)
links, multiply by the original endpoint densities, contract
\((\gamma_0\gamma_i)_{ab}\), and sum all original \(x,i,j,b\).
The result equals the **whole native remainder kernel** of [1,
equation (8)]. This is an operator equality at arbitrary endpoints
\(U,V\), not only equality of a scalar symbol. Its differential order
is bounded by 13 in every summand, independent of \(N,m,\beta\).
The coefficients and their number can still depend on the other
gauge links and the full Fock space. No bound on their size is asserted.

Equations (7)--(8) remain valid when their complete staple sum is zero.
In particular \(V_e=-U_e\) causes no coordinate singularity, whether
or not the spatial staple sum vanishes. Use the entire series in (5)
at zero. No division by an endpoint midpoint or by
\(\sqrt{2+\operatorname{tr}(U_e^{-1}V_e)}\) occurs.

## 5. Placement in the original signed thermal pairing

The replacement in section 4 is an equality of the original full
marked operator. Keep the original complete-current column
\[
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2},
\qquad T_{\chi_a}=T_{\chi_a^E}+T_{\chi_a^B},
\]
and the original denominator
\[
N^3 Z_N c_2(t)=
\sum_a\left\|T^{(t-2)/2}
        T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2.                    \tag{9}
\]
Insert the whole reconstructed remainder of (7)--(8), with its endpoint
densities and remaining integrations, between the same powers
\(T^{(t-2)/2}\) and \(T^{(N-t-2)/2}\). Its real Hilbert--Schmidt pairing
with the full column in (9), summed over the four original spinor
outputs and divided by (9), is exactly the requested original signed
relative pairing. It is unchanged by this one-link elimination.
Both arcs are retained also for odd \(N\); fractional transfer powers
are the original positive functional calculus. All electric/magnetic
mixed terms remain in that pairing and in (9).

The identity can also be applied without change to the adjacent
coefficient of the complete electric mark and to the long coefficient
of the leading mark: their original prefactor is minus one half in
both cases [1, equations (10), (11)]. Therefore the same full-source
differential representation is available for both sides of the native
subtraction. Neither may be replaced by the other before the complete
signed contraction.

The scalar exponential used to compute (5) is positive for real
parameters. This fact has not been applied to the odd source, the
thermal word or the signed relative pairing. No probabilistic
inequality, absolute fermion weight, separate electric/magnetic
norm sum, or coupling-window average occurs in (7)--(9).

## 6. Scope, novelty and the remaining estimate

The earlier conditional angular-density packet [4] already uses
bounded per-link polynomial degree as a generic input to an absolute
scalar angular estimate. The full-source Ward-algebra packet [5]
already realizes general polynomial Haar corrections through the
complete source algebra. Neither result evaluates the actual native
two-step-minus-adjacent kernel with its full intermediate canonical
source. Equations (2)--(8) supply that specific finite reduction,
including its full local degree budget and all four spatial staples.
They do not re-award either imported result.

The exact finite polynomial degree does not bound its coefficients
relative to the complete separated current. Equation (5) produces
derivatives with signed matrix coefficients; cancellations among those
coefficients and against the complete magnetic source remain. A useful
next estimate must control their **sum after the original thermal
pairing**, divided by (9), uniformly at the original
\(\beta_N=4\log N\). This packet does not establish such control,
the physical numerator signs, nonzero probe determinant, admissible
tuned mass, or a completed B08 scored leaf. The reviewed 40.44 and all
acceptance criteria remain unchanged.

## 7. Exact checks and their limits

The companion verifier was run with

    python3 -I -B n1/research/cliff40_20261126/15/b08_native_transport_20261129/kernel/verify_native_full_source_one_link.py

from the repository root. Its four exact check groups cover:

1. All three original spatial Clifford matrices, all twenty-four
   endpoint Grassmann generators, the two directed action terms and
   the rank-six/rank-twelve certificates at twelve exact adjoint-link
   fixtures.
2. Ninety-six plaquette/staple equalities at periods 36 and 39,
   including periodic seams, and all six orientation/color native
   subtraction signs.
3. All 2380 quaternion monomials through degree thirteen against the
   normalized Haar moment formula and the entire generator, including
   independence of the unit-sphere polynomial extension.
4. A complete six-mode, sixty-four-occupation canonical density with
   nonzero pairings, both coherent source orders, all six source rows
   and all three colors in both native orientations. Its 618 distinct
   native-source polynomials give 1854 exact comparisons of Taylor
   coefficients zero through two, obtained separately by exponential
   integration and by differentiating the generator. A negative
   control detects replacing the full source by its value at one
   selected link.

The last group is a finite full-Fock algebraic fixture, not a smaller
physical lattice model. Its Taylor coefficients are checked exactly;
no finite Taylor polynomial is substituted for (5) in the theorem.
Arbitrary-volume degree control and all real evaluation points in
(7)--(8) follow from the analytic argument. The full interacting
\(N=36\) integral was not executed. The machine-readable receipt gives
the input, manuscript and verifier hashes and claims no new score.

## Sources

All statements imported from the repository refer to PR 210's exact
input commit above. The registry records the corresponding Git blobs
and byte digests.

1. [Native ordered kernel](../../b08_connected_ward_20261129/haar/native_ordered_kernel_pairing.md),
   equations (8), (10)--(12), Git blob
   da0a4a7868da808cc88b07388d1d7422840bf01d.
2. [Complete local mass-source theorem](inputs/local_mass_sources.md),
   equations (1), (18), complementary-minor paragraph in section 2,
   Git blob e6b20fe67c6b3eb77cd533cd5a42bbae62d88544.
   Only its canonical density and fixed coherent dictionary are used;
   no new mass-response result is claimed.
3. [Complete canonical gauge-density response](inputs/complete_gauge_density_response.md),
   equations (1), (3), (7), (8), Git blob
   b863e1bc51d06ee654e4aa1a3c180a0ce3cee2eb.
4. [Earlier conditional angular-density calculation](../../b08_ordered_current_20261129/contact/inputs/conditional_angular_density.md),
   Git blob 0b2c221f2abd5a6dc5f7b3740922d7f1220f0f41;
   comparison only, no absolute-weight estimate imported.
5. Complete source Ward algebra,
   b08_actual_admissibility_20261128/ward/full_source_ward_haar_algebra.md,
   Git blob a4bc57d2f95d982b17b2073247cccf10788c82fa;
   comparison only, no identification with its Haar correction.
6. [Original full Wilson action and current](../../b08_ordered_current_20261129/physical/inputs/current_and_ward.md),
   equations (2), (3), Git blob
   05529a8a27a14f7d99d927dc5f1daac5a51e85f5.
7. [Full coherent source-transfer theorem](../../b08_ordered_current_20261129/thermal/inputs/source_transfer_theorem.md),
   equations (4), (8), Git blob
   75324f1cb1179284b54652d2eb2dc8f16e2087a5.
