# Exact determinant of the complete canonical and hopping source maps

Task cliff40-16 / Wilson–Majorana B08, [Issue #150](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/150). Human operator: Li Botao. Derivation: ChatGPT GPT-6 Astra Pro, `/root/ward_mass`. This is an additional algebra certificate for PR #292 after `510bba3054d5e6e555561947b875ad2d2da67017`.

The [published current-domain proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/510bba3054d5e6e555561947b875ad2d2da67017/n1/research/november_b08_ward_sign_20261202/compact_mass_domain_and_current_positivity.md), Section 1, already proves strict original current positivity throughout `m>-1`. That mass-domain extension is credited to the published proof. The additional result here is the **exact determinant of the complete source map**, in both original coherent normalizations, with every source degree and coincident contact retained. No negative Ward numerator, relative current margin or score increase is claimed.

## 1. Exact certificate

Use the inherited `q=6N^3` canonical modes per spatial slice. The full Grassmann algebra on `2q` generators and the full matrix algebra of the `2^q`-dimensional Fock space both have dimension `2^(2q)`. Every determinant of a source map below is the determinant of this complete linear map, in the fixed ordered Grassmann monomial basis and complete Fock matrix-unit basis. It is not a spacetime Pfaffian or the physical Ward determinant.

The canonical matrix and hopping relation are exactly

\[
 B_m=(m+4)I-\frac12\sum_{i=1}^3(T_i+T_i^\dagger),\qquad
 (m+1)I\le B_m\le(m+7)I,
 \qquad \kappa=\frac1{2(m+4)}.
 \tag{1}
\]

Thus `m>-1` is equivalent to `0<kappa<1/6`, and the original hopping matrix is `B_hopping=2 kappa B_m>0`. For every spatial gauge field in this domain,

\[
\boxed{\begin{aligned}
 \left|\det[\mathcal O\mapsto F_m^{\rm can}[\mathcal O]]\right|&=1,\\
 \det F_m^{\rm can}&=(\det B_m)^{2^{q-1}},\\
 \left|\det[\mathcal O\mapsto
 (F_m^{\rm can})^{-1/2}F_m^{\rm can}[\mathcal O]
 (F_m^{\rm can})^{-1/2}]\right|
 &=(\det B_m)^{-2^{2q-1}},\\
 \left|\det[\mathcal O\mapsto F_\kappa[\mathcal O]]\right|
 &=(2\kappa)^{q2^{2q-1}},\\
 \left|\det[\mathcal O\mapsto
 F_\kappa^{-1/2}F_\kappa[\mathcal O]F_\kappa^{-1/2}]\right|
 &=(\det B_{\rm hopping})^{-2^{2q-1}}.
\end{aligned}}
\tag{2}
\]

Each map in (2) is consequently an isomorphism. The source variables in the first and third lines have canonical coherent overlap one; the last two lines use the source theorem's original hopping variables. Their exact change of normalization is proved below, including the Berezin Jacobian.

In particular the canonical normalized map has the explicit enclosure

\[
 (m+7)^{-q2^{2q-1}}
 \le
 \left|\det[\mathcal O\mapsto\widehat{\mathcal O}^{\rm can}_m]\right|
 \le(m+1)^{-q2^{2q-1}}.
 \tag{3}
\]

At the proposed auxiliary mass `-1/2`, this becomes

\[
 \boxed{
 \left(\frac2{13}\right)^{q2^{2q-1}}
 \le\left|\det[\mathcal O\mapsto\widehat{\mathcal O}^{\rm can}_{-1/2}]\right|
 \le2^{q2^{2q-1}}.}
 \tag{4}
\]

These determinants certify injectivity of the complete finite source map. They do not give a cutoff-uniform least singular value, a lower current correlation bound or a physical numerator sign.

## 2. The complete density and the raw canonical map

The [canonical transfer normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md), equations (1)–(3), gives

\[
 F_m^{\rm can}
 =e^{-c^TA_{\rm can}c/2}
   \det B_m\,\Gamma(B_m^{-1})
   e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2},
 \qquad F_\kappa=(2\kappa)^qF_m^{\rm can}.
 \tag{5}
\]

Here `Gamma` is the full exterior second quantization in the source. Every occupied degree and the identity on the empty state remain. Each eigenvalue of the middle factor is the product of the positive `B_m` eigenvalues on the unoccupied modes. The two pairing exponentials are adjoints and are invertible. Hence the complete density is positive definite, and its square root and inverse in (2) are well defined. This density is different from the full many-time Majorana matrix, whose configuration-dependent Pfaffian is not assumed nonzero.

Use the exact graded Berezin formula, equation (4) of the [complete source-transfer theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/74550a0e38db543b07de0ee34fc4efd85aec0222/n1/research/cliff40_20261126/15/b08_signal/determinant/sources/source_transfer_theorem.md), in canonical variables. Multiplication of a source polynomial by the full quadratic Grassmann exponential has determinant one: ordering monomials by degree, its diagonal entries are one and all remaining terms strictly raise degree.

Without that exponential, the coherent outer product has exactly one ordered Grassmann monomial for each complete Fock matrix unit. Berezin integration pairs a source monomial with its unique complementary monomial from that outer product. The original ordering gives a signed permutation of the complete bases. In canonical coherent units its nonzero entries have modulus one. The composition therefore has determinant of modulus one, proving the first line of (2). This argument allows arbitrary skew pairing and arbitrary off-diagonal spatial entries of `B_m`; it does not factor the physical field law into independent modes.

## 3. The density determinant and normalized map

Each one-particle eigenvalue occurs in `2^(q-1)` occupied subsets. On the entire Fock space,

\[
 \det\Gamma(B_m^{-1})=(\det B_m)^{-2^{q-1}}.
\]

Both pairing generators in (5) are nilpotent and have trace zero. Their exponentials have determinant one. The scalar `det B_m` multiplies all `2^q` Fock states. Consequently

\[
 \det F_m^{\rm can}
 = (\det B_m)^{2^q-2^{q-1}}
 = (\det B_m)^{2^{q-1}}.
 \tag{6}
\]

Left multiplication by an invertible matrix on the complete Fock matrix algebra has determinant equal to its determinant raised to `2^q`. Right multiplication has the same rule. Thus the two factors `F^(-1/2)` contribute `(det F)^(-2^q)` together. Applying this to the raw map of modulus one and using (6) gives

\[
 (\det F_m^{\rm can})^{-2^q}
 = (\det B_m)^{-2^{2q-1}},
 \tag{7}
\]

which proves the canonical normalized formula. The full operator bounds (1) then imply (3) and (4).

## 4. Exact hopping normalization, including the Jacobian

The canonical Grassmann variables are `sqrt(2 kappa)` times the hopping variables. For each ordered source monomial of degree `k`, the change of the full `2q`-variable Berezin measure and the source itself gives

\[
 F_\kappa[\text{hopping monomial of degree }k]
 =(2\kappa)^{q-k/2}
 F_m^{\rm can}[\text{corresponding canonical monomial}].
 \tag{8}
\]

The exponent `q` is the full Berezin Jacobian; the exponent `-k/2` is the source rescaling. Odd monomials keep their original graded signs. Every one of the `2q` source generators occurs in exactly `2^(2q-1)` monomials. Hence the sum of their degrees is `2q 2^(2q-1)`, and the sum of all powers in (8) is

\[
 q2^{2q}-\frac12(2q2^{2q-1})=q2^{2q-1}.
 \tag{9}
\]

Combining (8)–(9) with the raw canonical determinant proves the raw hopping formula in (2). Equivalently, in the original coherent outer product each occupied ket and bra contributes one factor `sqrt(2 kappa)`, and summing those occupations over all matrix units gives the same exponent.

For the normalized hopping map, the density relation in (5) gives

\[
 \det F_\kappa
 =(2\kappa)^{q2^q}(\det B_m)^{2^{q-1}}.
\]

Multiplying its raw map determinant by `(det F_kappa)^(-2^q)` yields

\[
 (2\kappa)^{-q2^{2q-1}}(\det B_m)^{-2^{2q-1}}
 = (\det B_{\rm hopping})^{-2^{2q-1}},
 \tag{10}
\]

with no missing source or vacuum normalization factor.

## 5. Contacts and physical scope

The source map is linear and is not an algebra homomorphism. In the one-mode canonical example with `B_m=b>0`, the original source theorem's complete contact identity is

\[
 \widehat{\bar\psi\psi}
   =-b^{-1}|0\rangle\langle0|,
 \qquad
 \widehat{\bar\psi}\,\widehat\psi
   =b^{-1}|1\rangle\langle1|,
 \qquad
 \widehat{\bar\psi\psi}
 -\widehat{\bar\psi}\,\widehat\psi=-b^{-1}I.
 \tag{11}
\]

Equations (2) and (8) act on the whole source polynomial before normalization. They therefore retain (11), every higher contact and both odd coherent orderings. A vanishing many-time vacuum coefficient does not invalidate this one-slice certificate; no inverse of that vacuum or its physical Pfaffian is used.

The published `510bba3054d5e6e555561947b875ad2d2da67017` [current-domain theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/510bba3054d5e6e555561947b875ad2d2da67017/n1/research/november_b08_ward_sign_20261202/compact_mass_domain_and_current_positivity.md) uses source-map injectivity, the complete electric strip commutator, the physical two-loop witness and both thermal orientations to prove `c_2>|c_1|` for every `m>-1` at the required clocks. The present determinant formula supplies an explicit algebra certificate for its source-map premise. It neither reclaims that current-positivity result nor replaces its physical faithfulness argument by a one-slice determinant.

Consequently the original integrated normalized-current matrix is already well defined at `m=-1/2`, `beta=4 log N`, `t=N/3`, for every admitted period. Its determinant still equals the original numerator divided by `2 Z_N^2 p_+ p_-`, with both independent histories. The determinant of that two-by-two physical current matrix is a different object from every determinant in (2). No sign or quantitative approximation of the former follows from the latter. The running-coupling B08.3.3 inequality and the compatible critical trajectory remain open.

## 6. Exact finite verification

The adjacent verifier checks every source monomial and every Fock state in rational fixtures with one, two and three modes, nonzero pairing, and non-diagonal positive spatial matrices. The four mass values are `-15/16,-1/2,0,3/2`. It compares direct graded Berezin coefficients with the independently constructed complete operator density and ordered source insertions, calculates the full map determinants and density determinants, and verifies the canonical/hopping exponent and Jacobian identities. It also checks complete coincident contacts. The retained Clifford and two-arc controls audit the published physical-use boundary, including the fact that positive thermal readings alone do not sign a centered derivative.

These finite fixtures are algebra checks, not an SU(2) quadrature, physical mode deletion or interacting Haar computation. The proof of (2) is for arbitrary full slice dimension. The source manifest binds every imported definition and the current-head attribution. No Lean certification or scoring change is claimed.
