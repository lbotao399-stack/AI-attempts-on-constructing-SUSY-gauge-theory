# Complete electric primitive coercivity at the original outer cut

Task cliff40-16, Issue #150, original Wilson–Majorana B08.3.3.
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/november_relative_bridge`, 2026-12-02 UTC.

The scalar uncertainty estimate and its complete original-current
normalization are inherited from the frozen Gauss-electric packet.
The exact canonical factor, its electric source ordering, the bound
eight for its connection, and its localized coefficient budgets are
inherited from the concurrent canonical-connection packet. This note
adds the full variable-metric four-spin coercivity calculation and
the extensive bound on its complete cubic connection sum.

The claim concerns the literal electric differential middle acting
at the same outer cut on propagated original current columns. It does
not move that middle through a thermal arc or identify the resulting
form with the original two-arc electric-current norm. No interacting
Ward sign or score increase is asserted.

## 1. Exact statement and retained source

Set \(m=-1/2\), \(3\mid N\), \(N\ge36\). Retain the canonical factor
and complete normalized row of the concurrent source:
\[
 F_m^{\rm can}=LL^\dagger,\qquad
 d=B_m^{-1/2}c,\qquad
 \frac12I\preceq B_m\preceq\frac{13}{2}I.
 \tag{1}
\]
Here \(d=L^{-1}cL\) is exactly the existing normalized annihilation
row; its creator row is its adjoint. The matrix \(B_m\) is real on
site-color coordinates and is the identity on the two canonical spin
coordinates. The original two-incident derivatives remain
\(D_i^a(x)=L_{(x,i)}^a+R_{(x-e_i,i)}^a\).

For every smooth physical full-Fock gauge section \(\psi\),
\[
\boxed{\begin{aligned}
&\sum_{\alpha=1}^4\left\|
 \sum_{x,i,a,\delta}(\gamma_0\gamma_i)_{\alpha\delta}
 (\sqrt vL)^{-1}
 \{D_i^a(x),\,vF_m^{\rm can}[\lambda_\delta^a(x)]\}
 (\sqrt vL)^{-\dagger}\psi
 \right\|^2\\
&\qquad\ge
 \frac1{13}\sum_{x,i,a}\|D_i^a(x)\psi\|^2
 -2^{96}N^3\|\psi\|^2 .
\end{aligned}}
\tag{2}
\]
The coefficient \(2^{96}\) is explicit and deliberately conservative.
There is no claim that it is small on the finite prefix.

The four outputs, all \(6N^3\) canonical modes, the full exterior Fock
space, and both coherent orders occur in (2). The braces are the
original ordered differential anticommutator. The exact normalized
electric mark is \(1/\beta\) times this middle between the original two
neighboring transfers, with the whole expression conjugated by the
canonical frame unitary. Thus the middle including \(1/\beta\) obeys
(2) divided by \(\beta^2\). No inverse of the transfer is used.

The unitary frame is exactly \((F_m^{\rm can})^{-1/2}L\).
It conjugates the full transfer to
\(\sqrt v L^\dagger K\sqrt vL\), and it conjugates both original arcs
and every marked source. It is gauge covariant and hence preserves
the physical subspace. It commutes with scalar plaquette multipliers.
The current norm and the scalar plaquette expectation at the outer
cut consequently remain unchanged.

## 2. Local coefficient estimates used below

The original one- or two-bond derivatives obey the inherited complete
trace-norm budgets
\[
 \|D_i^a B_m\|_1\le8,\qquad
 \|D_i^a A_{\rm can}\|_1\le8.
 \tag{3}
\]
The support of either derivative lies at distance at most one from
\(x\). With the weight \((13/12)^{\operatorname{dist}(\,\cdot\,,{\rm support})}\)
on the complete site-color space, the two weighted similarities of
\(B_m\) have real part at least \(I/4\). The inverse-square-root
resolvent gives the weighted operator norm at most two.

Differentiating that same resolvent, with the weight on both sides
of the derivative, gives the additional bound
\[
\begin{aligned}
&\bigl\|\text{weighted }D_i^a B_m^{-1/2}
                      \text{ weighted}\bigr\|_1\\
&\quad\le
 \frac8\pi\int_0^\infty
       \frac{s^{-1/2}}{(s+1/4)^2}\,ds
 =\frac8{2(1/4)^{3/2}}=32.
\end{aligned}
\tag{4}
\]
The derivative support, where the weight equals one, is left intact.
The resolvent derivative is
\(-(B_m+s)^{-1}(D_i^aB_m)(B_m+s)^{-1}\);
no commutation of \(B_m\) and its derivative has been assumed.

In particular, for the full normalized rows at sites \(x,y\),
\[
 \|d_s^a(x)\|\le\sqrt2<2,\qquad
 \|D_i^a(x)d_s^b(y)\|
 \le32(13/12)(12/13)^{\operatorname{dist}(x,y)}
 <35(12/13)^{\operatorname{dist}(x,y)}.
 \tag{5}
\]
The same estimates apply to row coefficient Euclidean norms. A matrix
entry of \(B_m^{-1/2}\) is bounded by
\(2(12/13)^{\operatorname{dist}(x,y)}\).
The periodic spatial lattice has, for every fixed vertex,
\[
 \sum_y(12/13)^{\operatorname{dist}(x,y)}
 \le\left(\frac{1+12/13}{1-12/13}\right)^3=15625.
 \tag{6}
\]
One proves this by lifting a choice of nearest periodic representatives
to \(\mathbb Z^3\) and then enlarging the sum to all of \(\mathbb Z^3\).

## 3. The four-spin principal form and its exact antisymmetric part

For the following expansion, the two annihilation expressions are
\[
 \sum_{x,i,a,r}(\sigma_i)_{sr}d_r^a(x)D_i^a(x).
 \tag{7}
\]
The corresponding principal creator expressions, before differentiating
their coefficient, are
\[
 \sum_{x,i,a,r}d_r^a(x)^\dagger(\sigma_i)_{rs}D_i^a(x).
 \tag{8}
\]
The original Weyl matrices and the antisymmetric two-spinor tensor
identify their complete four-output norm with the original electric
principal norm; only fixed unitary output factors are involved.
The exact creator is minus the adjoint order of (7), so it also
contains the coefficient divergence displayed in Section 4.

The complete CAR of the normalized rows are
\[
 \{d_s^a(x),d_r^b(y)\}=0,\qquad
 \{d_s^a(x),d_r^b(y)^\dagger\}
   =\delta_{sr}(B_m^{-1})_{xa,yb}I.
 \tag{9}
\]
The sum of the squared norms of (7) and (8) expands to
\[
\begin{aligned}
&2\sum_{i,x,y,a,b}
 \langle D_i^a(x)\psi,(B_m^{-1})_{xa,yb}D_i^b(y)\psi\rangle\\
&+\sum_{i,j,x,y,a,b}
 \left\langle D_i^a(x)\psi,\,
 \left[d^a(x)^\dagger\sigma_i\sigma_jd^b(y)
       -d^b(y)^\dagger\sigma_j\sigma_id^a(x)\right]
 D_j^b(y)\psi\right\rangle .
\end{aligned}
\tag{10}
\]
Every two-spin coordinate inside the brackets is contracted. The
first line is at least
\[
 \frac4{13}\sum_{x,i,a}\|D_i^a(x)\psi\|^2.
 \tag{11}
\]
The bracket in the second line is anti-Hermitian and changes sign
when \((i,x,a)\) and \((j,y,b)\) are exchanged. Integration by parts
therefore expresses that line exactly as
\[
\begin{aligned}
-&\sum_{i,j,x,y,a,b}
 \left\langle\psi,\,
 D_i^a(x)\!\left[
 d^a(x)^\dagger\sigma_i\sigma_jd^b(y)
 -d^b(y)^\dagger\sigma_j\sigma_id^a(x)\right]
 D_j^b(y)\psi\right\rangle\\
-&\frac12\sum_{i,j,x,y,a,b}
 \left\langle\psi,\,
 \left[d^a(x)^\dagger\sigma_i\sigma_jd^b(y)
 -d^b(y)^\dagger\sigma_j\sigma_id^a(x)\right]
 [D_i^a(x),D_j^b(y)]\psi\right\rangle .
\end{aligned}
\tag{12}
\]
In the first line \(D_i^a(x)[\,\cdot\,]\) means the derivative of the
entire multiplication coefficient. This line is not discarded.

## 4. Global divergence, local derivative terms, and their budgets

The two complete divergence operators are
\[
 \sum_{x,i,a,r}(\sigma_i)_{sr}\bigl(D_i^a(x)d_r^a(x)\bigr),
 \qquad s=1,2.
 \tag{13}
\]
They are odd linear operators on the full Fock space. Each canonical
annihilation coefficient has absolute value at most
\[
 9\cdot32\cdot\frac{13}{12}\cdot15625
 =4875000<2^{23}.
 \tag{14}
\]
All \(6N^3\) canonical modes occur. By the complete CAR, the sum over
\(s\) of the anticommutators of (13) with their adjoints is bounded by
\[
 2\cdot6N^3(2^{23})^2I<2^{50}N^3I.
 \tag{15}
\]
This is the global divergence estimate. It is applied to the whole
first-order four-output current, not separately to each of its
\(9N^3\) derivative summands.

To see its exact placement in (12), differentiate the bracket there:
\[
\begin{aligned}
 &(D_i^a d^a{}^\dagger)\sigma_i\sigma_jd^b
 +d^a{}^\dagger\sigma_i\sigma_j(D_i^a d^b)\\
 &\quad-(D_i^a d^b{}^\dagger)\sigma_j\sigma_id^a
 -d^b{}^\dagger\sigma_j\sigma_i(D_i^a d^a).
\end{aligned}
\tag{16}
\]
After summing \(i,x,a\), the first and last terms contain precisely
(13) or its adjoint. Moving the odd divergence past the odd creator
in the last term introduces its complete scalar CAR anticommutator.
Their remaining differential factors are exactly (7) and (8).

For each fixed \((j,y,b)\), the second and third terms in (16) have
combined Fock norm less than
\[
 2\cdot2\cdot2\cdot35\cdot9\cdot15625
 =39375000<2^{26}.
 \tag{17}
\]
The two leading factors count the two spin entries of a Pauli product
and the two displayed differentiated quadratic terms; the third
factor bounds the undifferentiated row by two.

The scalar anticommutator created in moving the divergence is bounded
by
\[
 2\cdot2^{23}\cdot(3\cdot2\cdot15625)<2^{41}.
 \tag{18}
\]
Here the initial two counts the nonzero entries of \(\sigma_j\).
Thus the entire remaining coefficient of each \(D_j^b(y)\) has norm
less than \(2^{42}\). Summing its form against the \(9N^3\) derivatives
by Cauchy gives a bound
\[
 2^{44}N^{3/2}\|\psi\|
 \left(\sum_{y,j,b}\|D_j^b(y)\psi\|^2\right)^{1/2}.
 \tag{19}
\]
The part grouped globally with (13) has bound
\[
 2^{25}N^{3/2}\|\psi\|
 \left(\text{sum of the squared norms of (7) and (8)}\right)^{1/2}.
 \tag{20}
\]
Equations (16)–(20) include every coefficient derivative. In
particular a derivative that would arise by commuting the local
Gauss generator through \(B_m^{-1/2}\) is already present in this
expansion.

## 5. The physical Haar bracket and its sign

The original Haar brackets are
\[
 [D_i^a(x),D_j^b(y)]
 =-i\,\delta_{ij}\delta_{xy}\epsilon_{abc}
       (J_{\rm out}^c(x,i)+J_{\rm in}^c(x-e_i,i)).
 \tag{21}
\]
Actions at opposite ends of a shared bond commute. For \(i=j,x=y\),
the two Pauli factors in (12) are the identity. The second line of
(12) is consequently
\[
 -\sum_{x,c}
 \left\langle\psi,\,
 \left[-i\sum_{a,b,s}\epsilon_{cab}
             d_s^a(x)^\dagger d_s^b(x)\right]
 \sum_i(J_{\rm out}^c+J_{\rm in}^c)\psi\right\rangle.
 \tag{22}
\]
On physical sections the last sum equals \(-\rho_x^c\).
Thus its exact sign after Gauss reduction is plus:
\[
 \sum_{x,c}\left\langle\psi,\,
 \left[-i\sum_{a,b,s}\epsilon_{cab}
             d_s^a(x)^\dagger d_s^b(x)\right]
 \rho_x^c\psi\right\rangle.
 \tag{23}
\]
No claim that this variable-metric form is positive is needed.
Each transformed charge component has norm at most eight, since
there are four nonzero bilinears and each product has norm at most
two. The canonical component satisfies \(\|\rho_x^c\|\le2\) on all
64 onsite states. Hence the absolute value of (23) is at most
\[
 3\cdot8\cdot2\,N^3\|\psi\|^2=48N^3\|\psi\|^2.
 \tag{24}
\]
For the constant identity metric, (23) reduces to the positive
canonical \(\sum_x\rho_x^2\), which also checks the sign.

## 6. Coercivity before and after the ordered coefficient divergence

Combine (10)–(24). Write out the two scalar Young bounds used in
the form estimate:
\[
\begin{aligned}
&2^{25}N^{3/2}\|\psi\|
 \left(\text{sum of squared principal-row norms}\right)^{1/2}\\
&\qquad\le
 \frac12\left(\text{sum of squared principal-row norms}\right)
 +2^{49}N^3\|\psi\|^2,\\
&2^{44}N^{3/2}\|\psi\|
 \left(\sum\|D_i^a\psi\|^2\right)^{1/2}\\
&\qquad\le
 \frac2{13}\sum\|D_i^a\psi\|^2
 +13\cdot2^{85}N^3\|\psi\|^2.
\end{aligned}
\tag{25}
\]
Therefore the sum of the squared norms of (7) and (8) is at least
\[
 \frac4{39}\sum\|D_i^a\psi\|^2-2^{90}N^3\|\psi\|^2.
 \tag{26}
\]
The exact creator order differs from (8) by the divergence (13).
The squared norm of that difference is at most \(2^{50}N^3\|\psi\|^2\).
Using \(\|u+v\|^2\ge\|u\|^2/2-\|v\|^2\), the complete ordered
annihilator/creator differential primitive with coefficient one
obeys
\[
 \frac2{39}\sum\|D_i^a\psi\|^2-2^{90}N^3\|\psi\|^2.
 \tag{27}
\]
This step retains the creator derivative and does not symmetrize away
a coherent-source contact.

## 7. Extensive bound on the entire cubic connection sum

The connection in the original canonical frame is exactly
\[
 \frac{L^{-1}(D_i^aL)-[L^{-1}(D_i^aL)]^\dagger}{2}.
 \tag{28}
\]
Its full Fock norm is at most eight. Its number and pairing
coefficient weighted trace norms are at most sixteen and thirty-two,
respectively. Truncating only their fermionic coefficient indices to
distance \(r\) from the differentiated-bond support changes (28) in
Fock norm by at most
\[
 32(12/13)^r+32(12/13)^r=64(12/13)^r.
 \tag{29}
\]
This truncation is used solely to estimate operator norms. The
untruncated complete operator remains in the theorem.

The normalized row has truncation error at most \(2(12/13)^r\).
Consequently one complete connection product, with its factor two
from the original electric primitive, has norm at most thirty-two
and truncation error at most
\[
 2(2\cdot8+2\cdot64)(12/13)^r
 =288(12/13)^r.
 \tag{30}
\]
The creator product has the same bounds in its original opposite
order. There are nine products at a fixed site in each original
output row. Accounting for the support radius one, the full odd
connection contribution of a fixed site has norm at most \(512\)
and fermionic truncation error at most
\[
 9\cdot288\cdot(13/12)(12/13)^r
 =2808(12/13)^r<4096(12/13)^r.
 \tag{31}
\]

Two truncated odd full-Fock polynomials with disjoint fermionic
supports anticommute, even when their scalar gauge coefficients
depend on other links. For sites at distance \(\ell\ge1\), use
disjoint balls of radius \(\lfloor(\ell-1)/2\rfloor\) in (31).
Expanding the anticommutator of an untruncated site contribution
with the adjoint of the other gives the bound
\[
 2^{27}(12/13)^{\ell/2}.
 \tag{32}
\]
Indeed the two error terms are bounded by
\(2\cdot4096(512+4608)(12/13)^{\lfloor(\ell-1)/2\rfloor}\);
this is less than the displayed endpoint. For coincident sites the
bound follows directly from \(2\cdot512^2<2^{27}\).

The exact rational comparison
\[
 \sqrt{12/13}<25/26,\qquad
 \sum_y(12/13)^{\operatorname{dist}(x,y)/2}
 <\left(\frac{1+25/26}{1-25/26}\right)^3
 =51^3=132651<2^{18}
 \tag{33}
\]
sums all distances. Thus the squared operator norm of one complete
output-row connection sum is at most \(2^{45}N^3\). All four outputs
together have squared norm at most
\[
 2^{47}N^3.
 \tag{34}
\]
This is the complete cubic and linear connection contribution. It
does not use a selected occupation sector or a degree truncation.

The exact electric middle is twice the ordered differential
primitive in (27), plus this complete connection sum. Another use
of \(\|u+v\|^2\ge\|u\|^2/2-\|v\|^2\) gives
\[
 \frac4{39}\sum\|D_i^a\psi\|^2
 -(2^{91}+2^{47})N^3\|\psi\|^2,
 \tag{35}
\]
which implies (2), since \(4/39>1/13\) and
\(2^{91}+2^{47}<2^{96}\).

## 8. Actual propagated current application at the same cut

Take the complete original columns
\[
 T^{(t-2)/2}T_{\Phi_\alpha}T^{(N-t-2)/2},
 \qquad t=N/3,
 \tag{36}
\]
with \(\Phi\) any nonzero complete source in the existing reader-closed
plane
\[
 (v_1I+v_3\gamma_0)\chi^E+(v_2I+v_4\gamma_0)\chi^B.
 \tag{37}
\]
Apply the exact canonical frame change to each whole column and both
arcs. Sum (2) over its Hilbert–Schmidt columns and original outputs.

The frozen Gauss-electric uncertainty gives, on this same column
family,
\[
 \frac{\sum\|D_i^a\psi\|^2}{\sum\|\psi\|^2}
 \ge\frac{27}{32}N^3\frac{(1-\epsilon)^2}{\epsilon}.
 \tag{38}
\]
Here \(\epsilon\) retains its existing meaning: the average of the
cyclic three-orientation plaquette energy in the full column family.
The reader-closed source theorem has the identical plaquette bound,
so at the prescribed endpoint
\[
 \epsilon\le
 \frac{\frac{16935}{2}+6\log(13/2)+3\log1536
       +\frac{521}{2}\log(4\log N)}
      {12\log N}.
 \tag{39}
\]
Whenever the right side is below one it can be used in the decreasing
factor \((1-\epsilon)^2/\epsilon\).

Combining (2) and (38), the complete electric-middle form divided
by the unchanged complete column norm is at least
\[
 \boxed{\left[
 \frac{27}{416}\frac{(1-\epsilon)^2}{\epsilon}-2^{96}
 \right]N^3.}
 \tag{40}
\]
For example, the explicit sufficient condition
\[
 \frac{\epsilon}{(1-\epsilon)^2}
 \le\frac{27}{13\cdot2^{102}}
 \tag{41}
\]
makes that middle form at least
\(\frac1{26}\sum\|D_i^a\psi\|^2\).
Condition (39) implies (41) eventually along the specified coupling
family. No finite cutoff threshold is asserted without checking
(41), and no smallness at the finite prefix is inferred.

The complete canonical charge-contact square has norm at most
\(18N^3\), by the full six-mode identity in the frozen Gauss packet.
This absolute bound is invariant under the full canonical frame
unitary. Thus, when the denominator is positive, its actual outer-cut
ratio to the complete electric middle is at most
\[
 \boxed{\frac{18}{
  \frac{27}{416}(1-\epsilon)^2/\epsilon-2^{96}}.}
 \tag{42}
\]
Both sides may include the same original \(1/\beta\) prefactor
without changing this ratio. The right side tends to zero.

These are normalized actual-column bounds. They improve the earlier
comparison with the bare canonical electric spinor by retaining the
variable metric, full density connection and all its cubic terms.

## 9. Domain and exact remaining microscopic estimate

The calculation starts on smooth full-Fock sections and uses the
physical Gauss constraint only in (22)–(23). At each fixed cutoff the
coefficient matrices are smooth on the complete compact link space.
The inequalities extend to their closed quadratic forms. The columns
in (36) lie in the required derivative domains: their positive arc
lengths contain a full smooth Wilson convolution, and differentiated
kernels remain bounded; the remaining powers give the stated
Hilbert–Schmidt norms. The canonical unitary maps smooth physical
sections to smooth physical sections.

The original electric source still has the entire middle of (2)
between its two adjacent transfers at its mark. In (40)–(42) that
middle acts on the already propagated column at the outer cut.
Their equality is not asserted. An exact source-conditioned
intertwining or a same-reader-weight ordered estimate must still
relate that marked middle, including its density-score and spatial
Wilson/pairing terms, to this controlled outer-cut form.

In particular, the proof does not bound the complete reader-weighted
Ward residual of the new residual-orientation criterion. It provides
no lower bound for its required signed reader combination. A norm
bound on an unweighted or differently cut source is not substituted
for either requirement. Both original thermal arcs, signed vacuum
normalization and complete coherent contacts remain unpaid in that
specific final comparison.

## 10. Immutable source anchors

1. Canonical factor, source order, full-Fock connection bound and
   localization: original repository commit
   `7afea40e945d02113c0045ad58025cbc67d4ed1d`,
   `n1/research/november_b08_ward_sign_20261202/current_normalized_heavy_halo/connection/canonical_electric_metric_connection.md`,
   Git blob `8207ea7906e681cf9bbcdbfe8bc8905e7dcfcb7b`,
   equations (1)–(16). Its entire content was freshly retrieved.
2. Physical Gauss signs, six-mode charge bound, exact charge-contact
   square, and uncertainty (38): the published
   [Gauss-electric theorem](gauss_electric_coercivity.md), at the
   [immutable source commit][gauss-source]
   `1c655dd33e706636ba69a33f079fec8a8835dadf`, Git blob
   `4c3f85757d7eb0ed023a6681880960b396995328`, SHA256
   `a66ef9685ac90d8cb5ad09432ea9a087c0a5c7ebda7692b58ebbb1b938fd6197`,
   equations (3), (5), and (14)–(17). This author was the distinct
   reviewer of that packet and did not author its derivation.
3. Reader-closed original source family and unchanged potential
   bound: commit `e29f4c008f45ef84958ac43ecf7689e26127646a`,
   `n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/reader_closed_current_gram.md`,
   Git blob `f1bfec2c8d7cfac1b7ce5e2afa662c71afab6465`,
   equations (2), (4), and Section 5.
4. The same directory's `residual_gram_ward_orientation.md`,
   Git blob `a70cf20098b6fcba78c3d0688e1edb5530cc73e0`,
   Section 6, fixes the actual additional reader-weighted sign
   requirement. No auxiliary counterexample from that note is
   reproved or counted here.

The adjacent exact verifier checks the full 64-state CAR, the
variable-metric four-spin identity, the physical bracket coefficient,
and every rational constant used to weaken (35) to (2). It is a
finite algebra replay supporting the all-volume proof, not a
quadrature or an evaluation of the original Ward numerator.

[gauss-source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1c655dd33e706636ba69a33f079fec8a8835dadf/n1/research/november_b08_ward_sign_20261202/gauss_electric_coercivity.md
