# Which sector contributes to a measured supercharge?

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Use the regulator and tree of [the density construction](ward-density.md).
Independent review pending.

A Fourier label on a charge matrix need not identify a single microscopic
sector. Even if one collision prescription has been fixed, inversion of the
ordinary field matrix multiplies integrals on independent copies of the
link space. We resolve those copies **before** inversion. This gives a
finite subtraction formula for the single unit of index, a separate sum
for admixtures, and a diagnostic even for a singular zero-index submatrix.

## 1. Project the whole density pairing

Keep $\nu=4k$ signed. For a raw polynomial $F$ in the ordered Majorana
coordinates let
\[
 T=\exp\left(\tfrac12 (C^{-1})_{ij}d_j d_i\right),\qquad
 F[q]=\operatorname{pr}_{q}(T^{-1} F)
\]
where the projector counts plus minus minus chirality in centered letters.
For an already centered word $P$ take $F=TP$. These two uses of
“centered” and vacuum subtraction are different. A centered letter
means $\lambda+\chi$ with the auxiliary covariance $C^{-1}$, whereas a
vacuum subtraction is an ordinary scalar term. $T$ contracts all pairs
with their exterior signs. It follows either by integrating the auxiliary
Gaussian or by expanding the exponential, since its first-order operator
on $\lambda_i\lambda_j$ is $(C^{-1})_{ij}$.

The finite [axial anomaly, Theorem 1](../overlap_adjoint_20261205/overlap_schedule_axial_anomaly_dec27.md),
with the [reference ket correction](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md),
gives the pointwise projection at every admitted link configuration
\[
 \int d\lambda\,\rho_k F
 =\int d\lambda\,\rho_k\, T F[4k]
 = {\bf1}_{\nu=4k}\int d\lambda\,\rho\, T F[4k].                 \tag{1}
\]
In fact the last indicator can be omitted. The top degree coefficient
of the occupied vector paired with the reference ket selects just charge
$\nu$. This is valid with arbitrary gauge coefficients and extra zero
modes. For direct evaluation each ordered monomial of $TF[4k]$ uses its
complementary principal Pfaffian of $CD$ times the orientation sign and
the gauge weight. No vacuum for a nonzero sector enters.

Apply (1) to the **whole** raw product in each entry. For example if
$J=u_i\lambda_i$ and the interior is $TP$, then
\[
 T^{-1}(J\,TP)=JP-u_i(C^{-1})_{ij}d_j P .                        \tag{2}
\]
Indeed the commutator of the contraction generator with $\lambda_i$
is $(C^{-1})_{ij}d_j$ and its next commutator vanishes. The last term
can have opposite charge shift. For multiple factors the same inverse
exponential includes every crossed deletion. A prescribed centered product
$T(JP)$ has a different raw representative, and (1) uses that prescription
unchanged. In the iterated density formula use $P_s F$ from
[§2](ward-density.md) before (1). In the first-order formula (5) use
$JAB-\chi(A)JB$, with the scalar frozen, after integration by parts.
This projects the full operation without assuming that a differentiated
density has a definite fermion charge. Disjoint supports remove crossed
onsite pairs between supports.

## 2. Keep separate variables for different microscopic sectors

For any ordinary and flux tests as in [reconstruction §1](reduction.md)
form the finite matrices
\[
 B(x)=\sum_k x_k B^{[k]},\qquad J(x)=\sum_k x_k J^{[k]}.
\]
Here $B^{[k]},J^{[k]}$ are the respective integrals from (1) and $x_k$
are independent commuting tags. $J$ now denotes the flux **matrix**.
Use an arbitrary square row choice of size $p$ with $D({\bf1})\ne0$,
where $D(x)=\det B(x)$. The result concerns precisely this measured
finite matrix. If no such choice exists the following polynomial
identities still hold but a charge matrix has not been measured.
No finite-cutoff row independence is assumed.

Write $C_{ai}(x)$ for the determinant of $B(x)$ with column $a$ replaced
by $J_i(x)$, the flux column on source $i$. Then
\[
 Q_{ai}=C_{ai}({\bf1})/D({\bf1}),\qquad
 Q=B({\bf1})^{-1}J({\bf1}).                                     \tag{3}
\]
For desired sign $\sigma=\pm1$ define $C^u=[x_\sigma x_0^{p-1}]C$,
$D^u=[x_\sigma x_0^{p-1}]D$, and $C^0,D^0$ by $[x_0^p]$.
The coefficient $C^u$ is a sum of $p$ determinants. Take the indicated
index in **one** column, including the possibility of the flux column,
and take zero in every other column. Define $D^u$ likewise. This is
multilinearity, so each term has exactly the stated integral on $p$
independent gauge copies including their original denominators.

For any fixed comparison matrix $L$, including zero, there is an exact
physical-point split
\[
 Q=L+
 \frac{C^0-D^0 L}{D({\bf1})}+
 \frac{C^u-D^u L}{D({\bf1})}+
 \frac{\displaystyle\sum_{\alpha\ \mathrm{remaining}}
              [x^\alpha](C-DL)}{D({\bf1})}.                      \tag{4}
\]
The middle numerator with superscript $u$ is the single signed unit
after ordinary subtraction in this convention. Thus even for singular
$B^{[0]}$ one can report this contribution with a stated $L$ and the
full denominator. It is generally convention dependent.

When $B^{[0]}$ is invertible take $L=(B^{[0]})^{-1}J^{[0]}$. In this
case the response based at zero sector is intrinsic to the chosen rows
and representatives,
\[
 \boxed{\quad U_\sigma=\frac{C^u-D^u L}{D^0}
       =(B^{[0]})^{-1}\big(J^{[\sigma]}-B^{[\sigma]}L\big).\quad} \tag{5}
\]
Both sides are the derivative of $B(x)^{-1}J(x)$ at $x_0=1$,
$x_{k\ne0}=0$, in direction $x_\sigma$. Its contribution to (4) carries
the extra factor $D^0/D({\bf1})$. Equating (5) to the physical charge
would require eliminating the rest of (4). If the zero-sector matrix is
singular, a Taylor expansion about that matrix can fail altogether.

## 3. Resolve representative mixing within the unit term

Assign an integer label $c_i$ to each field and $-d_b$ to the spectator
in each row. For a flux of label $s$ put
\[
 h^B_{bi}=(c_i-d_b)/4,\qquad h^J_{bi}=(c_i+s-d_b)/4 .
\]
Each entry of actual sector $k$ carries mismatch $m=k-h$. This includes
all lower terms, counterterms, vacuum subtractions and the crossed
contractions of (2). One may keep each term separately by expanding (1)
linearly. If the fields have definite charge modulo four in the stated
product prescription, nonzero entries have integer $h$. With unrestricted
raw words one can use $4m$ as the integer tag instead.

In each determinant permutation the sum of the nominal labels is independent
of the permutation. It is $h_D=(\sum_i c_i-\sum_b d_b)/4$ for $D$ and
$h_D+(c_i+s-c_a)/4$ for $C_{ai}$. Hence the true net sector equals this
sum plus the total mismatch. To distinguish compensating mismatches keep
a separate mark for **each** nonzero $m$ in each entry. More explicitly,
replace every entry $B^{[k]}_{bi}$ by
$y_{B,b,i,4k-4h^B_{bi}} B^{[k]}_{bi}$ and likewise for the flux.
After the extraction in §2, evaluation at $y=1$ minus evaluation
with all nonzero-mismatch marks set to zero gives precisely the part
with at least one mismatch. This is an exact projection even when positive
and negative mismatches sum to zero. In (4) take the same fixed $L$ in
both evaluations. If $L$ itself is to be resolved, keep its own marked
Cramer numerators and denominator, clearing that denominator first.
Mixing *within* one integer charge can also be tracked by individual
summand labels, but is invisible to charge alone.

For example, take matched row labels $d_b=c_b$ in the
[reflected convention of First (1)](../overlap_adjoint_20261205/reduced_differential_20261228/First.md).
Choose lifts $c_i=-r_i$ on the reduced letters and $s=-1$. For the three
proposed arrows through weight four, the flux numerator has nominal sector
\[
    (c_i+s-c_a)/4=(-r_i-1+r_a)/4=-1
\]
for $(r_i,r_a)=(5,2),(5,2),(7,4)$. With pure representatives the three
numerators therefore have total $\nu=-4$, while the ordinary determinant
has zero total index. The mirrored convention reverses the sign. If a
charge entry changes $r$ by $1-4j$, the same argument gives $-j$.
These are cofactor identities. A total of $-1$ still permits $(-2,+1)$
on two copies, even with no representative mixing. A Fourier coefficient
in the single angle of the physical theory cannot separate those terms.

## 4. A case where the single unit suffices

Suppose the entries are pure and $d_b=c_b$, with $B^{[k]}=0$ for $k>0$
and $J^{[k]}=0$ for $k>0$. Then every denominator monomial has all
indices zero. Every numerator of nominal sector $-1$ has one $-1$
and all others zero. In this case $D^0=D({\bf1})$, (5) is the **entire**
corresponding entry and a nonsingular physical test already guarantees
a nonsingular ordinary zero-sector test. The same conclusion holds if
the exclusions are proved just for the contributing determinant products.
This follows from the sign of a sum of nonpositive integers.

The one-sided support in this corollary is an extra condition. In
particular the examples of nominal labels do not establish it on the
physical limit. Equations (1)–(4) require no such condition. They do
not supply a physical dictionary or prove that a unit response is nonzero.
