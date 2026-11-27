# Complete original current coefficients have at most a second-order mass pole

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/physical_ward_research.
The coordinator /root proposed recording the degree-refined corollary.
Input: 2ff35ee69e7c133c65a9efdfd465145e667ff2aa, PR166, Issue149,
task cliff40-15; bounded Wilson B08.5/C14 evidence. No gate credit.

Fix any original compact gauge configuration, any finite admitted
lattice, and any finite family of complete original clover-current
rows, with all four output spinors of each current. Every requested
ordered source coefficient is retained. The rows are the original
mass-independent currents; fixed physical normalizations, fixed
coupling factors and prescribed mass-independent linear smearings
do not change the statement.

Use the original source coefficients \(P_{m,I}(U)\), the original
vacuum coefficient \(w_m(U)=P_{m,\varnothing}(U)\), and the full
source ordering in [the companion proof](clover_current_kernel_obstruction.md).
That proof classifies the full bare-zero kernel and establishes its
semisimplicity. Its exact source and thermal conventions are retained.

## 1. Entire source family and exact pole orders

At this fixed configuration, the normalized coefficients are rational
functions of the bare mass wherever \(w_m(U)\ne0\). Their meromorphic
extensions through \(m=0\) satisfy

\[
\boxed{\begin{aligned}
\frac{P_{m,\varnothing}(U)}{w_m(U)}&=1,\\
P_{m,I}(U)&=0 &&(|I|\text{ odd}),\\
m^{\min(k,2)}\frac{P_{m,I}(U)}{w_m(U)}
&\text{ is analytic at }m=0
&&(|I|=2k,\ k\ge1).
\end{aligned}}
\tag{1}
\]

Thus the complete two-source sector has at most a first-order pole,
and every higher even sector has at most a second-order pole. This
statement concerns every original ordered subset, not a chosen source
sector. At every fixed positive choice of the original external source
radii, multiplying the complete weighted coefficient norm by
\(|m|^2\) makes it locally bounded through zero. The finite full
coefficient sum proves this bound at the fixed lattice, fixed field
and fixed source family; it does not assert analyticity of an
absolute-value norm.

## 2. Full-matrix proof

The complete kernel dimensions are \(0,4,8\). If the dimension is zero,
the original vacuum coefficient is nonzero at zero mass, so division
preserves analyticity of every full polynomial coefficient.

If the dimension is four, the complete determinant has a zero of
order four and the original Pfaffian has a zero of order two. Hence
\(w_m(U)/m^2\) is analytic and nonzero at zero. Every unnormalized
source coefficient is a polynomial in \(m\), giving the exact identity

\[
m^2\frac{P_{m,I}(U)}{w_m(U)}
=\frac{P_{m,I}(U)}{w_m(U)/m^2},
\tag{2}
\]

whose right side is analytic at zero for **every** source subset.
All physical rows and all remaining eigenvalues are still in both
polynomials in (2).

For a two-source coefficient, append those two source rows to the
complete original skew matrix. The original four-dimensional kernel
has at least two independent vectors annihilated by these two rows.
Those vectors, with zero appended source coordinates, are kernel
vectors of the complete augmented matrix. Its Pfaffian vanishes.
Therefore \(P_{0,I}(U)=0\) when \(|I|=2\), and the full polynomial
\(P_{m,I}(U)\) is divisible by \(m\). Equation (2) strengthens to

\[
m\frac{P_{m,I}(U)}{w_m(U)}
=\frac{P_{m,I}(U)/m}{w_m(U)/m^2},
\qquad |I|=2,
\tag{3}
\]

again analytic at zero. This argument uses the whole augmented
matrix; it does not remove any physical kernel coordinate.

If the dimension is eight, every original fundamental plaquette is
\(I_2\) or \(-I_2\), and every original clover vanishes everywhere.
All rows in the stipulated pure clover-current family are therefore
zero at this configuration for every mass. Its nonempty source
coefficients are identically zero as polynomials in \(m\); its
normalized vacuum coefficient extends as the constant one. This
does not assert the same conclusion for additional raw gluino rows:
those can saturate the eight-dimensional physical kernel and have
their own original coefficients.

Finally, the original full fermion dimension is even, and the
quadratic action contains only even degrees. This gives the odd-degree
vanishing in (1) with all source tags present. These cases prove the
complete statement.

## 3. Sharpness, physical normalization and scope

The exact complete thermal Wilson field in the companion proof
attains the second-order pole using all four spinor outputs of one
original current:

\[
\lim_{\substack{m\to0\\m\ne0}}
m^2\frac{|P_{m,I}(U)|}{|w_m(U)|}
=\frac{4096}{625N^8}>0,\qquad |I|=4.
\tag{4}
\]

Its full two-source covariance residue is also nonzero, so the
first-order bound in that sector cannot be replaced by analyticity
for every original coefficient. Scaling the four current rows to
the canonical fine physical current multiplies the right side of
(4) by exactly \(a^{-14}g^{-4}\).

The radius of analyticity and the bounds on the analytic functions
in (1)–(3) may depend on the complete fixed gauge configuration.
This is not a bound uniform over gauge links or over the cutoff.
It supplies no domination permitting an exchange with the original
gauge integral, and no estimate of the normalization on an actual
negative critical-mass domain. No statement about cancellation of
a particular theta interface coefficient follows from it.

The companion's **33 declared exact checks** verify its complete
finite configuration and nonzero residue. This corollary adds no
new finite-check count: equations (1)–(3) are the analytic
consequence of the full kernel classification and complete
Pfaffian polynomial identities. No formal proof or external human
review is claimed.
