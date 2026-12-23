# A polynomial detecting the odd norm with no parity cancellation

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18 and D10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [cylinder and original spin conventions](wilson_effective_target_dec23.md)
and [odd slabs (1)](wilson_effective_odd_dec23.md)
at **4f579966e8e8b5d03a47036b774f6966274032bf**.
The following calculation uses no approximation of an
eigenvector in the long direction.

## 1. Which even state to use

In the $x$ transfer write $T=S K S$ on singlets as in
[parity §§1–2](wilson_cylinder_parity_dec22.md).
Here $S=(vF_m^{\rm can})^{1/2}$ on the transverse slice,
$K$ is its product kinetic convolution, and $U$ denotes
fermion parity. Thus
$$
      Z_2=\operatorname{Tr}T^{L_1},\qquad
      Z_1=\operatorname{Tr}(U T^{L_1}),\qquad
      \lambda=\|T\|,\qquad q=\lambda_{\rm o}/\lambda .
$$
The slice has $N^3$ sites, including the true temporal
spin seam. With $C$ an absolute constant,
$$
   \|S\|+\|S^{-1}\|+\operatorname{Tr}T
                          \le e^{C N^4},\qquad
                    \lambda\ge e^{-C N^4}.                          \tag{1}
$$
Indeed each of the two pairing exponentials and its inverse
has norm at most $e^{9N^3}$, and the middle exterior factor
has eigenvalues given by products of at most $6N^3$ numbers
in $[1+m,7+m]$, by [signed pressure (2)–(4)](wilson_signed_pressure_dec12.md).
There are $3N^3$ magnetic faces and $\beta\le N$.
The full kinetic trace is $2^{6N^3}$ by the one-link
trace one. For the last bound use $K^{1/2}S^2K^{1/2}$
on the constant gauge vector times the Fock vacuum, both
invariant. The trivial convolution eigenvalue on each
bond is at least $e^{-2\beta}$, and the two centerings
have the same nonzero spectrum.

Suppose $q\ge1/2$. Choose a normalized odd eigenvector
$v_{\rm o}$ for $\lambda_{\rm o}$, with a definite temporal
center sign $\epsilon$. This is the flip $C_0$ in parity §1.
For every sufficiently large integer $l$,
$$
        \operatorname{Tr}\left(\frac{1+\epsilon C_0}{2}UT^l\right)
                   \ge0 .
$$
Indeed view the same changed plaquettes in physical time
with a spatial center projection as in parity (2). Changing
the long period leaves the transverse $T$ unchanged. Hence
the even norm **in this same center sector** is at least
$\lambda_{\rm o}$. Otherwise its trace at power $l$ is
bounded by its trace at power one times its norm to power
$l-1$, while the odd trace is at least $\lambda_{\rm o}^l$.
Choose a normalized even eigenvector $v_{\rm e}$ there
of eigenvalue $\lambda_{\rm e}\ge\lambda_{\rm o}$.
No multiplicity assumption on the leading eigenvalue enters.

## 2. Two transverse polynomials

Let $P$ project on total doubled kinetic label at most
$D=N^7$ on **all** $3N^3$ transverse bonds. For either of
the two eigenvectors $v_i$, $i={\rm e},{\rm o}$,
$$
 S^{-1}v_i=\lambda_i^{-1}K S v_i,\qquad
 \|(1-P)S^{-1}v_i\|\le e^{C N^4-4D},\qquad
 \|P S^{-1}v_i\|\ge e^{-C N^4}.                                     \tag{2}
$$
Use the upper Bessel estimate in [cuts §2](wilson_effective_cuts_dec23.md)
on the product, then (1) and $\lambda_i\ge\lambda/2$.
For the last bound $\|S^{-1}v_i\|\ge 1/\|S\|$.
The projection preserves the site action, center sign
and parity. Normalize $P S^{-1}v_i$ to a vector $f_i$.
As a function of the links it has degree at most $D$,
and $\|f_i\|_2=1$ in gauge and Fock variables together.
Its component expansion in fundamental matrix entries has
absolute coefficient sum at most $e^{C N^8}$.

To see the last count, the number of orthonormal modes
including Fock indices is at most
$2^{6N^3}(D+1)^{9N^3}$, by the label count of passage §3.
Each coefficient has modulus at most one. A doubled label
$l$ is realized on the symmetric power of $l$ fundamental
copies. A unit vector there has coefficient sum at most
$2^{l/2}$ in the tensor basis. The two ends and the
Peter–Weyl normalization thus cost at most
$2^l\sqrt{l+1}$ per link. Multiply and use the total
label bound.

## 3. Making a map in only one direction

Let $|0\rangle$ be the Fock vacuum. On two consecutive
$x$ slices with transverse gauge variables $Y,Y'$ require
the following two **unbalanced** coherent matrices before
magnetic multiplication:
$$
        |f_{\rm e}(Y)\rangle\langle0|,
               \qquad |0\rangle\langle f_{\rm o}(Y')| .             \tag{3}
$$
They intertwine the site rotations. Each is a polynomial
insertion for the original coherent integral. Here are
the size and grading details, using [coherent map (4)–(9)](signed_pressure_dec12_inputs/source_transfer_theorem.md)
with $6N^3$ modes on this slice.

Multiply the insertion by the exponential opposite to
the quadratic in (4) of that source. The product is
finite in the Grassmann generators. Its coefficients
are link polynomials, since the spatial pairing and
$B$ in that formula are linear combinations of the
adjoint shifts and the identity. In the coherent outer
product the row and column occupation sets give, up to
their fixed exterior sign and the displayed power of
$\sqrt{2\kappa}$, the corresponding distinct monomials in
$\psi$ and $\bar\psi$. To extract just one matrix unit
multiply by the complementary monomial, with the inverse
coefficient and the sign taking the product to the
chosen Berezin top order. No other row and column give
that top product. Include the conversion to the
canonical density $(2\kappa)^{-6N^3} F_\kappa$ and the
canonical variables of signed pressure §3. Since
$2\kappa=1/(4+m)$ is in a fixed compact positive interval,
these factors cost at most $e^{C N^3}$. The inverse
quadratic exponential costs at most $e^{C N^3}$ in
coefficient sum by the finite hopping count, and adds
at most $C N^3$ to total degree. The proper spin rotation
back to the original axes costs at most $e^{C N^3}$ as
well. The matrix unit and its complement have the same
fermion parity. This proves (3) with coefficient sum
at most $e^{C N^8}$ and degree at most $C N^7$.
Site averaging can also be used since the source map
intertwines it. No inverse fermion determinant is used.

To remove the scalar weights set $s$ equal to the Wilson
action of the two transverse sets of faces and the faces
crossing this one step, in the actual spacetime links.
Thus $0\le s\le C N^4$ and the coefficient sum of $s$
is at most $C N^4$. Multiply (3) by the single scalar
polynomial
$$
                  \sum_{\substack{0\le r\le N^8\\{\rm powers}}}
                                      s^r/r! .
$$
Here the two transverse magnetic multipliers and the
kinetic kernel together have scalar factor $e^{-s}$.
The resulting scalar is between $1-e^{-N^7}$ and one for
large $N$, by the exponential series tail and
$r!\ge(r/e)^r$. Its inserted polynomial has coefficient
sum at most $e^{C N^4}$ and degree at most $4N^8$.
It is invariant under the gauge group and the temporal
center flip. The two factors in (3) acquire the same
center sign, so the whole observable $A$ is center even
and fermion odd. All the spacetime polynomial bounds in
odd slabs §1 hold, for example with $b=20$.

Let $\mathcal A$ be its two-slice transfer insertion
replacing one factor of $T$ between centered ends.
Before including the scalar polynomial, the centered
one-slice multipliers are $S^{-1}v F[\mathcal O] S^{-1}$
with $F[\mathcal O]$ given by (3). Their two inner
inverse factors cancel the adjacent $S$ in $T$.
The crossing gauge rotation on the Fock vacuum acts
as the identity. The remaining scalar after insertion
is averaged over the crossing gauge transformations with
probability Haar and still has the same bounds. This
argument on the open step integrates the true crossing
links and preserves the Gauss projections. Consequently
$\mathcal A$ maps only odd to even and
$$
 \left\|\mathcal A-
       S^{-1}|f_{\rm e}\rangle\langle f_{\rm o}| S^{-1}\right\|
                         \le e^{C N^4-N^7}.                          \tag{4}
$$
For the error use the Hilbert–Schmidt norm of the kernel
with the two unit functions before the outer factors,
then (1). Reversing the two matrices and taking their
adjoints on swapped arguments realizes
$\mathcal A^\dagger$ by another polynomial $B$ with the
same bounds. The scalar weight is symmetric under this
exchange by reversal of the crossing links. Fix the
overall order signs by the coherent map. In particular
(2)–(4) give
$$
              |\langle v_{\rm e},\mathcal A v_{\rm o}\rangle|
                                          \ge e^{-C N^4}.            \tag{5}
$$
The reason for projecting $S^{-1}v_i$ in (2) is precisely
this matrix element. An arbitrary uniform approximation
of a general odd observable would not ensure one-way
parity support.

## 4. Lower bound on the same integral

Place the parity seam outside both insertions. For all
$x\in I$ of odd slabs §1 with disjoint supports,
$$
 \begin{aligned}
 |I^{\rm phys}[A B_x]|
   &=\left|\operatorname{Tr}
       (U\mathcal A T^{x-1}\mathcal A^\dagger T^{L_1-x-1})\right|\\
   &\ge |\langle v_{\rm e},\mathcal A v_{\rm o}\rangle|^2
                 \lambda_{\rm o}^{x-1}\lambda_{\rm e}^{L_1-x-1}.
 \end{aligned}
$$
Indeed every nonzero summand in the transfer eigenbasis
has even output and nonnegative sign inside the trace.
A single exterior ordering sign outside disappears on
taking the modulus. Since
$Z_1\le Z_2\le\lambda^{L_1-1}\operatorname{Tr}T$, we conclude
$$
 \boxed{\displaystyle
           |I^{\rm phys}[A B_x]|/Z_1
                      \ge e^{-C N^4} q^{L_1-2}.}                    \tag{6}
$$
This comparison allows an arbitrarily small difference
between the two leading transfer energies. Both words are
fixed as $x$ varies. They test the actual parity trace
and are not proposed continuum fields.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
