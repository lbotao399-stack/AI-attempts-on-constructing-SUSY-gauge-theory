# Spatial path laws relative to both Wilson current norms

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18 at B08.3.5, D01–D04 and E07.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the target](wilson_marked_paths_target_dec23.md),
[the tail (1)–(6)](wilson_marked_paths_tail_dec23.md) and
[the columns (1)–(5)](wilson_marked_paths_columns_dec23.md)
through **0585e2d2aad1b5664547d49fe8e8b829eb81747e**.

## 1. The one-copy and two-copy tests

Use either of the following two choices, with the same number
of copies for both sides of a measurement.

* In one copy use any of the potential columns of
  [charged tails (1)–(3)](wilson_charged_tails_dec13.md), including
  their allowed shifts. In particular use the electric and
  magnetic linear combinations of the measured insertion at
  $v=N/3,N/3\pm1$ and the adjoints, with arbitrary polarizations.
  Include the stated lower mass of the spectral intervals if
  using their interval columns. The vacuum column $(\rho')^{1/2}$
  is allowed.
* In two independently integrated copies use any $\Phi(z)$ of
  columns (1)–(3), allowing the coefficients to depend on the
  mass and cutoff. The pairing at identity gives exactly the
  three Gram readings of columns (2). A general insertion on
  these columns is a measurement in that spectral representation.
  Its energy multipliers need not be a single local insertion
  at a prescribed time in each of the two original histories.

Write $\Psi_1,\Psi_2$ for the chosen columns with a common
spectator space, $D_i=\|\Psi_i\|_2$. Finite lists of output
components use their ordinary Hilbert space metric. In each
copy use $T'$ of the columns and the isometry
$J=W B^{-1/2}$ on the original potential space, with $W$
here the spatial lift of tail §1. Indeed $W^\dagger W=B$
and $J T' J^\dagger=GG^\dagger$ on the range, with the
projection onto physical states understood. This follows
by equivariance of $W$ and $B$ and the definition of $G$.
Thus $J\rho'J^\dagger=\rho_s$. In the following pairing
apply $J$ on every output copy, denoting the result by
$\widetilde\Psi_i$.

On the output slice of either copy select a directed straight
path $P_*$ of spatial length $1\le L\le N$. Write $U_{\rm out}$
for all output spatial links except its bonds, including the
other copy's links when present. Insert a Borel multiplier
$f(U_{\rm out},U(P_*))$ of modulus at most one. Insert also
a total of $p$ original ordered rows of Euclidean norm at most
one on the output slices, with coefficients measurable in
$U_{\rm out}$. In each copy use the single joint centered
matrix from [the coherent lift (1)](wilson_thermal_lift_dec20.md).
This means
$\widetilde F(Y)^{-1/2}\widetilde F(Y)[\mathcal O]\widetilde F(Y)^{-1/2}$
for its full ordered word $\mathcal O$, including all contacts.
Write $H(f)$ for the multiplication by $f$ and these matrices.
The compression by $J$ gives the original potential-centered
insertion since the integral in $Y$ restores $F(U)[\mathcal O]$.
For the one-copy measured insertion this is precisely
$T^{-1/2} A_1 T^{-1/2}$ on kinetic columns by polar conjugation
in [measured patch (1)](wilson_measured_patch_dec22.md).
Indeed $A_1=K^{1/2}C_1K^{1/2}$ on the physical space, and
$B^{1/2}K^{1/2}=U T^{1/2}$ gives the relative matrix
$U^\dagger B^{-1/2}C_1 B^{-1/2}U$. For integral times in a
separated history one splits the two arc lengths at the
measured slice. At an odd separation $v$ use shifts of
$1/2,-1/2$ on the two measured columns to make those two
lengths integral, retaining the spectator powers by the
opposite shifts. Both neighbors of the measured cut must
be free of the outer clover placements.

Let $\bar f$ integrate the last argument against probability
Haar, with everything else held fixed. Then
$$
 \boxed{\displaystyle
 \left|\langle\widetilde\Psi_1,
              (H(f)-H(\bar f))\widetilde\Psi_2\rangle_2\right|
 \le C C_J^p D_1D_2
      \left(\sqrt{\frac{\beta^{31/32}}N}+e^{-cL/\beta}\right).}       \tag{1}
$$
The constants are uniform in mass and in the specified unit
balls. This estimates total variation by testing all bounded
functions. It includes the full singular-field contribution
through the coherent representation.

## 2. Proof in the two spaces

The columns are invariant under simultaneous spatial translation
of output and corresponding spectator. For two copies the
translations are independent. The constant profiles and the
transfer have this symmetry. Each energy multiplier acts by
the same scalar on every pair of transfer eigenspaces, so
degeneracies do not change the assertion. Consequently the
pairing of an output test is unchanged on translating its
entire dependence in the marked copy. The unitary used on
its spectator is identical on the two columns and cancels
by trace cyclicity.

Fix a left translate $g=\exp(tX)$ in place of Haar, with $X$
a norm-one direction, and subtract this translate of $f$.
Use the $d=N^2\lfloor N/L\rfloor$ disjoint translates of the
path on parallel lines as in path §3. Translate all other test
data with the selected path, including any coefficient maps.
The norm of the subtracted operator is bounded by $2C_J^p$
by the coherent lift. On each translated test, the rows are
independent of the selected path bonds and their centered
matrix involves only the auxiliary links and the remaining
original links. The prefix circle thus acts on this difference
only through the product argument. Its mean around the circle
is zero and its period divides $2\pi/L$, as left translation
by $g$ just shifts that argument along the circle. Hence
it has zero compression to the low frequencies on both sides,
as in [path §5](wilson_thermal_path_dec20.md).

Divide the differences by $2C_J^p$ and apply tail (6) to their
average $M$. In two copies the high projections are $E_i\otimes1$
or $1\otimes E_i$. The extra normalized density has trace one,
so (1) and (5) of the tail proof apply unchanged, with
$\rho_s\otimes\rho_s$ in place of $\rho_s$. By charged tails (3)
or columns (4), the two factors in the last pairing of tail §2
are bounded by $C D_1,C D_2$. Since $dL\ge N^3/2$,
$$
 \frac{k}{d}\le
     C\left(\frac{\beta^{31/32}}{N}
          +\frac{\beta\log N}{N^2}
          +\frac{\beta}{L}e^{-c L/\beta}\right).
$$
This proves (1) by integration in $g$ after decreasing $c$.
Use the trivial operator estimate for $L<C\beta$. The direction
is held fixed throughout each application of tail (6).
No commutation with the directions of other tests is needed.

For disjoint straight paths in either copy with arbitrary
orientations, take the same joint test of all path products
and all unselected links. Keep row coefficients independent
of the union. The error for product Haar is bounded by the
sum of (1) over the list by telescoping, with both $D_i$
unchanged. Bond disjointness is essential. Repeated occurrences
of one path use one common variable. For example
$U(P_*)U(P_*)^{-1}=1$ even after the replacement, whereas
using two independent Haar variables gives mean zero.

## 3. The two Ward readings

For a real test $f$ with Haar mean $b$ constant, no extra rows,
write $M_i(f)=\operatorname{Re}\langle\widetilde\Phi_0,
f\widetilde\Phi_i\rangle_2$ for the columns of (1) there.
Put $\epsilon=\sqrt{\beta^{31/32}/N}+e^{-cL/\beta}$.
For every complex $z$ the quadratic form error satisfies
$$
 \left|\langle\widetilde\Phi(z),(f-b)\widetilde\Phi(z)\rangle_2\right|
                 \le C\epsilon\,\|\Phi(z)\|_2^2 .
$$
In particular, using the mixed estimate directly,
$$
 \boxed{\begin{aligned}
 |M_0(f)-b NW/g^4|
      &\le C\epsilon\, NW/g^4,\\
 |M_1(f)-b N\widehat\delta/(Z_N^2 g^4)|
      &\le C\epsilon\,\sqrt{NW/g^4}\,\|\Phi_1\|_2,\\
 |M_2(f)-b N^2 P/(Z_N^2 g^4)|
      &\le C\epsilon\,\sqrt{NW/g^4}\,\|\Phi_2\|_2 .
 \end{aligned}}                                                       \tag{2}
$$
In (2) $W$ is again the Wronskian. The first line is relative
even to its exponentially small value. The other two lines
retain the actual mixed readings and both norm factors. Division
by either mixed reading is not justified by these inequalities.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
