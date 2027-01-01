# A single source and the index outside its ball

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Assume the physical field comparison,
the unbroken Ward identity and the conventions of
[Axial inversion](axial-inversion.md) and, on the same schedule,
[separated index density, Theorem 1(b)](../overlap_adjoint_20261205/overlap_index_density_separated_dec27.md).
Use the [corrected reference ket](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md).
The result is a representation of the lowering coefficients by
ordinary and index-weighted overlap expectations. It requires no
action of the supercharge on the high field inside the expectation.
No evaluation of the expectations is assumed.

## 1. A different subtraction

Let $v\in A_{N,r}$ at fixed interior level. Use the actual pair
maps $i,\pi$ of Axial inversion (5) and put $U=jiv$, of parity $p$.
For a word $W$ inside the region bounded by the exterior probes, $P W$ has the
meaning of (2) there, including the list of input profiles.
Define the row data $H_r(v)$ by using **the same inverse ordinary
matrix as for $P$** on the following column, with $O$ the exterior
in the indicated row:
\[
       (-1)^{p+1}\gamma\,
       \omega_\infty\big((\mathcal A-r) U\,(qO)\big).                 \tag{1}
\]
The notation $-r$ means subtract $r$ copies of the unshelled word.
In particular this uses a single integer even if $iv$ has terms in
different axial spaces. The probes can be chosen in the low
multiplet as in Axial inversion §2. Use every term of the graded
Leibniz rule on the exterior with the parity of the preceding
exterior factors. There are no overlapping supports.

By invariance, (1) reads $P\gamma q((\mathcal A-r)U)$.
By (1) of Axial inversion, acting on the input,
\[
 \begin{aligned}
  P\gamma\mathcal K U-H_r(v)
    &=P\gamma\big(\mathcal J U+(r-\mathcal A)qU\big)\\
    &=\big((1+r)1-F\big)iT v .
 \end{aligned}                                                       \tag{2}
\]
Here $\mathcal J U$ has the same exterior readings as $qU$ since
the cutoff is one at $U$ and zero at the exterior. Use $di=iT$
in the second line. Equation (2) uses no interchange of $q$ with
$P$. The new subtraction changes the inverse problem. The term
$dF$ in the projected commutator is replaced by a measured
response and $r\,di v$. This step uses the varied probes in (1).

Let $L_v$ be the direct sum of the target spaces
$A_{N-4s,r+1-4s}$ for $s\ge1$, let $p_v$ be coordinate projection
to that sum, and let $j_v$ be inclusion. One can restrict to the
corresponding opposite spin when $v$ is in an isotypic component.
Write $F_A=\pi F i$ and put
\[
 \begin{split}
 M_v &=p_v((1+r)1-F_A)j_v ,\\
 b_v &=p_v\pi(P\gamma\mathcal K U-H_r(v))
                   -p_v((1+r)1-F_A)T_0 v .
 \end{split}
\]
Then
\[
                 Xv=j_v M_v^{-1} b_v,\qquad
                 \|M_v^{-1}\|\le (4-\eta)^{-1},
 \quad \eta=\|F_A-R_A\|_{\rm op}<4.                                  \tag{3}
\]
Indeed (2) after applying $p_v\pi$ gives the equation, and $M_v$
differs by at most $\eta$ from the diagonal with entries $4s$.
An empty sum means $Xv=0$. Only target spaces of this one source
are coupled. With a measured $\widehat M,\widehat b$ at distances
$\delta_M,\delta_b$ and a trial $x$, the error bound is
\[
  \|j_v x-Xv\|\le
  \frac{\|\widehat M x-\widehat b\|+\delta_b+\delta_M\|x\|}
       {\sigma_{\min}(\widehat M)-\delta_M}
\]
when the denominator is positive. This bound is in normalized
coordinates before applying any cohomology row.

## 2. Reading (1) from links and exterior operators

Write $\sigma=1$ for the dotted charge and $-1$ for the reflected
undotted charge. Thus $\mathcal A=\sigma R_\mu(\partial_\mu\chi_l)$.
Let $\bar\chi=1-\chi_l$ on the physical torus. For a cutoff word $W_N$
of centered letters define
\[
       \mathcal I_a W_N=
       \sigma\big(\nu(\bar\chi)W_N-\delta_{\bar\chi}W_N\big)-a W_N,
 \qquad
       \nu(f)=\sum_z f(a_Nz)\operatorname{tr}[\Gamma(1-D)]_{zz} .       \tag{4}
\]
Here $N$ on cutoff words denotes the regulator and is unrelated to
the jet grade. The derivation acts on each centered letter $X_z$
by $\bar\chi(a_Nz)\Gamma X_z$, leaving all link coefficients fixed.
Use the actual prescribed word including its subtractions. For a
raw polynomial first undo the auxiliary contraction as in
[Signed extraction §1](signed-charge.md).

On the support of the gauge weight, at fixed links and **in the
unnormalized fermion expectation**,
\[
 \mathcal I_a W_N\ \sim\
      \sigma(\delta_{\chi_l}W_N-\nu(\chi_l)W_N)-a W_N .               \tag{5}
\]
The difference is $\sigma(\nu(1)-\delta_1)W_N$ and its matrix
element vanishes in every index sector by the filled-state
identity. Thus the compact-profile theorem applies to (5). There
is no use of a limit theorem for the growing support of $\bar\chi$.
It follows in the original normalization that
\[
 \lim_{d\to\infty}\lim_{N\to\infty}\omega_{d,N}(\mathcal I_a W_N)
         =\omega_\infty\big((\mathcal A-a)W\big)                     \tag{6}
\]
when the shell has positive distance from the profiles, with the
schedule and subsequences of the cited theorem. All transformations
defining the finite row list at a fixed $l$ are finite linear
combinations. For $F$ use $a=0$, $W=UO$ with each required input.
For (1) take $a=r$, $W=U(qO)$ and multiply by the sign and
$\gamma$. The $qO$ here is the specified low variation **lifted
as a physical field**. No bare supersymmetry at cutoff is needed.
The term $P\gamma\mathcal K U$ in (2) is another separated reading,
of the trace spinor fixed by the multiplet. All these limits use
the same trajectory, with the ordinary determinant nonzero
eventually at the iterated limits by the choice of probes.

If the microscopic supports lie in the respective plateaus then
$\delta_{\bar\chi}$ in (4) acts on the exterior alone. For a
homogeneous exterior term of actual integer charge $a_{\rm out}$
this simply multiplies the word by
\[
                \sigma\big(\nu(\bar\chi)-a_{\rm out}\big)-a .
                                                                        \tag{7}
\]
No charge is assigned to a mixed interior field. For nonlocal
tails one keeps (4) on all letters until an estimate justifies
discarding them. Neither the two terms of (4) nor individual
integer sectors are asserted to converge separately. In particular
$\nu(\bar\chi)$ is a real profile reading, not a count of
instantons in a subvolume.

## 3. Three rows of physical interest

Take a diagonal cycle $v$ and a diagonal cohomology row $\rho$
on the first target, extended to zero on all further targets and
annihilating incoming diagonal boundaries. Normalize both in the
specified physical coordinates. Now the $T_0v$ subtraction vanishes
**exactly**. With $\lambda_v=\rho j_v M_v^{-1}p_v\pi$ one has
\[
       \boxed{\quad
           \rho X_1v=\lambda_v\big(P\gamma\mathcal K U-H_r(v)\big).
              \quad}                                                  \tag{8}
\]
The left side is unchanged under replacing $v$ by a homologous
cycle, since $T_0 X_1+X_1 T_0=0$. The matrix and the right side use
the actual finite-level cycle, not just its free limit.

For the three candidate maps of
[Physical Theorem 9](../overlap_quantum_supercharge_rigidity_20261229/physical.md)
the targets **before** the diagonal cancellation are

| source | possible jet targets in (3) | charge subtracted in (1) |
|---|---|---:|
| $(10,5)$ | $(6,2)$ | 5 |
| $(14,5)$ | $(10,2)$ | 5 |
| $(16,7)$ | $(12,4)$ and $(8,0)$ | 7 |

For the first two rows the entire inverse is a perturbation of
$1/4$ times the identity on a single grade. For the third, even
though there is no diagonal cohomology at $(8,0)$, the projected
axial matrix need not preserve that grade. In the two-space order
of the table write $M_v$ in blocks $A,B,C,D$ and $b_v=(b_1,b_2)$.
Then the first target is
\[
             (A-BD^{-1}C)^{-1}(b_1-BD^{-1}b_2).                      \tag{9}
\]
The second inverse in (9) exists since $D$ is within $\eta$ of
$8\,1$. The first exists by (3). A nonzero value of (8) gives
rank one on the indicated cohomology line. This is a test for each
of the three ranks, with no assumption about multiplication.
Their values require the signed measurements in (6) and a choice
of normalized physical cycles. In particular the inverse estimate
cannot exclude a vanishing trace-minus-response numerator.
