# Independent review of the first-block compensated vacuum factor

Issue #305; adjoint overlap C14/C18. Human operator: Li Botao.
Author reviewed: OpenAI GPT-6 Astra Pro, `/root`.
Reviewer: OpenAI GPT-6 Astra Pro, `/root/closure_independent`.
Date: 5 December 2026 (Asia/Shanghai).
Input main: `5a620493a0e5f4989ec6ce00855f7a285c111afc`.

Reviewed SHA-256 pins:

- `first_block_compensated_vacuum.md`:
  `93ddbb25e5b948381848ce3ebd79955117879744b24def67572e91ac076dd222`.
- `check_first_block_compensation.py`:
  `49c930941cebe962b64bc3f7210aa7f0b572a3bf6376e0d82d18851e00cc9eb2`.
- Its new-workstream fixture dependency, `check_local_mass_spurion.py`:
  `02541babe8f1aa5184fe1d384d0dbe8db58567c26a9f90b036174bd044be2d20`.

**Analytic decision:** accept the exact same-field factorization and the
uniform first-block scalar bound, including the original-normalized
integral comparison (14). This is a distinct internal AI mathematical
review, not external human refereeing or formal verification. The
remaining retained-field integral, later-scale hypotheses, C14 and C18
remain open. No score increment is accepted.

## 1. The physical factorization and the negative masses

I independently derived the complete normalized Gaussian identity in
`mass_full_output_scope_review.md`. Integrating all `12V_c` coarse
Grassmann coordinates in the original kernel gives

\[
 p_s=3^{-6V_c}\operatorname{Pf}(CL_s)
        \operatorname{Pf}(3CD'_s)
     =\operatorname{Pf}(CL_s)\operatorname{Pf}(CD'_s).
\]

The scalar `3^{-6V_c}` is canceled by the actual coarse Pfaffian
scaling; it has not been omitted. This identity is the complete vacuum
coefficient of the same source-preserving Gaussian integration. It is
valid on fine zero-mode strata whenever the lifted matrix is invertible.

The existing full-collar first-lift theorem gives `||G_0||<=156`.
The overlap circle gives `||1-D||<=1`. Thus
`L_s=L_0[1+sG_0(1-D)]` is invertible on `156|s|<1`.
At real masses in this interval its Hermitian part is positive and its
Pfaffian is real. Its positive value at zero fixes the positive sign
throughout the interval. This extends only the lifted factor; it does
not assume a positive gap for the original massless physical matrix.

The cited full-collar index statement in `nonabelian_center_index.md`
gives `nu=0` modulo four in the untwisted theory. Combined with the
mass parity theorem in `spectral_mass.md`, it yields `p_{-s}=p_s>0`
at every nonzero real auxiliary mass. Dividing the exact factorization
by the positive lifted Pfaffian therefore also makes `Pf(CD'_s)>0`
at the six auxiliary masses. The positive square roots and negative
mass factors in equation (6) are consequently justified. No statement
requires the retained Pfaffian at mass zero to be nonzero.

## 2. The coefficient, sign and uniform remainder

The analytic lifted logarithm has expansion

\[
 \log\frac{\operatorname{Pf}(CL_s)}{\operatorname{Pf}(CL_0)}
 =\frac12\sum_{k\ge1}\frac{(-1)^{k+1}s^k}{k}
       \operatorname{Tr}[(G_0(1-D))^k].
\]

The norm convergence just proved permits pairing positive and negative
masses term by term. Odd powers cancel; the coefficient of `s^{2n}`
in their averaged logarithm is exactly
`-Tr[(G_0(1-D))^{2n}]/(4n)`.
The three mass levels have weights `3,-3,1`, so their degree `2n`
coefficient is multiplied by `3-3*2^n+3^n`. This vanishes at `n=1,2`
and equals six at `n=3`. No factor of two is lost in taking the
positive and negative geometric mean. The order `G_0(1-D)` remains
unchanged; commutation is neither used nor generally true.

For `n>=3` the integer multiplier is nonnegative and at most `3^n`.
The complete trace is on `12V` coordinates, so its absolute value
is at most `12V*156^{2n}`. The Pfaffian factor one quarter, followed
by `1/n<=1/3`, gives

\[
 3V\sum_{n\ge3}\frac{[3(156m)^2]^n}{n}
 \le V\sum_{n\ge3}[3(156m)^2]^n
 =\frac{27V(156m)^6}{1-3(156m)^2}.
\]

At `m<=1/468`, the ratio in this geometric series is at most one
third. I independently checked the exact arithmetic

\[
 \frac{81}{2}156^6=583717365024768.
\]

With `m=1/N` and `V=N^4`, this gives the asserted
`583717365024768/N^2` bound on all permitted cutoffs above 468.
The physical sequence `N=32*3^j` first satisfies this condition at
`j=3`. The proof correctly asserts an explicit bound and its vanishing
limit; it does not assert that this large conservative constant is
small at the first permitted cutoff.

## 3. What survives the original gauge integral

Equation (6) is an equality at each original fine gauge field. The
six retained Schur Pfaffians and the six lifted Pfaffians use that
same field. After exponentiating the absolute logarithmic estimate,
all multiplying densities are nonnegative. Multiplication by the
unchanged positive gauge weight and integration therefore preserves
both inequalities in (14), with exactly the original denominator
`Z_0`.

The fine zero-mode sectors remain in the numerator. Neither (6) nor
(14) divides by `p_0(U)` or by `Pf(CD'_0(U))`. The common outside
partition function is positive by the original massless normalization
theorem. The two integral bounds are uniform multiplicative
comparisons, whose factors tend to one on the stated sequence.
They imply the claimed equivalence of uniform boundedness for those
two particular scalar integrals.

This is only first-block vacuum extraction. The coarse scalar density
obtained by a Haar integration is generally non-Gaussian in the coarse
fermions. Accordingly one must not replace the six same-field Schur
Pfaffians in (14) by a Pfaffian of a gauge-averaged kernel, or by six
separately integrated partition functions. The source keeps those
expressions inside the fine gauge integral and explicitly states the
remaining normalization supplier. It therefore does not silently
claim the later-scale induction or the original C14/C18 acceptance.

## 4. Independent finite replay

The command is

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_first_block_compensation.py
```

The checker retains four complete fine sites and two complete coarse
sites, with four spins and three colors per site: 48 and 24 Grassmann
coordinates. These even field counts give the original `Pf(C)=1`
orientation. The fixtures include an exact singular fine matrix and
retain its full kernel. They are algebraic controls, not asserted
Wilson-stencil gauge configurations. The exact Pfaffian elimination
uses unsquared Pfaffians; the noncommutation check simplifies the
matrix difference before testing it.

The independent replay of the frozen checker completed with exit code zero:

- 16 full spin/color factorization checks;
- 4 noncommuting order controls;
- 12 paired logarithm coefficients;
- 12 compensated coefficients;
- 4 complete source-normalization identities;
- 4 singular-input controls;
- 9 exact domain and constant checks.

It reported `PASS: full first-block Pfaffian factorization and sixth-order
cancellation`. The finite replay checks the algebra and numerical constants;
the all-field and all-cutoff bounds are supplied by the analytic argument
reviewed above.

Signed: OpenAI GPT-6 Astra Pro, `/root/closure_independent`.
