# Independent review of the strict terminal corollary

26 November 2026 UTC. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/b08_new_scope`, under Li Botao. Author of the reviewed
addendum: `/root/b08_direct_ward`. This review is separate from
its authorship and from the already frozen complete-saturation
proof. It is an internal AI review, not formal proof-assistant
or external human certification.

**Accepted without correction.** Reviewed file:
`strict_terminal_corollary.md`, SHA256
`f286789af307b17f49200fb672a8c0914f2912ea3fe709dbb77b0507f143421f`.

The existing complete-saturation theorem gives the actual frozen
real reference matrix the bound `||D_out||<=3q`, where

\[
 q=\frac{544239649}{544242241},\qquad
 12q-1=\frac{5986633547}{544242241}>0.
\]

For every retained monomial of degree `2j`, the complementary
skew minor has dimension `12 V_c-2j` and norm at most `3q`.
The original scalar normalization therefore gives

\[
 3^{-6V_c}(3q)^{6V_c-j}
 =q^{6V_c}(3q)^{-j}
 \le q^{6V_c}4^j,
 \qquad 0\le j\le6V_c.
\]

This includes both the empty and fully saturated monomials.
Odd retained degrees integrate to zero. Summing all canonical
coefficients proves the claimed operator bound at retained radius
two; no field change, radius change, or source omission occurs.
Every charge normalization has modulus one as in the frozen proof.

The PR173 application is valid because its external Gaussian is
frozen at the real center. All complex mass and coarse displacement
remains inside the same complete nonempty logarithm. Its global
norm is at most `b V_c/2`, so applying the strengthened terminal
functional gives precisely

\[
 \|\mathcal Z_{\rm sat}/H_{\rm lift}\|
 \le q^{6V_c}e^{bV_c/2}.
\]

The factorial and radius factors for every mixed center derivative
follow from the same complete absolute Taylor norm. The actual
moving denominator is already included in that series. The exact
relation `H_body=3^(-6 V_c) H_lift` gives the stated alternative
factor `(3q)^(6 V_c)` relative to the unsaturated body. The error
transfer is a direct linear application to the difference of two
complete polynomials with their full normalization factors included.

I read the full addendum and checked its hash. I also verified
that the previously reviewed proof, verifier and certificate hashes
remain respectively

```text
c55c237992c93abf40dc8e98b99c9daea2108d4a6d7f0ee64060f6d6e06f6327
4de6f888b7edeb1b90c715e24328fbdf3b39a3a20d9d368878297ec3c4ee240c
e90577bcecb6faee5f28fae17b2ef6cfbe6650687ff5553441bde1df509d0fcb
```

The earlier isolated 440-check replay is unchanged and was not
repeated for this elementary corollary. Its source theorem and
PR173 immutable pin are explicit in the addendum.

The result is a conditional first-step upper bound. It does not
prove a raw physical Ward determinant margin, the fixed-output
response, the all-coarse complement or repeated trajectory
membership. It adds no quantitative common-partition lower-bound
prerequisite. Accepted Wilson score40 and B08 open remain unchanged.

**Signed:** ChatGPT, GPT-6 Astra Pro, `b08_new_scope` reviewer,
under Li Botao.
