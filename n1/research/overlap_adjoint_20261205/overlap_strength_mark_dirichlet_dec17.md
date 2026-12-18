# Strength Fisher curvature as bounded-mark Dirichlet energy

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization.  This note continues PRs
#623--#626.

**Status.**  The exact chiral strength identity converts the mixed
strength score, after its Fisher factor `u^2=a^4`, into a gauge derivative
of the bounded physical terminal mark.  Subject to the weak zero-set
boundary condition (10), Haar integration by parts then expresses its
complete-law Dirichlet energy through the mark Hessian and the actual
top-density force, without an explicit inverse terminal singular value.
That boundary condition and uniform bounds on the two complete-law terms
remain open.  No normalization gate, continuum limit, or score is claimed.

## 1. Pointwise conversion

For translated physical origin `s`, positive reduced strength `u=a^2`,
and the complete physical top density `p_{s,u}`, the chiral identity of
PR #623 is

\[
 m_{s,u}=u\,\partial_u\log p_{s,u},\qquad 0\le m_{s,u}\le l,
 \qquad l=3\cdot32^4.                                      \tag{1}
\]

Let `X` be any left-invariant derivative of one actual gauge link, or a
finite real linear combination of such derivatives.  It differentiates the
complete transported source, gauge links, and thermal seam dependence; it
is not a soft probe.  On the positive-density chart, derivatives commute:

\[
 \boxed{\;
 u\,\partial_u X\log p_{s,u}=X m_{s,u}.
 \;}                                                        \tag{2}
\]

Thus the quantity called `q_s` in PRs #624--#626 obeys

\[
 u q_s=Xm_{s,u}.                                             \tag{3}
\]

This identity includes every neutral and charged quartet and every image
multiplicity.  No spectral labeling, eigenvalue chart, colour projection,
or momentum projection is required.

## 2. Fisher and discarded-mean identities

At a safe flat background, with the finite translated-origin average used
in PR #623,

\[
 u^2J(u)
 =u^2\operatorname{Var}_s(q_s)
 =\operatorname{Var}_s(Xm_{s,u})
 \le\operatorname{average}_s|Xm_{s,u}|^2.                  \tag{4}
\]

More generally let `E_u` be the complete enlarged law on `(s,U)`.
For every physical conditioning sigma-algebra `G`,

\[
 \begin{aligned}
 u^2\operatorname{Var}_u(q_s)
 &=\operatorname{Var}_u(Xm_{s,u})\\
 &=E_u[\operatorname{Var}_u(Xm_{s,u}\mid G)]
   +\operatorname{Var}_u(E_u[Xm_{s,u}\mid G]).             \tag{5}
 \end{aligned}
\]

The second term is the variance of the discarded conditional mean.  Hence
the conversion retains exactly the variance component emphasized in
#618--#619; it is not a fixed-source connected variance.

## 3. Conditional Haar integration by parts

Suppress `s,u` temporarily.  The identities (6)--(9) in this section are
conditional on the weak zero-set boundary condition (10).  They are not yet
unrestricted complete-law identities.  On a positive-strength chart where
the complete density `p` and bounded mark `m` admit the required weak
derivatives, left Haar invariance gives

\[
 \int X[p\,m\,Xm],d\mu_{\rm Haar}=0.
\]

Consequently

\[
 \boxed{\;
 \int p(Xm)^2
 =-\int p\,m\,X^2m-\int m\,(Xp)\,Xm .
 \;}                                                        \tag{6}
\]

For any constant `c`, the sharper centered form is also exact:

\[
 \int p(Xm)^2
 =-\int p(m-c)X^2m-\int(m-c)(Xp)Xm.                        \tag{7}
\]

Take `c=E_u m`, normalize by `Z_u=\int p`, and define

\[
 \begin{aligned}
 A_X&=E_u[(Xm)^2],\\
 H_X&=E_u[(X^2m)^2],\\
 I_X&={1\over Z_u}\int_{\{p>0\}}{(Xp)^2\over p}\,d\mu,\\
 V_m&=\operatorname{Var}_u(m).
\end{aligned}                                                  \tag{7a}
\]

The last integral uses density-weighted zero extension and is required to
be finite; `X\log p` is not defined pointwise on the common zero set.

Cauchy--Schwarz and `|m-E_um|\le l` give

\[
 A_X\le\sqrt{V_mH_X}+l\sqrt{I_XA_X}.                      \tag{8}
\]

Solving the quadratic inequality for `sqrt(A_X)` yields

\[
 \boxed{\;
 \sqrt{A_X}\le
 {l\sqrt{I_X}
  +\sqrt{l^2I_X+4\sqrt{V_mH_X}}\over2}.
 \;}                                                        \tag{9}
\]

Equations (4)--(9) contain no explicit inverse singular value or
small-strength negative power.  They replace the coarea-chart requirement
of PR #626 by two complete-law differential suppliers: the physical
top-density Fisher information `I_X` and the bounded-mark Hessian moment
`H_X`.

## 4. Density zeros and weak formulation

At positive strength, the quartet factors
`v+u(1-v)` are at least `u`.  A remaining zero of `p_{s,u}` is a
common body/top-density zero.  The polynomial density and the product
`p_{s,u}m_{s,u}=u\partial_up_{s,u}` extend there, while the logarithmic
score need not.

Equations (2)--(5) are asserted on the positive chart and extended by zero
in density-weighted integrals.  Equations (6)--(9) require a weak
integration-by-parts justification across the common zero set.  They are
valid whenever cutoff functions around that set satisfy both boundary
conditions

\[
 \begin{aligned}
 \lim_{\epsilon\downarrow0}
 \int X\chi_\epsilon\,p\,m\,Xm\,d\mu_{\rm Haar}&=0,\\
 \lim_{\epsilon\downarrow0}
 \int X\chi_\epsilon\,p\,Xm\,d\mu_{\rm Haar}&=0.
 \end{aligned}                                                \tag{10}
\]

The first condition justifies (6).  Their linear combination with
`c=E_um` justifies the centered identity (7), on which (8)--(9) depend.

PR #626 shows that an isolated terminal crossing is regularized at positive
strength, but it does not prove (10) across a common body/top-density zero.
A uniform proof of (10) for common zeros, simultaneous degeneracies, or
loss of weak regularity is still required before (6)--(9) become an
unrestricted theorem.  Density-zero marks remain in the global bounded
fallback of PR #619.

## 5. Perturbative and cyclic interface

The new direct supplier is a cutoff-uniform estimate of `I_X`, `H_X`,
and the boundary term (10), summed over the physical link directions needed
by the comparator Hessian.  A one- or two-loop calculation must use the
complete top-density force `X\log p` and the complete bounded mark, with
transported-row derivatives and a bounded remainder.

If cyclic translation supplies

\[
 I_X+H_X\le C\beta^{-3/50}
\]

and `V_m=O(1)` at fixed terminal resolution, (9) gives

\[
 A_X=O(\beta^{-3/100}).                                      \tag{11}
\]

This square-root loss is retained when (4)--(5) transfer the bound to the
strength Fisher term, including discarded means.  A persistent noncontact
force or mark-Hessian input at fixed relative strength still needs at least
`\beta^{3/50}` cyclic growth to defeat the assumed input gain; this is
not the output exponent in (11).  The extensive clipped-pressure error does
not bound `I_X` or `H_X`.

Thermal resonance can enlarge both differential suppliers.  An accidental
terminal kernel is regularized by `v+u(1-v)\ge u` and does not itself
create the weak boundary problem.  Condition (10) concerns remaining common
body/top-density zeros, simultaneous degeneracies, or loss of the required
weak regularity.  Charged-sector saturation and all image multiplicities
remain inside `p`, `m`, `I_X`, and `H_X`.  Nothing here is a
restricted-sector or finite-volume replacement for the interacting limit.

## 6. Reproduction

Run

```sh
python3 n1/research/overlap_adjoint_20261205/check_overlap_strength_mark_dirichlet_dec17.py
```

The checker verifies (2), both integration-by-parts forms (6)--(7), the
quadratic estimate (8)--(9), and total variance with a nonzero
discarded-mean contribution on finite smooth positive densities.

## 7. Independent review

- Technical review: `/root/origin_fisher_technical`, PASS after checking
  the strength conversion, discarded means, integration-by-parts signs,
  centered weak boundary conditions, quadratic constants, beta exponent,
  and checker output.
- Scope review: `/root/origin_fisher_scope`, SCOPE PASS after checking the
  complete physical law, zero-set limitation, kernel distinction,
  charged/image sectors, cyclic statement, and no-gate/no-score conclusion.
