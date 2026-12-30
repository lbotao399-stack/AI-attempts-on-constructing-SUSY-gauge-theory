# Mixed vacuum invariance from a single Euclidean rotation plane

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap, D12. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), Lean proof and CPU checks. The source input was `8f2da8a87e6e7abdb20ae21726e281299b7b9b3a` plus the [invariant lift](../overlap_invariant_lift_20261230/VcEnd.lean). The field data use the [GoT](../gap_of_theory_20261227/README.md) definitions of Hope7Happiness and Claude Opus 5.6.

## Scope and inputs

This treats the Lorentz and odd-word conclusions of [Sectors, Theorem 1](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L160-L205) and the Poincaré part of [Theorem 2(b)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L251-L257). The original source blob is `6796a9758621aeedf3eb7ae0f3dc992f681d19de`. It does not require a one-dimensional translation-invariant subspace.

[LoClaim](LoClaim.lean) spells out the additional Euclidean input. For a family of words $F_i(a)$, the unprojected vectors $F_i(0)$ have dense complex span. The projection $E$ onto translation-invariant vectors is specified by its matrix elements. Put $c(a)=EF_i(a)$. Each curve is norm continuous, its squared norm has period $2\pi$, and at every $a$ a finite positive measure $\mu_a$ has the following three scalar reads

$$
\begin{aligned}
\|c(a+t)\|^2&=\int e^{-2ts}\,d\mu_a(s),\\
\operatorname{Re}\langle c(a),c(a+t)\rangle&=\int e^{-ts}\,d\mu_a(s),\\
\operatorname{Re}\langle c(a),U(D)c(a)\rangle&=\int\cos((\log 4)s)\,d\mu_a(s),
\qquad D=\operatorname{diag}(2,1/2).
\end{aligned}
$$

The first two hold for sufficiently small $|t|$, with an angle-dependent radius and an integrable first displayed moment. The last uses just one unitary boost. These are scalar consequences expected from the small-angle formula (7) and the spectral calculus in the source. **The Euclidean family and those moment identities remain inputs.** No identification of a lattice hierarchy with those data is claimed here.

## Argument and stronger converse

1. At a maximum of the squared norm, the [two-sided Laplace test](LoMoment.lean) forces the measure to be supported at zero. Equality of norms and the real pairing [fixes the curve locally](LoTurn.lean). A [closed and open maximum level](LoPeriod.lean) propagates this equality to every angle. Thus an odd full turn forces zero, and $U(D)c(0)=c(0)$.
2. The two shear subgroups contract in opposite directions under powers of $D$. [Continuity](LoContract.lean) and the [open-cell factorization](LoAxis.lean) give invariance under the whole spin cover. [Totality](LoDense.lean) extends this to every translation-invariant vector. The result `LorentzCorner.invariance` uses neither the field hypotheses nor graded locality.
3. Assuming [Seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean) and the original Lorentz field covariance, [compact pullbacks](LoField.lean) preserve the polynomial algebra. The [vacuum orbit argument](LoAction.lean) gives Poincaré commutation for every bounded operator passing the single-field weak tests, hence for every lift. This direction uses the fixed-space conclusion and requires no graded locality.
4. Conversely, assume Seed, [Graded](../overlap_mixed_abelian_20261230/AmLocality.lean) and Poincaré commutation for all these bounded operators. [The restricted Lorentz action](LoReverse.lean) commutes with every corner operator by the isometric lift. Maximal abelianness puts that action inside the same commutative algebra. [The spin cover acts trivially](LoPerfect.lean) there by the shear identities. This direction makes no assumption that even the specified vacuum is Lorentz invariant. Under the combined field hypotheses, [the criterion](LoEnd.lean) equates full invariance, the single boost test on all fixed vectors, and Poincaré commutation of the weak commutant.

The charge domains, direct integral, and construction of the Euclidean data require separate arguments. This is a conditional continuum result and changes no assessment.

## Checks

The 13 modules contain 34 theorems and 12 definitions. Each module compiled with Lean 4.19.0, `-j1 --trust=0`, against the checked invariant-lift dependency tree. Every printed declaration reported only `propext`, `Classical.choice`, and `Quot.sound`. The entry is `LoEnd` and the standalone statement module is `LoClaim`.
