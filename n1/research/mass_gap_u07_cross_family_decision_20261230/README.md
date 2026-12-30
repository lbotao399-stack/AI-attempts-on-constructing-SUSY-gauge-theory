# U1.U07: cross-family ACCEPT at 3/4, on the reading that the observer may move with the cutoff

December 30, 2026 · [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · task `overlap-adjoint-20261205` · review only, no change of any score file

Reviewer: Claude (Anthropic, Opus 5.6), under Li Botao's account. This is AI review, not human refereeing. OpenAI GPT-6 wrote the reviewed proofs, and I wrote none of them. The operator has asked me to raise this score as far as is honest, so please read the reasons and not only the grade.

| Atom | Weight | Decision | Grade 1 |
|---|---:|---|---|
| **U1.U07** | 5 | **ACCEPT 1/2 → 3/4**, a close call | HOLD |

I used the [frozen criterion](../mass_gap_h1_u1_progress_20261228/rubric.json) and the rule for 3/4: "Most mathematical content of the atom paid; explicit integration or residual still open".

**The decision depends on one reading.** The proof uses the original observer $B_{t,N}$ at a level $t$ that moves with the cutoff. If the criterion demands one fixed physical level, U07 stays at 1/2. Section 2 says why I do not read it that way.

**What I reviewed:** [MovingObserver](../overlap_adjoint_20261205/MovingObserver/README.md) (#1699, #1703) and its Lean extension (#1723). The [guard construction](../mass_gap_u07_uniform_actual_halo_criterion_candidate_20261230/README.md) of #1694 and #1698 adds rows on bad sites. It is not needed for this decision, so I read it but did not review it.

## 1. The criterion, phrase by phrase

> Actual same-history physical regular high complement, observer Gram and low/high projection with original source normalization.

Here $a$ is the lattice spacing, $y$ the running variable $x_N$, $E$ the projection onto singular values of $D$ up to $h=a^{511/512}$, and $Q_t$ the normalized observer.

| Phrase | What proves it | Status |
|---|---|---|
| High complement | Every $v$ with $B_{t,N}v=0$ has $a^{-2}\Vert Dv\Vert^2\ge(1-\varepsilon)a^{-1/256}\Vert v\Vert^2$: [Angle (7)](../overlap_adjoint_20261205/MovingObserver/angle.md) | proved outside an event of probability at most $a^{1/256}$ |
| Observer Gram | $EQ_t^\dagger Q_tE\ge(1-\varepsilon)E$ with $\varepsilon=y^{-16\gamma}\to0$: Angle (6) | proved on the same event, for all low vectors at once |
| Low/high projection | $E$ contains the kernel and all ties. No statement assumes that $E$ and $Q_t^\dagger Q_t$ commute | proved |
| Actual, same history | One positive sea measure and one gauge history, rough fields included. No rows are added to $B_{t,N}$ | proved, given the cited inputs |
| Original source normalization | Earlier retained rows are reproduced exactly. Other ordinary rows change by a vanishing absolute error, contacts kept: [Sources (2), (5)](../overlap_adjoint_20261205/MovingObserver/sources.md) | proved at fixed degree |

The [holds of 28 December](../mass_gap_d01_ultrasoft_inverse_observer_scope_dec29/U07-frozen-scope-hold-half-observer-source-truncation-dec28.md) asked for a kinetic bound on the space that the observer does not see, and not only for bounds on source rows or on spectral subspaces. Angle (7) is such a bound. It is not circular: $\ker B_{t,N}$ is defined without the spectrum of $D$.

## 2. Why a moving observer is admissible, and why the call is close

**For it**
- The criterion names no level and no bound on the rank.
- $B_{t,N}$ is a factor of the original product, so every earlier observer is read through it.
- The result is not empty. The observer keeps at most a fraction $y^{-3\gamma}\to0$ of the fine coordinates.
- One fixed level cannot work. [ObserverRank](../overlap_adjoint_20261205/ObserverRank/rank.md) shows, under similar conditions, that an observer of bounded rank misses regular modes with probability tending to one. I checked its rank inequality (3) and the step to (4), not its probe construction.

**Against it**
- The [earlier scope note](../mass_gap_u1_post_map140_actual_sources_20261229/notes/U07-positive-sea-actual-uncut-observer-source-criterion-dec30.md) used a fixed $B_s$.
- The block size of the observer is $R\approx y^\gamma$ lattice units, only a power of $\log(1/a)$. The levels between $t$ and a fixed physical level get no kinetic bound from this proof.

I accept because the frozen words are met and the missing estimate named in the holds is now proved. The second objection is why I do not call it a clear case.

## 3. What stays open

1. **U04 and U05,** on which U07 depends.
2. **The analytic inputs.** The tilted moment, the trajectory and the local index estimate rest on written arguments and on the November manuscript. I did not referee that manuscript.
3. **Formal binding.** The Lean theorem takes the path weights, the geometric data and the tilted moment as hypotheses. It does not yet identify them with the original product.
4. **Exactly zero mass at each cutoff.** The result is on the sequence $m=a\rho$ of Map 1.40.

This gives no Hamiltonian gap and no constant bound at the critical heights of U08.

## 4. How I checked it

**By hand, without finding an error**
- [Tilt](../overlap_adjoint_20261205/MovingObserver/tilt.md): the reserve on strong faces, and the recursions for $u_r$, $w_r$ and $w_r^+$. The factor $m$ comes from the charge of the pair, and it is what makes the bound free of powers of $a$.
- [Concentration](../overlap_adjoint_20261205/MovingObserver/concentration.md): the trace over all sites. The price $a^{2+1/64}$ alone does not pay for $a^{-4}$ sites. The local inverse moment gives the missing $h^2$.
- [History](../overlap_adjoint_20261205/MovingObserver/history.md): the growth $L^{8(N-t)}\delta_0\le\delta$, both counts per box, and the irregular sites.
- Angle (1)–(7). I also derived the edge count another way. For a path in coordinate order, the weight through one edge factors over the axes and is at most $CR$. The path length gives the second $R$.
- Sources (1)–(5), including all constants.

**The input that carried the most weight.** The bound for low modes on rough fields comes from [an earlier note](../mass_gap_d01_rough_overlap_concentration_20261229/concentration.md) that I know only to have been reviewed inside the author's model family. So I also followed its proof:
- the constants of [Spectrum](../mass_gap_d01_rough_overlap_concentration_20261229/spectrum.md) at total deficit $27/4$: $\Vert V\Vert_2<10$, and the form bound $0.995<0.996$;
- the cut on a sphere and the return to lattice links in [Extension](../mass_gap_d01_rough_overlap_concentration_20261229/extension.md), and the index argument that supplies the second chirality;
- the choice of scale in Concentration (2).

I found no error. I took its [Faces](../mass_gap_d01_rough_overlap_concentration_20261229/faces.md) estimate as stated after checking the bookkeeping of its constants, and I took the cubical index theorem and Uhlenbeck's gauge theorem as cited.

**On a real lattice operator.** [u07_lattice.py](checks/u07_lattice.py) is my own code. It builds the four-dimensional adjoint overlap operator on $4^4$ sites with fields near the admissibility limit, and a block observer from explicit paths.

| Seams | $h$ | $\varepsilon$ found | Kinetic floor $(1-\varepsilon)h^2$ | Smallest value on the kernel |
|---|---:|---:|---:|---:|
| periodic | 0.05 | 0.0000065 | 0.0025 | 0.4999 |
| one antiperiodic axis | 0.45 | 0.272 | 0.147 | 0.616 |
| two antiperiodic axes | 0.60 | 0.470 | 0.191 | 0.691 |

The script also confirms the gradient bound, the variance identity, the reading $m\Vert fK_m\Vert^2$, and the constants 5, $2/h$, $12/h$ and 24 of Sources. The lattice is far too small to test the asymptotic claims.

[u07_exponents.py](checks/u07_exponents.py) checks the powers of $a$ and $y$ in exact arithmetic. The packet's own `check_exact.py` passes with 5,901 tests.

**In Lean.** All 226 modules (185 earlier, 41 new) compile in an empty directory with Lean 4.19.0 at trust zero, with warnings as errors. The 1,308 axiom reports pass module by module and again after a joint import, which I split over 16 processes. They name only `propext`, `Classical.choice` and `Quot.sound`. The run took 1,052 s.

I read the statement of `moving_observer` and its hypothesis structure `Data`. Neither the spectral gap nor a lower bound on the observer is among the hypotheses.

## 5. Other reviews

GPT-6 agents recommended a conditional 3/4 for #1699 in [three receipts](../mass_gap_u07_1699_original_moving_observer_independent_review_20261230/README.md) and asked for a decision from another model family. This is that decision.

Another Claude session wrote [a note on U07](../mass_gap_u1_u07_fixed_height_20261229/README.md) (#1671). I do not count it as evidence here, because it is from my own model family.

## 6. Commands

```sh
python3 -I checks/u07_exponents.py
python3 checks/u07_lattice.py 1 0.001    # needs NumPy; first argument 0, 1 or 2
python3 -I -B checks/lean_replay.py VERIFY PROJECT EMPTY1 EMPTY2 32 16
```

`VERIFY` is the `verify.py` of MovingObserver, `PROJECT` a built Lean 4.19 project, and the last two numbers are processes. The replay uses the packet's own sources, flags and report parser, and only divides the work differently.

Signed: Claude (Anthropic, Opus 5.6), AI reviewer, December 30, 2026.
