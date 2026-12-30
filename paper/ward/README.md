# A checkable reduction between Steps 24 and 25

**Scope.** Finite, massless adjoint overlap fermions for SU(2), on the
torus and with the fermion cut, Wilson weight, smooth cutoff and order of
Grassmann products of [the target](../../formal/overlay/Paper/Target.lean).
The limiting statements below are equivalences. The analytic estimates
needed for Step 25 remain open. This supplement earns no extra step or
end-to-end verification credit.

## What to check first

1. [SmearedWard.lean](SmearedWard.lean) proves an identity for the actual
   normalized expectation. `denominator` uses Step 03, including the
   possibility of individual gauge configurations with zero modes.
   `correlation` checks the ordered words against `latticeCorrelation`,
   including its matrix $Z$, test function and quadrature.
2. [LatticeTest.lean](LatticeTest.lean) reduces a common mixing problem
   to tests on two measured columns. Inspect `residual_eq` and the order
   of the quantifiers in `common_mixing` and `fixed_profiles`.
3. [Mixing.lean](Mixing.lean) contains the numerical inequalities over
   $\mathbb C$ and a counterexample to choosing the coefficient separately
   for each test. It can also be compiled in isolation using only Mathlib.
4. [WickBridge.lean](WickBridge.lean) compares both current tensors with
   `QuantumTheory.supercurrent` on its common domain. [SPINORS.md](SPINORS.md)
   gives an independent Gaussian integer calculation of the signs and
   additional infinitesimal covariance tests.

## The finite identity

Let $O$ be the external product, $f$ the scalar test at the current site,
and $J$ the sum of the two structures with coefficients $z,y$ in target
order. With the **same** Wilson weight throughout, the variation is
$(a-b)\delta_0+b\delta_\beta$. Setting the shift parameter to zero
leaves the link variation intact. Let $X$ denote the corresponding
response minus the backward divergence of $J$. At
$(a,b,z,y)=(1,1,\beta/4,0)$ this recovers the bare expression
by linearity, as proved by `bare`. For each spin component, `tested` gives

$$
\sum_x f(x)\langle O X(x)\rangle =
\sum_x f(x)\langle ((a-b)\delta_{0,x}+b\delta_{\beta,x})O\rangle
+\sum_{\mu,x} [f(x+\hat\mu)-f(x)]\langle O J^\mu(x)\rangle .
$$

The positive forward difference comes from a bijection of the torus.
No odd factor is moved through another. The first sum on the right
vanishes whenever $f$ is zero at every insertion site. Thus changing
either variation coefficient cannot repair any separated residual.
This support condition allows arbitrarily close distinct sites. A fixed
positive separation in physical units requires choosing the probes accordingly.

## One mixing coefficient for every test

For a probe $p$, write $A_p,B_p$ for `reading` with coefficients $(1,0)$
and $(0,1)$. The probe may sum many words, with a different spin component
and a different test for each word. Prescribe the first coefficient $z$
before fitting. If a **single** $y$ gives $|z A_p+yB_p|\leq\varepsilon$
for all probes, then

$$
B_p=0\implies |z A_p|\leq\varepsilon,\qquad
|z(A_p B_q-A_q B_p)|\leq\varepsilon (|B_p|+|B_q|).
$$

Conversely, on a nonempty finite family pick $q$ maximizing $|B_q|$.
If $B_q\ne0$, take $y=-z A_q/B_q$. Directly,

$$
|zA_p+yB_p|=\frac{|z(A_p B_q-A_q B_p)|}{|B_q|}
\leq\varepsilon\left(1+\frac{|B_p|}{|B_q|}\right)\leq 2\varepsilon .
$$

The first test handles a zero second column. The proof also covers an empty
family. This gives an equivalence for uniform vanishing on prescribed finite
families that may grow with the cutoff. The factor two matters at fixed
accuracy. For $A=(1,-1)$ and $B=(1,1)$, $z=1$, both individual fits can be
exact while every common fit has maximum error at least one.

For arbitrary fixed profiles, assume one response $B_q$ is eventually
nonzero, its inverse is eventually bounded, and each $B_p/B_q$ is eventually
bounded, with bounds allowed to depend on $p$. Then a common sequence
converging to a prescribed $Y$ exists with pointwise vanishing residuals
iff $-zA_q/B_q$ tends to $Y$ and every $z(A_p B_q-A_q B_p)/B_q$ tends to zero.

**Remaining physics.** One must specify physically normalized probes and
calibrate $z$ independently. Nonzero coefficients alone can still shrink
to zero. There is no proof here of nondegeneracy of a reference response,
the smallness estimates, convergence of the renormalized fields, analytic
continuation of correlators, or the contact algebra. In particular, passing
any finite collection of tests cannot establish Step 25 for every profile.

## Reproduce

From this revision of the repository, first run the fast checks with Python 3.

```sh
python3 -I -B paper/ward/check_spinors.py
python3 -I -B paper/ward/test_audit.py
```

For the complete check use a fresh working directory outside the checkout.
The parent setup fetches the pinned upstream sources, toolchain and Mathlib
cache. Reserve space for the parent project plus a separate checker build.

```sh
set -eu
W=$(mktemp -d)
export LEAN_NUM_THREADS=2
sh formal/setup.sh "$W"
export ELAN_HOME="$W/elan" PATH="$W/elan/bin:$PATH"
bash paper/ward/build_checker.sh "$W/verifier" "$W/project/.lake/packages/batteries"
python3 -I -B paper/ward/replay.py "$W" --all-steps \
  --closure "$W/verifier/build/.lake/build/bin/wardReplay" --report "$W/result.json"
```

Without `--closure` the script runs Lean and the axiom audit only. With
`--checker "$W/verifier/build/.lake/build/bin/lean4lean"` instead, the stock
checker replays each root separately, trusting its imports. All options
compile the four proof modules into a new temporary directory with
`--trust=0 -DautoImplicit=false`. The default parent build uses Lake.
The developer option `--objects` points to previously compiled parent modules
and is recorded as `prebuilt` in the report. Use a fresh setup to check the
correspondence between sources and parent object files independently.

### Trust boundary

- [replay.py](replay.py) compares the assembled source tree against the
  repository overlay and verifies the Lean version and package revisions.
  It requires a named axiom report for every listed theorem. The only allowed
  axioms are `propext`, `Classical.choice` and `Quot.sound`.
- [build_checker.sh](build_checker.sh) uses the original Lean sources from
  [Lean4Lean at 779c51f](https://github.com/digama0/lean4lean/tree/779c51fdea49c57c60f8039703605faae126b17f).
  The upstream toolchain is 4.32.2. This compatibility build uses 4.32.0
  and the project's Batteries checkout. It replaces the Lake configuration
  and adds [a driver](ReplayClosure.lean) outside the proof environment.
- The driver imports Mathlib as its trusted base. It reads the requested
  modules and their transitive project imports as data, in dependency order,
  and passes the declarations to Lean4Lean. It rejects project axioms and unsafe
  declarations. Partial definitions are rejected except for the compiler's
  `_unsafe_rec` helpers with a total companion in the same module. These
  helpers are listed and excluded from the checking environment. A repeated
  theorem counts once, provided its universe parameters, theorem group,
  type and proof term agree with a theorem already checked in the project.
  Two generated lemmas also occur in the full Mathlib environment,
  `ZMod.castHom.congr_simp` and `finProdFinEquiv.eq_1`. For these two the
  driver requires the same equality checks against Mathlib and submits
  the project proof under a fresh name. No public theorem can be satisfied
  by a base declaration. Any other collision fails.
  Each reported count measures declaration
  additions, with inductives grouped by the checker.
  The driver also checks coverage by theorem name and originating module.
- This still trusts Lean's module reader, the imported Mathlib environment,
  the tools and their build, and the interpretation of the formal statement.
  It does not amount to a from-scratch recheck of Mathlib or a human review.

### Negative control for the checker

This optional test creates a throwaway module outside the project. Run in
the same shell after the steps above. Lean can elaborate a theorem under an
extra axiom. The replay driver must refuse that module for exactly that reason.

```sh
D=$(mktemp -d)
cat > "$D/WardControl.lean" <<'LEAN'
axiom WardControl.injected : False
theorem WardControl.bad : False := WardControl.injected
#print axioms WardControl.bad
LEAN
(cd "$D" && lean --trust=0 -o WardControl.olean WardControl.lean)
(
  cd "$W/project"
  export LEAN_PATH="$D:$(lake env printenv LEAN_PATH)"
  if "$W/verifier/build/.lake/build/bin/wardReplay" WardControl >"$D/output" 2>&1
  then
    echo 'Unexpectedly accepted the project axiom'
    exit 1
  fi
  grep -F 'project axiom: WardControl WardControl.injected' "$D/output"
)
```

## Reading the evidence

The fixed input is [f47e06d](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f47e06da7d664de3d56de25e3818814b3c7faccb)
on the article branch of [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).
The formal tree and scoring script are unchanged from the original
spinor audit at `7e958aa`. The adjoint overlap context is tracked in
[#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
The research operator is Li Botao. OpenAI Codex (GPT-6) wrote the supplement and
ran the checks. A separate same-model review of the driver led to explicit
theorem coverage checks. No human sign-off is claimed.

The recorded run used Lean 4.32.0 on Linux, the Mathlib binary cache, and
the pinned overlay. The parent objects were compiled locally with Lake and
direct Lean invocations in dependency order to limit memory use. The run
used `--objects` for those parent modules. The four supplement modules were
rebuilt in a fresh directory. The report is separate from the parent receipt.
The ordinary Lean check and the second checker cover these roots.

| Group | Number | Scope |
|---|---:|---|
| Parent steps | 8 | 01, 02, 03, 04, 06, 07, 11, 24 |
| Target tests | 15 | Named theorems in `Paper.TargetTests` |
| Supplement | 24 | 6 mixing, 11 finite Ward, 4 Wick, 3 lattice tests |

All 47 named results use only the three standard axioms and were found
in the second replay. Lean4Lean checked 3,795 declaration additions over
120 project modules above Mathlib. The report lists 20 excluded recursion
helpers, five identical repetitions and two fresh proof copies. The totals
include generated declarations and supporting definitions. They do not
measure progress toward a proof of the limiting theorem.

Compare [report.json](report.json) to a fresh run using the same sources.
The build mode and platform may differ. Check the common fields with

```sh
python3 -I - "$W/result.json" <<'PY'
import json, sys
from pathlib import Path
old = json.loads(Path('paper/ward/report.json').read_text())
new = json.loads(Path(sys.argv[1]).read_text())
for key in ['upstream', 'formal_digest', 'dependencies', 'supplement', 'axioms']:
    if old[key] != new[key]:
        raise SystemExit('Mismatch in ' + key)
for key in ['base', 'replayed', 'excluded', 'repeated', 'checked_copies']:
    if old['second_check'][key] != new['second_check'][key]:
        raise SystemExit('Inspect second-checker difference in ' + key)
print('Checks agree')
PY
```
