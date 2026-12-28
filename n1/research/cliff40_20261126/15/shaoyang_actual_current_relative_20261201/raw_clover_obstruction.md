# A pointwise source-coefficient comparison fails on original compact links

Human operator: Guo Shaoyang. Author: ChatGPT, GPT-6 Astra Pro,
`/root/second_route`. Internal AI research, not external or formal verification.
Task `cliff40-15`, Issue #149, bounded Wilson–Majorana B08 contribution.
Input PR #239: `890995fbbfb84c8b839ad648dcfa45799e28498f`.

## Exact result and scope

There is an explicit original periodic SU(2) gauge configuration for every
`12 | N`, `N >= 36`, at which the complete raw local coefficient matrices
`C_chi` and `C_B` obey

\[
\operatorname{rank} C_\chi=2,\qquad\operatorname{rank} C_B=4,
\qquad \ker C_\chi\not\subset\ker C_B.
\]

Consequently no finite constant `K`, even one depending on this background,
satisfies the pointwise coefficient order
`C_B^* C_B <= K C_chi^* C_chi`. All four spinor outputs and all twelve
spin-color input columns remain in these matrices. Both mixed terms are
computed, and are precisely what creates the null direction.

This rules out a particular positive-comparison route: first dominate the
magnetic source by the whole current pointwise in its raw coefficients,
then try to carry that domination through positive operations. It is **not**
a counterexample to the original thermally propagated inequality `B/G < 1`.
The actual electric transfer mark includes both ordered differential terms
and density/contact contributions. No gauge integral, spectral projection,
thermal derivative, CAR density comparison, or physical mass sign is
computed here. The original Majorana field and its antiperiodic temporal
boundary condition are not changed.

## Original conventions and complete periodic field

Use the source definitions in `original_condition.md`, equations (1)–(2),
and `current_and_ward.md`, equations (4)–(5):

\[
\chi^E=\sum_{i,a}\gamma_0\gamma_iF_{0i}^a\lambda^a,
\quad\chi^B=\sum_{i<j,a}\gamma_i\gamma_jF_{ij}^a\lambda^a,
\quad T_a=-i\sigma_a/2.
\]

For `N` divisible by twelve set, on the entire original torus,

\[
U_0(x)=U_2(x)=I_2,\quad
U_1(x)=\operatorname{diag}(i^{x_0},i^{-x_0}),\quad
U_3(x)=\operatorname{diag}(i^{x_2},i^{-x_2}).
\tag{1}
\]

All links are unitary with determinant one. Since `4 | N`, (1) is periodic
including the wrap from `N-1` to zero. Every ordered plaquette in the
`01` and `23` planes has value `diag(i,-i)`; all other planes have identity
plaquettes. The four clover leaves have their original order:
`(+mu,+nu,-mu,-nu)`, `(+nu,-mu,-nu,+mu)`,
`(-mu,-nu,+mu,+nu)`, `(-nu,+mu,+nu,-mu)`.
Because all links commute, transporting these leaves back to their common
base introduces no conjugation change. Thus exactly

\[
F_{01}=F_{23}=i\sigma_3=-2T_3,\qquad F_{02}=F_{03}=F_{12}=F_{13}=0.
\tag{2}
\]

No clover leaf is dropped. This is an allowed point of the ordinary compact
Wilson integration domain, not a replacement law or an assumption about its
probability. This subfamily suffices to disprove a uniform fieldwise order
on the full original domain. The same algebra works with any nonzero common
Abelian clover value; no limit statement about the physical measure follows.

## Full coefficient matrices and the two mixed orders

Write `f=-2` and define the Clifford product
`Gamma_*=gamma_0 gamma_1 gamma_2 gamma_3` explicitly, avoiding any ambiguity
in another convention for the name `gamma_5`. Euclidean Clifford relations
give `Gamma_*^*=Gamma_*`, `Gamma_*^2=I_4`, and two rank-two projectors
`P_+=(I_4+Gamma_*)/2`, `P_-=(I_4-Gamma_*)/2`.

The active color-three four-spinor blocks are

\[
E=f\gamma_0\gamma_1,\qquad D=f\gamma_2\gamma_3.
\]

The complete coefficient matrices are the corresponding `4 x 12` matrices
with all three original color columns present. Colors one and two have zero
coefficient because of the actual configuration (2), not because the fields
or their integration were removed. Direct multiplication gives

\[
\begin{aligned}
E^*E=D^*D&=f^2I_4,\\
E^*D&=-f^2\Gamma_*,\qquad D^*E=-f^2\Gamma_*,\\
(E+D)^*(E+D)&=2f^2(I_4-\Gamma_*)=4f^2P_-.
\end{aligned}
\tag{3}
\]

For any nonzero vector `v` in `P_+`, the full source coefficient annihilates
`v` while `||Dv||^2=f^2||v||^2>0`. A full-space inequality must hold on this
test vector, so (3) proves its failure for every finite `K`. This is a test
of a matrix inequality; it is not a restriction of physical spinor sums.
Dropping either mixed order would incorrectly replace the last zero
quadratic value on `v` by the positive number `f^2||v||^2`.

The exact additive remainder on this background is

\[
D^*D=\tfrac14(E+D)^*(E+D)+f^2P_+.
\tag{4}
\]

The coefficient of the residual projector cannot be lowered. Changing the
sign of `F23` flips `P_+` and `P_-`; the obstruction persists. More generally,
for real two-plane coefficients `a,b`,

\[
(a\gamma_0\gamma_1+b\gamma_2\gamma_3)^*
(a\gamma_0\gamma_1+b\gamma_2\gamma_3)
=(a-b)^2P_+ +(a+b)^2P_-.
\tag{5}
\]

When `b != 0` and `a != +/-b`, the smallest coefficient comparison constant
is exactly `b^2/min{(a-b)^2,(a+b)^2}`. It diverges as either cancelling
coefficient is approached. Formula (5) is a coefficient calculation; an
arbitrary pair `a,b` is not asserted to be a separately constructed Wilson
background. The exact field (1) already realizes `a=b=f`.

## Reproducible finite evidence and the remaining estimate

The gamma matrices used in the verifier are exactly those in PR #239's
`verify_complete_ward_clover_cancellation.py`:
`gamma0=diag(1,1,-1,-1)` and
`gamma_i=[[0,i sigma_i],[-i sigma_i,0]]`.
The program checks `N=36`, 100 residue/seam representatives and all 2,400
ordered clover leaves on them. Period four in `x0,x2`, independence of
`x1,x3`, and `4 | N` prove these representatives cover the complete torus.
It retains all 4-by-12 source coefficients, both nonzero mixed orders, the
opposite-duality control, and the exact constants 4,16,64 at coefficient
perturbations `a/b=3/2,5/4,9/8`.

Actual command:

```sh
/tmp/shaoyang-susy-03-venv/bin/python -I -B /tmp/p01-second-route/verify_raw_clover_comparison.py --source-repo /tmp/shaoyang-susy-pro-20261201-p01
```

Result: PASS, SymPy 1.14.0, exact Gaussian-integer/rational arithmetic;
current rank 2, magnetic rank 4; witness values `||C_B v||^2=2` and
`v^*(K C_chi^* C_chi-C_B^*C_B)v=-2` for symbolic real `K`.
The all-`12 | N` extension is the periodic-link argument above, not an
extrapolation from the finite check.

To obtain the requested interacting result, a comparison must control the
complete propagated magnetic source in the actual derivative-current form,
including the channels that have no raw-current coefficient lower bound.
The raw projector in (4) cannot simply be dropped or identified with a
small thermal remainder. That integrated source-weighted estimate remains
to be supplied; this note does not close B08 or change a score.

## Immutable input blobs

All at input `890995fbbfb84c8b839ad648dcfa45799e28498f`:

- `n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/signed/inputs/original_condition.md`: `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba`.
- `n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/signed/inputs/current_and_ward.md`: `05529a8a27a14f7d99d927dc5f1daac5a51e85f5`.
- `n1/research/cliff40_20261126/15/b08_bv_physical_margin_20261201/signed/verify_complete_ward_clover_cancellation.py`: `9adb6b1ef07cc5ded967fbaad422eb82919d5941`.


## Relation to inherited obstructions

The PR #239 sources already explain that strict integrated E/B Gram
positivity does not sign the mixed row, that a magnetic source frame has
no scalar lower bound where all clovers vanish, and that small plaquette
deficits alone do not make a spatial Wilson-current insertion relatively
small. Those facts are inherited, not claimed as new here. This note adds
the explicit two-plane periodic field with nonzero magnetic source and a
zero full-current *coefficient* channel, the two separate mixed orders,
and the sharp projector remainder (4). A search of the bounded `cliff40/15`
input for self-dual/chiral-kernel comparison arguments did not locate this
same raw source statement; that search is not a claim about all literature.

Read-only prior scope sources at the same #239 input:

- `b08_local_current_control_20261128/physical_current/conditioning_attempt.md`, blob `9d676b3f6e9ced5fc88dce128b0e6fb7755a3842`.
- `b08_ordered_current_20261129/review_source_frame.md`, blob `45179300097191a2e9c5da439db77a7fb2785876`.
- `b08_complete_current_energy_20261128/current/curvature_only_wilson_independent_review.md`, blob `398981581ddc29c0386e0a3575b0aa6d6e551d91`.

Each abbreviated path above is under `n1/research/cliff40_20261126/15/`.
