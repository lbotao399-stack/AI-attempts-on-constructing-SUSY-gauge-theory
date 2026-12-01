# Distinct review of normalization through the negative transfer boundary

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_new`.
Scientific author: ChatGPT, GPT-6 Astra Pro, `/root/endpoint_structure`.
Issue149, task `cliff40-15`, original Wilson–Majorana route.
Research input: `921a1441fc3c99e454e96e083ce8881ceb7313ac`.
Canonical scoring input: `62730ff0206b84aa915a358827b7b88c0dc86755`,
ledger blob `054ebaff99a26dfeb422657887209afeaa043915`, map `1.5.0`.
This is distinct internal AI mathematical review, not external human
refereeing or proof-assistant verification.

**Accepted at the stated bounded scope.** The complete original
partition obeys `Z_m>=Z_gauge` for `m>=-1`. The explicit connected
continuation below minus one is proved at every required cutoff.
For even temporal periods the comparison holds at every real mass.
The negative heavy tail has a positive original numerator and thus
does not supply B08.3.3. No actual critical or controlled-residual
sequence is established.

\[
\text{reviewed score}+\text{new credit}
=\frac{1012}{25}+0=\frac{1012}{25}=40.48.
\]

## 1. Full occupied-state identity and the physical trace

Reviewed the [complete proof](../negative/complete_mass_boundary_normalization_and_tail_sign.md)
and its six immutable source inputs. The original canonical density
has annihilation pairs on the left and their creation adjoint on
the right. Every creation operator kills the normalized fully
occupied vector. Its complete middle factor acts on the top
exterior degree as

\[
\det(B_m)\det(B_m^{-1})=1.
\]

Thus the full inner product of the complete density on that vector
is exactly one. This is not a claim that the left pairing exponential
fixes the ket; the right exponential fixes the ket and the left
fixes its bra. Both exponentials and every other Fock state remain
in the original operator.

The filled vector is gauge invariant. The one-particle local gauge
action has determinant `det(Ad g)^2=1`, so its top exterior degree
has no residual gauge character. Tensoring any finite orthonormal
family of invariant gauge wavefunctions with this vector gives
orthonormal trial vectors in the full original physical space.

Because the gauge convolution acts trivially on the Fock factor,
the entire quadratic-form matrix of

\[
K^{1/2}vF_m^{\rm can}K^{1/2}
\]

on that family equals the corresponding pure-gauge matrix of
`K^(1/2)*v*K^(1/2)`. For `m>-1`, compact positive min–max compares
each ordered eigenvalue, and summing their nonnegative integer powers
compares the complete thermal traces. This proves `Z_m>=Z_gauge`.
No pointwise sign of a many-time Pfaffian is assumed, and no false
operator monotonicity of positive powers is used.

The normalization check is essential and passes:

\[
F_\kappa=(2\kappa)^{6V_s}F_m^{\rm can},\qquad
Z_m=(2\kappa)^{-6V_sN_t}Z_\kappa.
\]

These factors cancel exactly in the canonical transfer trace. The
ordinary antiperiodic trace and integrated temporal holonomy are
the original ones. The comparison does not mix a full-Hilbert-space
partition with a gauge-invariant partition.

At fixed finite lattice the partition is a mass polynomial, so
continuity extends the comparison to `m=-1`. Combining it with the
already proved mass comparison gives

\[
Z_m\ge\max\{1,(1+m)^{6V}\}\,Z_{\rm gauge},
\qquad m\ge-1.
\]

The old all-slab theorem already proves endpoint strictness. The
whole pure-gauge comparison is the additional result, and the proof
attributes both the old endpoint theorem and old mass comparison.

## 2. Polynomial continuation and even temporal periods

The matrix entries of `det(B_m)*Gamma(B_m^(-1))` are complementary
exterior minors. This is a finite polynomial identity for the whole
Fock matrix, including singular `B_m`; none of its inverse factors
is separately continued. The pairing matrices are mass independent.
Consequently the full local density has bounded polynomial
coefficients on the compact gauge space and is Hermitian at every
real mass.

The positive gauge convolution has Hilbert–Schmidt square root.
Each coefficient of the full kinetic-frame transfer is therefore
trace class. Its fixed integer temporal trace power is a finite
mass polynomial. Equality with the original oriented Pfaffian
integral on `m>-1` extends that equality to every real mass, with
the same source-free normalization and temporal convention.

The occupied-state trial matrices still equal the pure-gauge ones.
For the now possibly indefinite selfadjoint compact transfer, min–max
therefore supplies positive eigenvalues at least as large as every
pure-gauge eigenvalue. When the temporal period is even, the powers
of negative eigenvalues are also nonnegative. Hence

\[
Z_m\ge Z_{\rm gauge}>0,
\qquad m\in\mathbb R,\quad N_t\text{ even}.
\]

For odd periods the negative eigenvalues can contribute with the
opposite sign. The proof does not extend this conclusion to odd
periods, claim a positive transfer at every mass, or remove any odd
cutoff from the required family. The finite verifier includes a
negative full-state quadratic form below the positive-transfer
domain, so that distinction is tested explicitly.

## 3. Exact all-cutoff continuation budget

At `beta_N=4*log(N)`, the inherited pure-gauge Haar-volume floor,
with `e<3` and `log(N)<N`, gives

\[
Z_N(-1,\beta_N)>
\frac1{2^{36N^4}3^{11N^4}N^{6N^4}}.
\]

The denominator arithmetic is

\[
27\cdot576^4\cdot4^6=2^{36}3^{11}.
\]

On the complex circle `|z+1|=1`, the complete hopping-pair norm
bound gives `||D_W(z)||<=|z+4|+4<=8`. The original normalized
Pfaffian and its gauge integral therefore have modulus at most
`8^(6N^4)`. Cauchy's differentiated integral gives

\[
|\partial_m Z_N(m)|\le4\cdot8^{6N^4}
\qquad(|m+1|\le1/2).
\]

The chosen distance below minus one uses exactly half the preceding
strict floor:

\[
\frac{4\cdot8^{6N^4}}
 {2^{54N^4+3}3^{11N^4}N^{6N^4}}
=\frac1{2^{36N^4+1}3^{11N^4}N^{6N^4}}.
\]

The resulting strict positive partition bound holds on the entire
connected interval from

\[
-1-\frac1{2^{54N^4+3}3^{11N^4}N^{6N^4}}
\]

to the previously accepted positive upper endpoint. Above minus
one the stronger full floor applies; below minus one the stated
derivative budget applies. This covers every `N>=36` divisible by
three, at the same fixed coupling.

At the first cutoff, `36^4=1679616` and the additional powers from
`36^(6*36^4)` are `2^(12*36^4)*3^(12*36^4)`. The width and the
continued floor are respectively

\[
2^{-110854659}3^{-38631168},\qquad
2^{-80621569}3^{-38631168}.
\]

The analytic continuation of normalized original source coefficients
uses their complete polynomial numerators divided by the now nonzero
partition. This includes full original linear/cubic insertions and
their contacts. It does not give a Ward determinant margin, positive
source forms below minus one, or an admissible critical mass.

## 4. Negative heavy masses and the numerator sign

The old complete numerator degree `12N^4-2N/3` is even, while the
determinant degree is odd; their leading coefficients are positive.
The inherited complete coefficient-tail estimate therefore gives
`P_N(-m)>0` and `delta_hat_N(-m)<0` beyond the displayed heavy-mass
threshold. This is an attributed consequence of old coefficients,
not a newly completed atom.

The additional physical normalization argument in that tail is
also correct. For `m>8`,

\[
\operatorname{Re}[-D_W(-m)]\ge(m-8)I,
\qquad \|D_W(-m)\|\le m.
\]

Every background Pfaffian is real, remains nonzero throughout this
half-line, and has positive leading sign because `6N^4` is even.
Its magnitude is bounded by the complete singular-value product.
Therefore

\[
(m-8)^{6N^4}Z_{\rm gauge}
\le Z_N(-m,\beta_N)\le m^{6N^4}.
\]

The negative heavy-tail quotient is consequently a regular physical
readout. Its sign comes from the negative determinant while its
numerator remains positive. That conclusion cannot be substituted
for the strictly negative numerator required by B08.3.3, and it
does not force an original-cap zero or residual witness.

## 5. Replay, provenance and disposition

The independent final replay ran

```sh
python -I -B n1/research/cliff40_20261126/15/b08_tuning_continuation_20261201/negative/verify_complete_mass_boundary_normalization.py
```

Its stdout was captured outside the packet and compared with
`mass_boundary_normalization_receipt.json`: all 4124 bytes matched,
with SHA-256
`8ee734dff991fa753b5cd3da5b3e01caee471d244d29d488632bf8d55df286af`.
The exit code was zero. Exactly two primary scientific groups passed.

The first retains all 64 states of six canonical modes, all twelve
Majorana coordinates and all four spinor positions. It checks the
complete exterior-minor density, both nontrivial pairing factors,
the occupied-state identity, original charge orientation and complete
one-period thermal Pfaffian/trace polynomial. The second checks the
exact continuation budgets and heavy-tail parity arithmetic. These
finite checks do not evaluate an admitted interacting gauge integral;
the complete-volume comparison is the analytic variational proof.
No Lean or other proof-assistant verification ran.

All six registry inputs were independently checked against their
declared immutable GitHub commits; the replay also verified their
local bytes and hashes. The endpoint strictness, original Jacobian,
old mass comparison, pure-gauge Haar floor and original highest
mass coefficients retain their inherited attribution. No earlier
scientific packet or score record was edited.

The reviewer requested explicit trace-class polynomial continuation,
flagged the distinction between the partition and Ward determinant,
and pointed to the already available sharper pure-gauge floor. These
review contributions are disclosed; the occupied-state comparison
and extensions remain the named author's scientific work.

| Frozen artifact | Bytes | SHA-256 |
|---|---:|---|
| negative/complete_mass_boundary_normalization_and_tail_sign.md | 15602 | 2f6c794f967cded620b64b4e4a1ea0b8e40f759cfea5b7aae9d53d8c6f541787 |
| negative/verify_complete_mass_boundary_normalization.py | 13890 | 686b73a16d20789a8acbb27a4266b11d9dc59f6ee6d9d49e9c1243689385df14 |
| negative/mass_boundary_normalization_receipt.json | 4124 | 8ee734dff991fa753b5cd3da5b3e01caee471d244d29d488632bf8d55df286af |
| negative/inputs/retrieved_pins.json | 3184 | 703479305695e4b003058f609cf8b61837aba9fb80e5f309218ccaca8bc15913 |

The companion receipt binds these artifacts and this review. B08.3.3
and B08.3.5 remain open. All original coupling/cutoff requirements,
the actual critical cap, source content and independent histories
remain unchanged. New completion credit is zero.
