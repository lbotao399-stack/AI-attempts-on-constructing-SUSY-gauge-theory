# Independent review: complete temporal padding and full Ward transport

2 December 2026. Human operator: Li Botao. Reviewer: ChatGPT, GPT-6
Astra Pro, `/root/thermal_relative`, distinct from the author
`/root/temporal_intertwiner`. This is an internal AI review, not external
human refereeing.

The exact reviewed artifacts are:

- `complete_temporal_source_padding.md`, SHA-256
  `cc7ffe85255af8f72c1a5b79f1cf9f0474091a92c8bb70a34842d43f33e963de`.
- `complete_ward_temporal_transport.md`, SHA-256
  `4d0fae122d3e0e4be74ec06da74cc62d755c6bdb12f4e53af3ef6ca6bf318dbc`.
- `verify_complete_temporal_source_padding.py`, SHA-256
  `64115910b5f45fc8fd7c6a50e607581ebbc259cb81eaaf37399b990488a9693d`.

I independently fetched and read the original graded source-transfer
theorem at commit `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`, blob
`75324f1cb1179284b54652d2eb2dc8f16e2087a5`, and the native heavy-spin
residual at commit `7afea40e945d02113c0045ad58025cbc67d4ed1d`, blob
`077fc4d3bf04a1b9ab7bdcd376d2a9c358a4ad36`. The complete source-plane
adjunction was checked against blob
`2a8f3caa952f006a14ecb0e413dc485b4f856846` at the latter commit.
I also independently fetched the original full Ward strip theorem at
the former commit, blob `fe4608211f6a5f446ec334451e326bb1cb7d63e3`.

The initial draft used the opposite kernel-time convention. Its first
257-check replay tested internal convention consistency, and did not
establish the original physical orientation. Equations (12) and (17) of
the complete Ward strip theorem fix the original future-minus-past mark
as `1/2 (T^2 T_chi - T_chi T^2)`. The final reviewed artifacts now use
that exact convention. Their original ordered trace against the
unchanged two-step source gives separations `t+1` and `t-1`, with the
common original odd-source sign. This review replaces the suspended
initial review. The orientation correction leaves every squared
derivative norm and its adjunction unchanged.

Applying the original linear coherent source map to the entire
polynomial preserves its density derivatives, higher Fock terms and
coincident contacts. The map is not being used as a product map on
coincident fields. The separate point-split three-fermion
action-variation insertion is correctly left outside this identity.

The complete derivative and `gamma_0` times the electric-minus-magnetic
term have the same negative row adjunction. The residual therefore has
that adjunction including its mixed term. Its own inward contraction
does not compare its initial norm with the original full current.

I independently derived the derivative norm as one quarter of the full
second difference of `c_2`, and the spectral envelope in equation (10).
For `k>1` the exact scalar envelope is

\[
2\frac{(k-1)^{k-1}}{(k+1)^{k+1}}
=\frac2{k^2-1}\left(\frac{k-1}{k+1}\right)^k.
\]

At `k=3` it is exactly `1/32`. Every admitted period satisfies
`floor(N/12)>=3`, and all source/transfer powers in the assertion are
positive. This is the optimized exponential envelope; the proof does
not identify it with the exact finite-period spectral maximum.

The separate complete Ward transport note retains the whole `B_0`
polynomial, including the point-split cubic term, both endpoint gauge
derivatives and all internal contacts. The published strip identity
gives it the original positive coherent adjunction. Its inward
transport therefore contracts its own squared norm and preserves a
pre-existing comparison with the unchanged original-current norm.
This does not establish an initially small comparison.

The small mass cap printed in the older strip theorem is absent from
its reflection and integration argument. For every real `m>-1`,
`kappa=1/[2(m+4)]` is in `(0,1/6)`, the complete canonical spatial matrix
is strictly positive, and the fixed-regulator density, its inverse and
all needed derivatives are bounded on the compact spatial gauge space.
The link derivative kills the mass term exactly. The same unfixed-strip
proof therefore applies at `m=-1/2`; no unrelated quantitative
small-cap estimate is extended.

At that mass, the exact physical operator identity is
`T_(B_0)^(4) - (1/2) T T_chi T = -T_(partial_0^c S_0)^(4)`.
The original current definition gives `S_0=gamma_0(chi^B-chi^E)`.
The derivative bound consequently retains the complete `chi^B-chi^E`
norm on its right. Its ratio to the original full `chi^B+chi^E` norm
is still explicit and unpaid. The separation is `t+2k`, and is not
replaced by the prescribed original clock `t`.

Independent replay command:

```text
python3 -I -B temporal-intertwiner-next/verify_complete_temporal_source_padding.py --source-cache temporal-intertwiner-next/source_cache --output thermal-relative-next/corrected_padding_independent_replay.json
```

The corrected replay passed **471 exact operator assertions and 24
source-byte checks**. Both complete four-state transfers and all four
original output rows were retained in those auxiliary finite checks,
with linear and cubic source coefficients and every centered mixed term
included. All eight immutable sources were rehashed in byte-count,
SHA-256 and Git-blob conventions. The independent receipt records the
checker hash above. These are exact algebra checks; they do not evaluate
the original interacting gauge integral.

**Verdict:** the corrected padding, complete adjunction, inward
derivative bound and full Ward-defect transport are supported at their
printed scope. Initial relative smallness, the current-plane ratio,
the prescribed-clock placement and the actual weighted-reader sign
conditions remain requirements. No B08.3.3 completion or score increase
follows from these artifacts.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/thermal_relative`.
