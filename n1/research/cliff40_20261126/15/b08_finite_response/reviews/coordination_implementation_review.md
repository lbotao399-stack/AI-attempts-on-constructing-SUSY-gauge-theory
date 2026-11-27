# Independent review of exact fractional coordination compatibility

26 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.  
Implementation author: `/root/b08_transport_closure`, same model.

**Decision: accepted.** This patch lets the coordination layer copy and
display an exact fractional canonical assessment. It assigns no scientific
credit. The final source commit and assessment blob must be real, matching
published objects before the coordination snapshot is changed.

I read the full change to `coordination/manage.py`, the original tests and
the six focused compatibility tests. JSON decimals are decoded directly
as exact fractions; score rendering never converts them to binary floats.
Integer scores remain supported. Float and boolean score inputs and
nonterminating decimal fractions are rejected. Atomic counts, category
budgets and route sums, rational/decimal score metadata and the coherent
headline are cross-checked against the copied assessment. The decoded
assessment must equal its exact input bytes, whose Git blob must match the
project's immutable source pin.

The old map1.0.0 page is reproduced byte for byte from four explicitly
frozen fixtures. The schema2 page displays 79 atomic gates within 75 stable
milestone identifiers, the source assessment state, the original 40-point
Wilson baseline and the retrospective accounting explanation. Live task
ownership and status remain the GitHub Issues' responsibility. The patch
does not modify the task registry or infer scientific credit from a task
or pull-request status.

I independently executed:

```sh
python3 -I -B coordination/test_manage.py
python3 -I -B coordination/test_fractional_assessment.py
```

Both returned zero: **10 original checks and 6 focused checks passed**.
The focused cases include exact40.2 rendering and JSON decoding,
byte-identical historical rendering, malformed rational/category/atomic
metadata, a changed copied blob and a decoded-object mismatch. Their
synthetic source metadata is explicitly test-only and is not published as
evidence.

The later publication step must copy the canonical assessment bytes and
set the real canonical commit, its assessment blob and the reviewed proof
packet commit. It must then render and check the actual coordination page.
The companion snapshot identifies the exact reviewed implementation and
test bytes. This is an internal AI review, not external human refereeing
or formal verification.
