# Curved terminal signed chart

This packet extends the complete signed flat-terminal reference theorem of
PR71 at 9936bbf2469acf8295cfacbb925a3bef6c35e0a1 to an explicit complex
neighborhood containing non-Abelian curved terminal fields. It uses the
original common kernel width g and retains every compact history,
Majorana generator, source coefficient, contact, winding and saturated
sector.

- [Proof](curved_terminal_signed_chart.md): complete kernel quotient,
  zero-free signed normalizer and logarithm, all-source bounds, real
  moving-event comparison, and conditional full-interaction stability.
- [Separate AI review](independent_review.md): accepted at the stated
  finite-volume reference scope.
- [Exact program](verify_curved_terminal_chart.py) and
  [certificate](curved_terminal_certificate.json): 1,296 actual path
  products, 5,184 independently computed complex matrix entries and
  1,378 noncommuting link pairs.
- [Verification manifest](verification_manifest.json): exact input
  and reviewed-file identities.

With the inherited flat theorem's mass and coupling conditions, total
terminal Pauli radius at most g squared divided by 32 gives normalized
partition deviation at most 12/59, inverse ratio at most 59/47, and
logarithm coefficient norm at most 12/47. The real signed partition is
at least 47 p_flat/126 times the same-field positive scalar normalizer;
the absolute-to-signed ratio is at most 189/47.

The proof controls the gauge marginal after all Majorana integrations.
The retained-Majorana scalar body is a different object. The radius
decreases with the number of varied links, and the inherited coupling
threshold depends on the fixed initial volume. The actual complete
interaction must independently satisfy the explicit smallness test.
No critical trajectory or B08/C14/C15 completion is claimed.

From the repository root, replay:

    python3 -I -B n1/research/c15_axis_quartic_20261125/continuation/terminal_chart/verify_curved_terminal_chart.py

Human operator: Li Botao. Mathematical author: ChatGPT GPT-6 Astra Pro,
coordinating agent. Separate mathematical reviewer: ChatGPT GPT-6 Astra Pro,
quartic_reference_review. This is internal AI review, not external
human refereeing or formal proof-assistant verification.
