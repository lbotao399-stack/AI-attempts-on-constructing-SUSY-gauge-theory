# Actual finite local connector-swap read bound

The previous scalar reanchor source selected a native witness
from perm_chain_count, which bounds the number of swaps but does
not in its statement prohibit arbitrary insertions/cancellations.
Its exact chord <= chainPrice holds, but that existential alone
does **not** imply a bounded read hull from the endpoint lengths.

Strengthen the original proof in
n1/research/u04_actual_curved_compression_path432_20261230/OriginalActualNativePermPath948.lean
at 45ce40323324dbb3897467e97e394b13cbe824d3:
the actual proof uses only prepend-chain, bubble and concatenation
of permutations. Each bubble instruction is a swap, so the
stronger witness has both swaps<=length² and all edits swaps.
Every intermediate full word has exactly the padded input length.
This uses a new explicit stronger certificate of the same actual
permutation, not the logically weaker existential.

For the actual raw columns let p=P_u++C and q=P_v; their original
integer lifts agree. Use the existing padding permutation between
p++padding q and q++padding p. Its padded length K is
|p|+length(padding q)≤|p|+2|q|, and its square count is at most K².
The original padding adds an adjacent positive/negative inverse pair
for each positive occurrence of the other word only. All prefix lengths
are ≤K because every edit is a swap. At each swap with literal
current prefix, the actual lower square anchor is x advanced along
that prefix and retreated once for each negative axis. Both signed
axes remain ordered; even a null equal-axis swap can retain its
structural read. The four positive stored edges are the standard
lower face edges. Every such edge site lies within cover l1
distance K+2 of x. These are the complete actual swap-square
reads; never use a shortest modular replacement for the prefix
or choose them by observing nonzero square price.

The true original native chainChord gives chord(P_u C,P_v)
<=sum of these actual square prices, after removing its trivial
padding transports. This local inequality does not require
global weak fields. If the original common protected physical
chart contains this finite K+2 cover and all actual lower square
tests, it gives the local cubic estimate in the prior reanchor
packet. A short original pair whose three lengths are at most R
has K≤4R (the sharper original C length ≤|u|+|v| also valid);
the exact constant must be reserved in the actual original
chart. For long paths or a missing complete weak cover use the
original tail/failure assignment, not infer weak from equality
of lifted endpoints. No new independent stochastic draw or
duplicate seed. The original chain donor has exact local
squarePrice and chainPrice; the candidate adds its structural
list, same swap count and stronger length property.

Native candidate not elaborated; no full T or score claim.
Exact finite replay produces the deterministic only-swap bubble
program for 200 random integer lift pairs, retaining every
signed lower-square read and checking padded-length hull and
quadratic count. The numerical test does not replace native
proof or actual chart registration.

The candidate's firstChainPriceReadExact proves the exact equality
of existing chainPrice and the sum of the explicit square-price list,
including every repeated and null structural occurrence. Therefore
a bound d on those actual read faces gives chainPrice≤K² d directly;
no uniform bound over all physical sites is used.
