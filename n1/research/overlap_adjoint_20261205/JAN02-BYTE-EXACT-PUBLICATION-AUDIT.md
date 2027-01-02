# Byte-exact publication audit (January 2)

A transfer audit found that earlier oversized combined-master uploads had
been silently truncated in the command-output transport before passing
base64 to the GitHub blob API. An API success response is not evidence
of byte equality. Those historical large master blob pins must not be
used as exact source evidence. History is preserved; no old commit is
rewritten.

The direct master was republished in commit
62b43e2dc89f7e22e4390968e5663142b1361f37 using 39 independently
length-checked binary chunks. The concatenated base64 length is 1237844
for the 928381-byte local file, and the GitHub blob SHA equals the
local git hash-object SHA 9820042b410f29eee3261b11610580f2760b90dd.
A remote UTF-8 last-line fetch succeeds and returns the actual source
closing namespaces and final axiom-report line. This is a byte-exact
source publication, not a native pass of that source.

The other large published source files were separately compared:

| File | Local and remote git blob identity |
|---|---|
| ActualExplicitGaugeOnlyDirectProvenanceJan02.lean | fb82ea679c9c2f2a00e4a70cab49424acb030088 |
| ActualExplicitCorrectedDirectProvenanceJan02.lean | a2503755c391eeacff9820c62e9b219dc432859a |
| ActualExplicitGaugeMasterReadsJan02.lean | eb79bddb3fcd7b7bb7c6583907b5b9b02f9974df |
| ActualExplicitGlobalBranchRegistryJan02.lean | cb93e6db7feaad0c1f8c1ef9765ad24bd540152f |
| ActualExplicitTraceOrbitReplayJan02.lean | a31d11d61c132e934ef4336c1c9fe6273ea81e3f |

The local predecessor draft ActualOriginalCorrectedDirectProvenanceJan02
is not on this branch at this path; it is not claimed as a published
module. The exact nine original native replay source/log/receipt files
are much smaller and were independently checked against their original
git-pinned sources and exact logs.

For every new publication compute the local git blob hash, read the
bytes in fixed 24000-byte chunks (a multiple of 3) with length checks,
submit the concatenated base64, and require equality of the returned
blob SHA before creating a tree or moving the leased work branch.
