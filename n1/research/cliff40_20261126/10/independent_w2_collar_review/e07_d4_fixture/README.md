# N6 deterministic temporal D4 cache and odd/even translation test

Source is #53 `9862aa2a5fe6493ebf35960501100dab6570dc5f`, original
Wilson ward_ensemble dependencies; the replay checks their Git blob IDs.
Reproduce on a Mac with NumPy and SciPy (or set the permitted `PYTHON`), from
this directory: `shasum -a 256 -c SHA256SUMS`, `bash run.sh --preflight-only`,
and `bash run.sh`. Absolute paths in the preexisting transcript are not
required inputs. Independent CPU replay exited 0 in around 14s.

Translate the whole nonflat U and the odd source at site 36 to the even site
0 by the same spatial shift. Original and matched centered temporal D4
agree to 4.71e−16, while reuse of the same U at a different source changes
the result by 0.2343453. The conjugate gauge must not be confused with
another origin on the original sample. Pf logs agree to 1.82e−12 for this
float solve. Restart identity is a proposal with verified fixture hashing,
not a new production solver; upstream factor_solve still recomputes the
factor if called in a new batch. No observable law, sampling chain or GPU
job changed. This checks finite algebra at t=2, not scale-uniform E07.
