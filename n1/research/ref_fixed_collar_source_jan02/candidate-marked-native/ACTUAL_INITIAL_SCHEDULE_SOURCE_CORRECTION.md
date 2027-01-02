# Provenance correction for initial literal mass-ratio and marked separation

The mathematical packets used the assembled #1639 formal checkout, not the unmodified native upstream alone. The native upstream is yang-mills-group/OpenAI-chiral-20261115 at 986dd35e0c0c930b90b0cd5886fb066ff7126be0. The original Paper modules are the user's #1639 overlay at lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory commit 886cfeabfa1d5407e5c06ebb1895c4e19ae4b608, formal/overlay/Paper. Their actual source hashes agree byte-for-byte with #3083 upstream.tsv for the relevant Paper modules. In particular:

| File | Git blob in overlay |
|---|---|
| Target.lean | 967fa99dc901bf0d66349b641fde1156cf62364c |
| Partition.lean | d440aeb6fa0d5436146f50d1f074a0e5fa3259a7 |
| Step02.lean | 05b9b49bd9aad357d41816d2670d6ebcc51a69f3 |
| Positivity.lean | ffade39e08eded989ec7917d00e9f3c64cc8c7dd |
| Functional.lean | 94efc3da320d6b8cc7790a6336668904fe9387a5 |
| Gauge.lean | b676c1b7a46b07fb60fe83b55ff3cddf39bf01f1 |
| Index.lean | 4d28fbac158f0d912658b4eeae965a1c962bf23f |
| Step03.lean | 5ebb3b9d687433081c172cd6c1a17926b18053d6 |

The native upstream YM/CF/Continuum/Late.lean blob 398e32afc3a913196586f8a2401db754fc78f089 has only inverse_large, side_large and infrared_cost in AdmittedSeries. In particular the lower condition N>=log beta is NOT a consequence of that upstream record. The assembled port result has precisely the following extra field (not a conclusion of the three original fields):

    slow : eventually, Real.log (x i) <= N i.

Its exact source is formal/edits/YM/CF/Continuum/Late.lean.json at #1639, blob eb773f53341e8901fda8ed24ffdd1acc051c09c0, which inserts slow and requires a corresponding s argument in admit_via_ceiling. The assembled file Git hash is 86945bee461a923c3e3ce378a3807f26050969ee, SHA256 2b32bd63da9878a48d444c5fa47712f7b5cc92c40599ee3b59c3b551010a802d matching the declared port result.

There is an exact port construction of the extra lower under its designated Allowed series, not a free omission: formal/edits/YM/CF/Py/Never.lean.json blob b89999dbe6ca52897c344748a0f5cb967c163918 adds front_slow, from slow_of tP and the bound of radiusB by (J.h+grainZ+1)*N.val*2*B.val. The original lum(x,i) is Real.log(x i) in YM/CF/Mint/Site.lean. The port formal/edits/YM/CF/Continuum/Allowed.lean.json blob 939a8ad9f5013883dea5cba6860e467e0ecd01f2 changes by_series to supply admit_via_ceiling's slow argument via front_slow and allowedSupport. Thus this precise port constructor proves the lower for its own admitted Allowed series. Identifying a given literal Paper period/coupling family with that selected series is a further actual source registration; if its side parameter differs by a fixed geometric factor, retain the corresponding positive-factor log lower.

Apply to ACTUAL_LITERAL_MASS_RATIO_AND_MARKED_PUSH as follows. The integrated auxiliary mass ratio, bad-region marked numerator bound, and normalized fixed-degree conditional Gaussian moment comparison including coincident marks require only the upstream initial infrared_cost and log N=o(log beta) implied by it. They do not require slow. The separated stationary-only replacement additionally needs the actual rate exp(-c epsilon N) times beta^(gamma k/2+o(1)) to vanish; the port's explicit slow provides it for each fixed separation and small enough auxiliary gamma. Without that additional rate the Gaussian covariance terms must be retained, even at separated supports. The same scope applies to the local buffer radius chosen proportional to log beta in subsequent packets. This correction preserves the exact initial weak scalar tail requirement N^4 log beta/(beta t^2)->0; no weaker generic subpower condition is substituted for it.

The extra slow is not an assumption of a physical mass gap, nor does it imply full actual external Z or native target verification. No score change is asserted.
