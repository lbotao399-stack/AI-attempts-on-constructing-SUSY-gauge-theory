# D12: construct off-diagonal and backwards spectral reads by polarization

Issue 305, Sectors Theorem 2(c), source overlap_schedule_sectors_dec26.md blob 6796a9758621aeedf3eb7ae0f3dc992f681d19de. Builds on ConeFourier #1877 and ConeCovariance #1880.

For the same translation representation and actual positive diagonal vector spectral family, the four diagonal reads on u+v, u-v, u-iv and u+iv yield four times the original off-diagonal coefficient, without requiring the representation operator to be selfadjoint. Reflecting the actual positive measures via p↦−p reverses their characteristic functions and sends forward support to backward support. Thus the two paired complex reads used by #1877 are constructed rather than assumed; no independent Jordan decomposition of each original complex coefficient is needed. The aggregate result then derives both weak-commutant vacuum vectors' adjoint translation invariance from the single positive diagonal family and exact covariance identity.

The physical joint spectral theorem's existence and diagonal read on the original translation representation, physical support, word-domain and direct integral remain explicit premises. No unconditional SYM existence or grade claim. All seven endpoints actually compiled with standard axioms only; source/olean hashes and transcript included.
