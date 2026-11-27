import os, subprocess, sys
from pathlib import Path
p=Path(__file__).resolve().parent
env={**os.environ, **{k:'2' for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS')},'PYTHONOPTIMIZE':'0'}
try:
    subprocess.run([sys.executable,'-B','-W','error',str(p/'check.py'),*sys.argv[1:]],env=env,timeout=50,check=True)
except subprocess.TimeoutExpired:
    raise SystemExit('hard replay timeout (50 s); no receipt')

