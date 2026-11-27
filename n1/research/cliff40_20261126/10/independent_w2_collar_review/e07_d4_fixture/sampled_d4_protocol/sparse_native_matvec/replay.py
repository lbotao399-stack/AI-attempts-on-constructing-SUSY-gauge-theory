import os,subprocess,sys
from pathlib import Path
e={**os.environ,**dict.fromkeys(('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS'),'2'),'PYTHONOPTIMIZE':'0'}
subprocess.run([sys.executable,'-B','-W','error',str(Path(__file__).with_name('check.py')),*sys.argv[1:]],env=e,timeout=29,check=True)

