"""Build the heavy-mass archive reader against the frozen four-leaf solver."""
import argparse
from pathlib import Path
import os
import subprocess

source = Path(__file__).resolve().parent
revision = '375d6163f41b28920b69e719b300b5aaa38eb3a5'
directory = 'n1/research/cliff40_20261126/15/b08_center_ward_20261128'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('build', type=Path, help='new build directory')
parser.add_argument('--fftw', type=Path, help='FFTW prefix with double-precision static and threads libraries')
args = parser.parse_args()
build = args.build.resolve()
build.mkdir(parents=True, exist_ok=False)
donor = build/'physical_period'
donor.mkdir()
files = ['wilson_lattice.hpp', *('physical_period/'+name for name in
         ('ward.cpp','certify.hpp','projected_planes.hpp','link_update.hpp','neumann_columns.hpp',
          'sea_trace.hpp','spatial_gap.hpp','temporal_columns.hpp'))]
for filename in files:
    data = subprocess.check_output(['git','show',f'{revision}:{directory}/{filename}'], cwd=source)
    (build/filename).write_bytes(data)
cmd = [os.environ.get('CXX','g++'),'-O3','-std=c++17','-fopenmp','-fno-fast-math',
       '-ffp-contract=off','-I'+str(donor),'-I'+str(source)]
libs = []
if args.fftw:
    prefix = args.fftw.resolve()
    # Replace only the iterative solver. The independent interval pass and
    # all source contractions remain those of the input revision.
    path = donor/'ward.cpp'
    old = path.read_text()
    assert old.count('Solve solve(') == 1
    path.write_text(old.replace('Solve solve(', '#include "heavy_ward_fft.hpp"\nSolve pinned_bicgstab('))
    cmd.extend(['-I'+str(prefix/'include'),'-include','fftw3.h'])
    libs = [str(prefix/'lib'/name) for name in ('libfftw3_threads.a','libfftw3.a')]
subprocess.run([*cmd,str(source/'heavy_ward_hirep.cpp'),*libs,'-o',str(build/'ward')],check=True)
